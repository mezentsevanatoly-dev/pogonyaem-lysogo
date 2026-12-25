"""Запуск клиента «Погоняем лысого» на macOS (и на Windows/Linux без встроенного Python)."""
from pathlib import Path
import json
import os
import socket
import subprocess
import sys
import time
import urllib.request
import webbrowser

ROOT = Path(__file__).resolve().parent


def server_popen_kwargs(os_name=None):
    """Windows — скрыть консоль сервера; macOS/Linux — отдельная сессия, чтобы сервер жил после закрытия терминала."""
    name = os.name if os_name is None else os_name
    if name == "nt":
        return {"creationflags": 0x08000000}
    return {"start_new_session": True, "close_fds": True}


def browser_app_candidates():
    """Пути к браузерам, умеющим режим отдельного окна --app."""
    if sys.platform == "darwin":
        apps = (
            ("Google Chrome", "Google Chrome"),
            ("Microsoft Edge", "Microsoft Edge"),
            ("Chromium", "Chromium"),
            ("Brave Browser", "Brave Browser"),
            ("Yandex", "Yandex"),
        )
        for folder in (Path("/Applications"), Path.home() / "Applications"):
            for app, binary in apps:
                yield folder / f"{app}.app" / "Contents" / "MacOS" / binary
    elif os.name == "nt":
        for variable in ("ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA"):
            folder = os.environ.get(variable)
            if not folder:
                continue
            for executable in ("Microsoft/Edge/Application/msedge.exe", "Google/Chrome/Application/chrome.exe"):
                yield Path(folder) / executable


def open_browser(url):
    """Открыть окно приложения в Chrome/Edge, иначе — браузер по умолчанию."""
    if sys.platform == "darwin":
        user_data = Path.home() / "Library" / "Application Support" / "SferaMirovApp"
    elif os.name == "nt":
        user_data = Path(os.environ.get("LOCALAPPDATA", str(ROOT))) / "SferaMirovApp"
    else:
        user_data = None
    for browser in browser_app_candidates():
        if not browser.is_file():
            continue
        args = [str(browser), f"--app={url}", "--window-size=1500,900"]
        if user_data is not None:
            try:
                user_data.mkdir(parents=True, exist_ok=True)
            except OSError:
                pass
            args.append(f"--user-data-dir={user_data}")
        try:
            browser_kwargs = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
            if os.name != "nt":
                browser_kwargs["start_new_session"] = True
            subprocess.Popen(args, **browser_kwargs)
            return True
        except OSError:
            continue
    if sys.platform == "darwin":
        try:
            return subprocess.call(["/usr/bin/open", url], stdout=subprocess.DEVNULL,
                                   stderr=subprocess.DEVNULL) == 0
        except OSError:
            pass
    try:
        return bool(webbrowser.open(url))
    except Exception:
        return False


def launch(check):
    if sys.version_info < (3, 10):
        raise RuntimeError(f"Нужен Python 3.10 или новее, установлен {sys.version.split()[0]}.")
    for port in range(8765, 8775):
        with socket.socket() as probe:
            if probe.connect_ex(("127.0.0.1", port)):
                break
    else:
        raise RuntimeError("Все порты 8765–8774 заняты.")

    for name in ("server.py", "index.html", "jmcprofile.py", "data/game.db"):
        if not (ROOT / name).is_file():
            raise FileNotFoundError(f"Отсутствует {name}. Распакуйте весь архив в одну папку.")

    log = ROOT / "startup.log"
    server = None
    handed_over = False
    try:
        with log.open("w", encoding="utf-8") as output:
            server = subprocess.Popen([sys.executable, "-E", "-s", "-X", "utf8", "-u", str(ROOT / "server.py"),
                                       "--auto-exit", "--port", str(port), "--autolook", "--triggers"],
                                      cwd=ROOT, stdout=output, stderr=subprocess.STDOUT,
                                      **server_popen_kwargs())
        url = f"http://127.0.0.1:{port}"
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        deadline = time.monotonic() + 18
        while time.monotonic() < deadline and server.poll() is None:
            try:
                with opener.open(url + "/api/info", timeout=0.7) as response:
                    info = json.load(response)
                if info.get("port") == port and info.get("app") == "Погоняем лысого":
                    break
            except (OSError, ValueError):
                pass
            time.sleep(0.2)
        else:
            raise RuntimeError("Клиент не запустился. Подробности в startup.log.")
        if check:
            with opener.open(url + "/api/profiles", timeout=15) as response:
                assert json.load(response)["list"], "Profiles missing"
            with opener.open(url + "/api/zones", timeout=15) as response:
                assert json.load(response), "Map database missing"
            print(f"OK: {info['app']} {info['version']}, profiles and map available")
            return
        if not open_browser(url):
            raise RuntimeError(f"Не удалось открыть браузер. Откройте {url} вручную.")
        handed_over = True
    finally:
        if server and not handed_over and server.poll() is None:
            server.terminate()
            server.wait(timeout=5)


if __name__ == "__main__":
    try:
        launch("--check" in sys.argv)
    except (OSError, RuntimeError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
