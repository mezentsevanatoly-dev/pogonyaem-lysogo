"""Install and build program-only updates for the MUD client."""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import urllib.request
import zipfile

FILES = ("server.py", "index.html", "jmcprofile.py", "Погоняем лысого.vbs", "README.md", "CHANGELOG.md",
         "data/фк.txt", "VERSION")
LEGACY_FILES = ("server.py", "index.html", "jmcprofile.py", "Погоняем лысого.vbs", "README.md", "CHANGELOG.md",
                "VERSION")
UPDATER = "обновить.py"
REPO = "mezentsevanatoly-dev/pogonyaem-lysogo"
MAX_UPDATE_SIZE = 8 * 1024 * 1024
EMBED_BEGIN = "# BEGIN_BUILTIN_SHARED"
EMBED_END = "# END_BUILTIN_SHARED"


def version_key(version: str) -> tuple[int, ...]:
    if not re.fullmatch(r"[0-9]+(?:\.[0-9]+){1,3}", version):
        raise ValueError("Некорректный номер версии.")
    numbers = tuple(map(int, version.split(".")))
    return numbers + (0,) * (4 - len(numbers))


def fetch(url: str, limit: int) -> bytes:
    request = urllib.request.Request(url, headers={"User-Agent": "Pogonyaem-lysogo-updater"})
    with urllib.request.urlopen(request, timeout=15) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError("Ответ GitHub слишком большой.")
    return data


def latest_update(current: str) -> dict:
    release = json.loads(fetch(f"https://api.github.com/repos/{REPO}/releases/latest", 2 * 1024 * 1024))
    tag = release["tag_name"]
    if not isinstance(tag, str) or not tag.startswith("v"):
        raise ValueError("GitHub вернул неизвестный формат версии.")
    version = tag[1:]
    if version_key(version) <= version_key(current):
        return {"current": current, "version": version, "available": False}
    name = f"Pogonyaem-lysogo-Update-{version}.zip"
    asset = next((item for item in release["assets"] if item["name"] == name), None)
    checksum = (asset or {}).get("digest") or ""
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", checksum):
        raise ValueError(f"Для версии {version} ещё нет проверяемого пакета обновления.")
    return {"current": current, "version": version, "available": True, "digest": checksum[7:]}


def manifest_files(manifest: dict) -> tuple[str, ...]:
    allowed = (
        set(FILES), set(FILES) | {UPDATER},
        set(LEGACY_FILES), set(LEGACY_FILES) | {UPDATER},
    )
    if not isinstance(manifest, dict) or set(manifest) not in allowed:
        raise ValueError("В пакете неожиданное содержимое.")
    # Write VERSION last: it indicates the new program files are installed.
    return tuple(name for name in (*FILES[:-1], UPDATER, "VERSION") if name in manifest)


def embed_builtin_shared(jmc_text: str, lines: list[str]) -> str:
    """Вставить снимок data/фк.txt в блок BUILTIN_SHARED jmcprofile.py при сборке пакета."""
    if lines:
        body = "# BEGIN_BUILTIN_SHARED\nBUILTIN_SHARED = (\n"
        body += "".join(f"    {line!r},\n" for line in lines)
        body += ")\n# END_BUILTIN_SHARED"
    else:
        body = "# BEGIN_BUILTIN_SHARED\nBUILTIN_SHARED = ()\n# END_BUILTIN_SHARED"
    pattern = re.compile(r"# BEGIN_BUILTIN_SHARED\r?\n.*?\r?\n# END_BUILTIN_SHARED", re.S)
    if not pattern.search(jmc_text):
        raise ValueError("В jmcprofile.py нет блока BUILTIN_SHARED.")
    return pattern.sub(lambda _m: body, jmc_text, count=1)


def apply_update(install: Path, payload: Path, platform: str | None = None) -> str:
    if not all((install / name).is_file() for name in ("server.py", "index.html", "jmcprofile.py")):
        raise ValueError("Распакуйте пакет обновления в папку установленного клиента.")
    manifest = json.loads((payload / "manifest.json").read_text(encoding="utf-8"))
    names = manifest_files(manifest)
    # server.py и index.html в пакете macOS-совместимы и одинаковы для Windows и macOS;
    # публичные данные карты доставляются встроенным снимком в jmcprofile.py и применяются при запуске.
    write_names = list(names)

    with tempfile.TemporaryDirectory(prefix=".update-", dir=install) as temp_path:
        temp = Path(temp_path)
        incoming, previous = temp / "new", temp / "previous"
        incoming.mkdir()
        previous.mkdir()
        existing = set()
        for name in names:
            data = (payload / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != manifest[name]:
                raise ValueError(f"Пакет повреждён: {name}")
            if name not in write_names:
                continue
            incoming_file = incoming / name
            incoming_file.parent.mkdir(parents=True, exist_ok=True)
            incoming_file.write_bytes(data)
            target = install / name
            if target.is_file():
                existing.add(name)
                previous_file = previous / name
                previous_file.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(target, previous_file)

        replaced = []
        try:
            for name in write_names:
                target = install / name
                target.parent.mkdir(parents=True, exist_ok=True)
                os.replace(incoming / name, target)
                replaced.append(name)
        except OSError:
            for name in reversed(replaced):
                target = install / name
                if name in existing:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    os.replace(previous / name, target)
                else:
                    if target.is_file():
                        target.unlink()
            raise

    return (install / "VERSION").read_text(encoding="utf-8").strip()


def apply_release(install: Path, release: dict, before_install, platform: str | None = None) -> str:
    version = release["version"]
    version_key(version)
    url = f"https://github.com/{REPO}/releases/download/v{version}/Pogonyaem-lysogo-Update-{version}.zip"
    data = fetch(url, MAX_UPDATE_SIZE)
    if hashlib.sha256(data).hexdigest() != release["digest"]:
        raise ValueError("Контрольная сумма скачанного пакета не совпала.")
    with zipfile.ZipFile(io.BytesIO(data)) as archive, tempfile.TemporaryDirectory(prefix=".download-", dir=install) as temp:
        if sum(item.file_size for item in archive.infolist()) > MAX_UPDATE_SIZE:
            raise ValueError("Распакованный пакет слишком большой.")
        payload = Path(temp)
        manifest = archive.read("обновление/manifest.json")
        names = manifest_files(json.loads(manifest))
        allowed = {"обновление/" + name for name in (*names, "manifest.json")}
        members = [name for name in archive.namelist() if name.startswith("обновление/") and not name.endswith("/")]
        if set(members) != allowed or len(members) != len(allowed):
            raise ValueError("В пакете неожиданное содержимое.")
        (payload / "manifest.json").write_bytes(manifest)
        for name in names:
            destination = payload / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(archive.read("обновление/" + name))
        if (payload / "VERSION").read_text(encoding="utf-8").strip() != version:
            raise ValueError("Версия в пакете отличается от версии релиза.")
        before_install()
        return apply_update(install, payload, platform=platform)


def build_update_archive(target: Path, source: Path, legacy: bool = False) -> None:
    file_names = LEGACY_FILES if legacy else FILES
    names = (*file_names, UPDATER)
    shared_path = source / "data" / "фк.txt"
    shared_lines = [line.strip() for line in shared_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    manifest = {}
    launcher = (
        '@echo off\r\n'
        'chcp 65001 >nul\r\n'
        'if exist "%~dp0runtime\\python.exe" (\r\n'
        '  "%~dp0runtime\\python.exe" -X utf8 "%~dp0обновить.py"\r\n'
        ') else (\r\n'
        '  python -X utf8 "%~dp0обновить.py"\r\n'
        ')\r\n'
        'pause\r\n'
    )
    instructions = (
        "Закройте клиент. Распакуйте архив рядом с текущим server.py.\n"
        "Windows: запустите «Применить обновление.cmd» (или runtime\\python.exe -X utf8 обновить.py).\n"
        "macOS: python3 -X utf8 обновить.py — server.py и index.html совместимы с Windows и macOS.\n"
        "Профили, аккаунты, ФК, гаги, журналы и рабочая база сохраняются.\n"
        "Пакет не содержит data/фк.txt, поэтому ручная распаковка не затирает ваши правки активного общего списка.\n"
        "Публичные данные карты и data/фк.txt применяются при первом запуске нового клиента; личные данные не затираются.\n"
        "Активный общий список ФК — data/фк.txt; корневой фк.txt не удаляется и остаётся fallback.\n"
    )
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as archive:
        for name in names:
            data = (source / name).read_bytes()
            if name == "jmcprofile.py":
                data = embed_builtin_shared(data.decode("utf-8"), shared_lines).encode("utf-8")
            manifest[name] = hashlib.sha256(data).hexdigest()
            archive.writestr("обновление/" + name, data)
        archive.writestr("обновление/manifest.json", json.dumps(manifest, ensure_ascii=False).encode())
        archive.writestr("Применить обновление.cmd", launcher.encode())
        archive.writestr(UPDATER, (source / UPDATER).read_bytes())
        archive.writestr("ОБНОВЛЕНИЕ.md", instructions.encode())
        archive.writestr("README.md", (source / "README.md").read_bytes())


def main():
    install = Path(__file__).resolve().parent
    try:
        version = apply_update(install, install / "обновление")
    except (OSError, ValueError, TypeError) as exc:
        raise SystemExit(f"Обновление не применено: {exc}")
    print(f"Клиент обновлён до версии {version}.")


if __name__ == "__main__":
    main()
