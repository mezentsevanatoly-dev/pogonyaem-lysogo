"""Apply the program-only update extracted beside an existing client."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile

FILES = ("server.py", "index.html", "jmcprofile.py", "Погоняем лысого.vbs", "README.md", "CHANGELOG.md", "VERSION")


def apply_update(install: Path, payload: Path) -> str:
    if not all((install / name).is_file() for name in ("server.py", "index.html", "jmcprofile.py")):
        raise ValueError("Распакуйте пакет обновления в папку установленного клиента.")
    manifest = json.loads((payload / "manifest.json").read_text(encoding="utf-8"))
    if set(manifest) != set(FILES):
        raise ValueError("В пакете неожиданное содержимое.")

    with tempfile.TemporaryDirectory(prefix=".update-", dir=install) as temp_path:
        temp = Path(temp_path)
        incoming, previous = temp / "new", temp / "previous"
        incoming.mkdir()
        previous.mkdir()
        existing = set()
        for name in FILES:
            data = (payload / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != manifest[name]:
                raise ValueError(f"Пакет повреждён: {name}")
            (incoming / name).write_bytes(data)
            target = install / name
            if target.is_file():
                existing.add(name)
                shutil.copy2(target, previous / name)

        replaced = []
        try:
            for name in FILES:
                os.replace(incoming / name, install / name)
                replaced.append(name)
        except OSError:
            for name in reversed(replaced):
                if name in existing:
                    os.replace(previous / name, install / name)
                else:
                    (install / name).unlink()
            raise

    return (install / "VERSION").read_text(encoding="utf-8").strip()


def main():
    install = Path(__file__).resolve().parent
    try:
        version = apply_update(install, install / "обновление")
    except (OSError, ValueError, TypeError) as exc:
        raise SystemExit(f"Обновление не применено: {exc}")
    print(f"Клиент обновлён до версии {version}. Запустите «Погоняем лысого.vbs».")


if __name__ == "__main__":
    main()
