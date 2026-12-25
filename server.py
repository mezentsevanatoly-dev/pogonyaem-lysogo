# -*- coding: utf-8 -*-
"""МАД ГРАФИКА — графический клиент Сферы Миров.

Запуск: python -X utf8 server.py   ->  http://localhost:8765
Браузер <-> этот сервер (HTTP + SSE) <-> sowmud.ru:5555 (telnet, cp1251, MSDP).

Сам выбирает кодировку (1 = Windows JMC, Telnet) и вводит имя пользователя; пароль вводит человек.
Карта зоны: клетки из mudbot\\data\\game.db (rooms) + ЗОНЫ\\<зона>\\клетки.csv (эксплор) + клетки, увиденные
сейчас по MSDP (только в памяти). game.db меняется только по клику человека: заметки к клеткам, отметка «скрытая».
Перенесено из КЛОД МАД2\\webui (раскладка по Mapper, путь, миникарта -> мобы на карте, заметки, спидволки).

Для инструментов:  POST /send (команды, по строке)   GET /log?from=N   GET /api/state
"""
import collections
import contextlib
import glob
import hashlib
import json
import os
import queue
import re
import socket
import sqlite3
import subprocess
import sys
import threading
import time
from collections import deque, defaultdict
from datetime import datetime
from functools import lru_cache
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs

HOST, PORT = "sowmud.ru", 5555
WEB_PORT = 8765
APP_NAME = "Погоняем лысого"
USER = ""                                                      # имя аккаунта и пароль — из аккаунт_<имя>.txt (строка 1 — имя, 2 — пароль)
PW = ""
NAME = ""                                                      # пусто — профиль ещё не выбран (выбирается в окне)
ENC = "cp1251"
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")                              # всё, что нужно клиенту, лежит рядом с ним
DB = os.path.join(DATA, "game.db")
ZONES_DIR = os.path.join(DATA, "ЗОНЫ")
KNOWN_TXT = os.path.join(DATA, "известные_строки.txt")
try:
    VERSION = open(os.path.join(HERE, "VERSION"), encoding="utf-8").read().strip()
except OSError:
    VERSION = "dev"
LOG = os.path.join(HERE, "game.log")
UPDATE_LOCK = threading.Lock()
GAME_LOG_LOCK = threading.Lock()
INSTALL_ID = hashlib.sha256(os.path.normcase(os.path.realpath(HERE)).encode()).hexdigest()


def append_game_log(path, lines, received_at):
    """Журнал текущих суток, предыдущие сутки хранятся отдельными файлами."""
    with GAME_LOG_LOCK:
        try:
            info = os.stat(path)
        except FileNotFoundError:
            info = None
        if info and info.st_size:
            previous_day = datetime.fromtimestamp(info.st_mtime).date()
            if previous_day != received_at.date():
                base, ext = os.path.splitext(path)
                archive = f"{base}_{previous_day}{ext}"
                serial = 2
                while os.path.exists(archive):
                    archive = f"{base}_{previous_day}-{serial}{ext}"
                    serial += 1
                os.rename(path, archive)
        stamp = received_at.isoformat(sep=" ", timespec="milliseconds")
        with open(path, "a", encoding="utf-8") as f:
            f.writelines(f"{stamp} {line}\n" for line in lines)


# Снятие аффектов (Тадия/Зорон, О-001): КП, УД, забвение — всегда (afflict); лидер в холде/молчании — leader_free;
# морф — morph_try; слепота/проклятие/болезнь/яд, когда Олирон не в строю — debuff_mass; своё — self_debuff_line и sync_self_debuffs.
# Проверка стафа ГРУППЫ (осмотр других игроков, «Запускаю проверку стафа», сверка перед -сет) выключена (24.11.2026):
# сделана криво. Свои чс/чколб/+сет/-сет работают как раньше. True — вернуть.
CHEK_GROUP = False
PALADIN = "олирон"
ROUND = 2.5                                                    # раунд игры, с (справка РАУНД); все паузы снятия — в раундах
LOOK_EVERY = 0.3                                               # «смотреть» в зоне: не чаще раза в N с (0.5 → 0.3, 26.11)

# Некромант: доступные заклинания (название для группы, команда для «колд»).
# Ротация — последовательность номеров (индексов) этих заклинаний; может повторяться.
NECRO_SPELLS = (
    ("доминирование", "доми"),
    ("оковы тьмы", "око.тьм"),
    ("облако яда", "обл.яд"),
    ("оковы безмолвия", "око.безм"),
    ("массовый вред", "м.вре"),
    ("волна ужаса", "волна ужаса"),
)
NECRO_MAX_SLOTS = 9
NECRO_CMDS = {"фраг", "рот", "крайс"} | {f"каст{i}" for i in range(1, NECRO_MAX_SLOTS + 1)}

# Банк у Аватары Ямерты — клетка «Веранда» (vnum 90001, зона «Перекресток миров»):
# game.db rooms 90001; описание клетки «...тут можно воспользоваться услугами БАНКА»;
# лог 25.12 13:18:38 «Веранда» / «Аватара Ямерта стоит тут.».
AVATAR_BANK_VNUM = "90001"
AVATAR_BANK_AREA = "Перекресток миров"
AVATAR_BANK_NAME = "Веранда"
AVATAR_HUB_VNUM = "90017"                                      # Перекресток миров после «куп 1/2» у Аватары
BANK_KEEP = 200000
BANK_REPEAT_GRACE = 8.0                                        # не повторять тот же старый статус при быстром перезаходе
MAP_STEP_TIMEOUT = 5.0                                         # ожидание подтверждения шага по MSDP, с
MAP_PORTAL_TIMEOUT = 10.0                                      # ожидание перехода через портал/Аватару, с
MAP_DOOR_RETRIES = 2                                           # попыток открыть/отпереть одну преграду в клетке
AVATAR_PORTAL_DEST = {                                         # портал Перекрестка -> клетка в городе
    "90053": "500001",                                         # Портал в Ривенделл -> Магический портал
    "90065": "100014",                                         # Портал в Элендор -> Город Элендор
    "90073": "115144",                                         # Портал в Геолант -> Город Геолант
    "90098": "198065",                                         # Портал в Фелонад -> Город Фелонад
    "90151": "450842",                                         # Портал в Гален -> Гален
    "90159": "141039",                                         # Портал в Эрдер -> Эрдер
}
DOOR_CLOSED_RE = re.compile(r"^Попробуйте сначала открыть\s+(.+?)\.?\s*$", re.I)
DOOR_SHUT_RE = re.compile(r"^(?!Вы\b|Вам\b|Не\b)(.+?)\s+закрыт[аоы]?\.?\s*$", re.I)
DOOR_LOCKED_RE = re.compile(r"^(?!Вы\b|Вам\b|Не\b)(.+?)\s+заперт[аоы]?\.?\s*$", re.I)
DOOR_NO_KEY_RE = re.compile(r"^(?:У вас нет (?:нужного |такого |подходящего )?ключа|"
                            r"У вас не оказалось (?:нужного |такого |подходящего )?ключа|"
                            r"Нет подходящего ключа|Ключ не подходит)\b", re.I)
DOOR_CANT_RE = re.compile(r"^(?:Вы не можете (?:открыть|отпереть)|Похоже, (?:тут|здесь) нет|"
                          r"Вы не видите здесь|Вам не открыть|Не получается открыть|Не удалось открыть)", re.I)
DOOR_UNLOCKED_RE = re.compile(r"^Вы отперли\b", re.I)
DOOR_OPENED_RE = re.compile(r"^Вы открыли\b", re.I)
DOOR_ALREADY_RE = re.compile(r"^(?:.*уже открыт|.*не заперт|.*и так открыт)", re.I)
MOVE_FAIL_RE = re.compile(r"^(?:Вы не можете идти в этом направлении|Вы не можете пройти|Вам не пройти|"
                          r"Путь прегражден|Что-то мешает|Вам что-то мешает|Вы слишком устали|У вас нет сил|"
                          r"Вы не можете двигаться|Вам лучше встать на ноги|Вы не можете это сделать)", re.I)
MAP_ACTION_FAIL_RE = re.compile(r"^(?:У вас нет столько наличных|Не удалось|Нет пути|Путь не найден|"
                                r"Вы не можете (?:купить|войти|пройти|использовать|сейчас)|"
                                r"Здесь нет портала|Вы не видите здесь (?:портал|такого)|"
                                r"Портал (?:закрыт|не работает)|Вам не войти|"
                                r"Не хватает денег|У вас нет денег|"
                                r"Подождите|Что вы хотите)", re.I)
DOOR_ADJ_RE = re.compile(r"((ую|юю|ый|ий|ой|ые|ие|ое|ее|ая|яя|ых|их)(ся)?|ся|сь)$", re.I)


def door_key_word(name):
    """«железную дверь» -> «двер» (как в Двери.js: основа существительного без окончания)."""
    words = (name or "").strip().split()
    if not words:
        return ""
    noun = words[0]
    for word in words:
        if not DOOR_ADJ_RE.search(word):
            noun = word
            break
    key = re.sub(r"[уюаяьиыео]+$", "", noun.lower(), flags=re.I)
    return key if len(key) >= 3 else noun.lower()


class MapRunStop(Exception):
    pass


class MapRunDetour(Exception):
    """Шаг упёрся в преграду/неизвестный переход: можно искать обход по карте."""
    def __init__(self, key, reason):
        super().__init__(reason)
        self.key = key
        self.reason = reason

IAC, DONT, DO, WONT, WILL, SB, SE, GA = 255, 254, 253, 252, 251, 250, 240, 249
MSDP = 69
M_VAR, M_VAL, T_OPEN, T_CLOSE, A_OPEN, A_CLOSE = 1, 2, 3, 4, 5, 6
MSDP_VARS = ["ROOM", "HEALTH", "HEALTH_MAX", "MANA", "MANA_MAX", "MOVEMENT", "MOVEMENT_MAX",
             "EXPERIENCE", "EXPERIENCE_MAX", "MONEY", "LEVEL", "AFFECTS"]

DIRW = {"N": "север", "S": "юг", "E": "восток", "W": "запад", "U": "вверх", "D": "вниз"}
RUDIR = {"север": "N", "юг": "S", "восток": "E", "запад": "W", "вверх": "U", "вниз": "D"}
OPP = {"N": "S", "S": "N", "E": "W", "W": "E", "U": "D", "D": "U"}
STEP = {"N": (0, -1), "S": (0, 1), "E": (1, 0), "W": (-1, 0)}

ANSI = re.compile(r"\x1b\[([0-9;]*)([A-Za-z])")
# обычная и боевая строка состояния: «… 569067C [Айлина:Великолепное] [воин дроу:Великолепное] Вых:СЮ>>»
# скобок бывает две и больше, а между первой и второй — дефис: «[я:…]-[защитник:…] [цель:…]» (а не только пробел)
PROMPT = re.compile(r"^(?P<hp>\d+)H (?P<mp>\d+)M (?P<mv>\d+)V (?P<exp>\S+) (?P<coins>\d+)C "
                    r"(?:(?P<conds>(?:\[[^\[\]]+\][ -]?)+) ?)?"
                    r"(?P<extra>[^\r\n]*?)Вых:(?P<exits>\S*?)>+ ?")
PROMPT_COND = re.compile(r"\[([^\[\]]+)\]")
COL_LIST_HEAD = "Заголовок Название столбца"
CD_READY = re.compile(r"^Вы (?:вновь|снова) можете использовать (?:заклинание|умение) '([^']+)'")


def prompt_conditions(p):
    """Условия из строки состояния: [(имя, состояние), ...] в порядке скобок."""
    out = []
    for item in PROMPT_COND.findall(p.group("conds") or ""):
        name, sep, cond = item.rpartition(":")
        if sep:
            out.append((name.strip(), cond.strip()))
    return out
MOBHEAD = re.compile(r"^(.+?) \[уровень (\d+)\], (.+)$")
MAPCH = set("+-|:~/ @mMGRO%=$\"#?_]!>.v^")


# ======================= разбор ANSI =======================
class Sgr:
    def __init__(self):
        self.fg, self.bold = None, False

    def apply(self, codes):
        for c in (codes or "0").split(";"):
            c = int(c) if c.isdigit() else 0
            if c == 0:
                self.fg, self.bold = None, False
            elif c == 1:
                self.bold = True
            elif c == 22:
                self.bold = False
            elif 30 <= c <= 37:
                self.fg = c - 30
            elif c == 39:
                self.fg = None

    def code(self):
        return ("b" if self.bold else "") + (str(self.fg) if self.fg is not None else "")


def split_colored(line, sgr):
    """Строка с ANSI -> (чистая строка, цвет каждого символа), sgr — состояние, переходит между строками."""
    chars, cols, i = [], [], 0
    for m in ANSI.finditer(line):
        for ch in line[i:m.start()]:
            chars.append(ch); cols.append(sgr.code())
        if m.group(2) == "m":
            sgr.apply(m.group(1))
        i = m.end()
    for ch in line[i:]:
        chars.append(ch); cols.append(sgr.code())
    return "".join(chars), cols


def cut_raw(raw, n):
    """Начало строки с ANSI-кодами до n видимых символов."""
    pos = vis = 0
    while pos < len(raw) and vis < n:
        m = ANSI.match(raw, pos)
        if m:
            pos = m.end()
            continue
        pos += 1
        vis += 1
    return raw[:pos]


def first_color(cols, text):
    for ch, c in zip(text, cols):
        if not ch.isspace():
            return c
    return ""


def is_map_line(s):
    return len(s) >= 9 and set(s) <= MAPCH and any(ch in s for ch in "+|:")


# ======================= база и карта =======================
def db():
    c = sqlite3.connect(DB, timeout=20)
    c.row_factory = sqlite3.Row
    return c


LIVE = {}                 # vnum -> (zone, name, exits) — увиденное по MSDP в этом запуске
_world = {}               # кеш: vnum -> [zone, name, exits]
_world_lock = threading.Lock()


def load_world():
    """Все клетки: game.db + ЗОНЫ\\*\\клетки.csv + LIVE. Выходы объединяются."""
    with _world_lock:
        if _world:
            return _world
        w = {}
        try:
            c = db()
            for r in c.execute("select vnum,zone,name,exits from rooms"):
                try:
                    ex = json.loads(r["exits"] or "{}")
                except Exception:
                    ex = {}
                w[str(r["vnum"])] = [r["zone"], r["name"], ex]
            c.close()
        except Exception as e:
            print("game.db:", e)
        for f in glob.glob(os.path.join(ZONES_DIR, "*", "клетки.csv")):
            zone = os.path.basename(os.path.dirname(f))
            try:
                rows = open(f, encoding="cp1251").read().splitlines()[1:]
            except OSError:
                continue
            for ln in rows:
                p = ln.split(";")
                if len(p) < 3 or not p[0].isdigit():
                    continue
                ex = {}
                for part in p[2].split(","):
                    if "=" in part:
                        d, v = part.split("=", 1)
                        d = RUDIR.get(d.strip())
                        if d and v.strip().isdigit():
                            ex[d] = v.strip()
                old = w.get(p[0])
                if old:
                    old[2] = {**old[2], **ex}
                else:
                    w[p[0]] = [zone, p[1], ex]
        for v, (z, n, ex) in LIVE.items():
            if v in w:
                w[v][2] = {**w[v][2], **ex}
                w[v][0] = z or w[v][0]
            else:
                w[v] = [z, n, dict(ex)]
        _world.update(w)
        return _world


def norm_zone(z):
    return (z or "").replace('"', "'").strip()


def zone_rooms(zone):
    w = load_world()
    nz = norm_zone(zone)
    return {v: (r[1], dict(r[2])) for v, r in w.items() if norm_zone(r[0]) == nz}


def dt_exits():
    """ЗОНЫ\\дт_выходы.txt (+ запрет_выходы.txt): (зона, клетка, направление) — ДТ и запреты.

    Зона и название клетки нормализуются (регистр, «ё», лишние пробелы); направление — буква N/S/E/W/U/D.
    """
    out = set()
    short = {"с": "N", "ю": "S", "в": "E", "з": "W", "вв": "U", "вн": "D", "^": "U", "v": "D"}
    for filename in ("дт_выходы.txt", "запрет_выходы.txt"):
        try:
            raw = open(os.path.join(ZONES_DIR, filename), "rb").read()
        except OSError:
            continue
        try:
            text = raw.decode("utf-8-sig")
        except UnicodeDecodeError:
            text = raw.decode("cp1251", "replace")
        for ln in text.splitlines():
            ln = ln.strip()
            if not ln or ln.startswith("#"):
                continue
            p = ln.split(";")
            if len(p) < 3:
                continue
            zone, room, word = p[0].strip(), p[1].strip(), p[2].strip().lower()
            d = RUDIR.get(word) or short.get(word) or (word.upper() if word in ("n", "s", "e", "w", "u", "d") else None)
            if not zone or not room or not d:
                continue
            out.add((_dt_zone_key(zone), _dt_room_key(room), d))
    return out


def _dt_zone_key(z):
    return re.sub(r"\s+", " ", (z or "").replace('"', "'").strip().lower().replace("ё", "е"))


def _dt_room_key(n):
    return re.sub(r"\s+", " ", (n or "").strip().lower().replace("ё", "е"))


def dt_blocked(zone, room, d, dts=None):
    """Выход (зона, клетка, направление) помечен как ДТ/запрет."""
    if dts is None:
        dts = dt_exits()
    return (_dt_zone_key(zone), _dt_room_key(room), str(d or "").upper()) in dts


def special_exits():
    """Спецвыходы из карт Mapper: vnum -> [(команда, vnum назначения)]."""
    out = defaultdict(list)
    try:
        c = db()
        for r in c.execute("select vnum,cmd,target from room_specials"):
            out[str(r["vnum"])].append((str(r["cmd"]), str(r["target"])))
        c.close()
    except sqlite3.Error:
        pass
    return out


MST = {"N": (-1, 0, 0), "S": (1, 0, 0), "W": (0, -1, 0), "E": (0, 1, 0), "U": (0, 0, 1), "D": (0, 0, -1)}


def _norm(s):
    return (s or "").lower().replace("ё", "е").replace("-", " ").strip()


def mapper_layout(c, zone, rooms):
    """Раскладка по картам MUD Mapper (X — строка, Y — столбец, L — этаж): привязка клеток по названию и соседям."""
    cells = c.execute("select x,y,l,name from mapper_rooms where zone=?", (zone,)).fetchall()
    if not cells:
        return None
    M = {(r["x"], r["y"], r["l"]): _norm(r["name"]) for r in cells}
    byname_m = defaultdict(list)
    for k, n in M.items():
        byname_m[n].append(k)
    byname_r = defaultdict(list)
    for v, (n, _) in rooms.items():
        byname_r[_norm(n)].append(v)
    match, used = {}, set()
    for n, rl in byname_r.items():
        if len(rl) == 1 and len(byname_m.get(n, [])) == 1:
            match[rl[0]] = byname_m[n][0]
            used.add(byname_m[n][0])
    if not match:
        return None

    def nb(cell, d):
        m = MST[d]
        return (cell[0] + m[0], cell[1] + m[1], cell[2] + m[2])

    changed = True
    while changed:
        changed = False
        for v, cell in list(match.items()):
            for d, w in rooms[v][1].items():
                if w in rooms and w not in match and d in MST:
                    k = nb(cell, d)
                    if k in M and k not in used and M[k] == _norm(rooms[w][0]):
                        match[w] = k; used.add(k); changed = True
        for w in [x for x in rooms if x not in match]:
            for d, t in rooms[w][1].items():
                if t in match and d in MST:
                    k = nb(match[t], OPP[d])
                    if k in M and k not in used and M[k] == _norm(rooms[w][0]):
                        match[w] = k; used.add(k); changed = True
                        break
    return {v: (k[1], k[0], k[2]) for v, k in match.items()}, len(match)


def layout(zone):
    """Раскладка зоны: по Mapper, если привязалась половина клеток, иначе обход по направлениям."""
    rooms = zone_rooms(zone)
    w = load_world()
    hid_links = []
    for a, (_, ex) in list(rooms.items()):        # скрытые проходы односторонние: достраиваем обратную связь
        for d, b in list(ex.items()):
            if b in rooms and d in OPP and OPP[d] not in rooms[b][1]:
                rooms[b][1][OPP[d]] = a
                hid_links.append([b, OPP[d], a])
    lvl, loc = {}, {}
    for start in rooms:
        if start in lvl:
            continue
        lvl[start] = 0
        loc[start] = (0, 0)
        used = {(0, 0, 0): start}
        q = deque([start])
        while q:
            a = q.popleft()
            for d, b in rooms[a][1].items():
                if b not in rooms or b in lvl:
                    continue
                if d in ("U", "D"):
                    lvl[b] = lvl[a] + (1 if d == "U" else -1)
                    p = loc[a]
                elif d in STEP:
                    lvl[b] = lvl[a]
                    p = (loc[a][0] + STEP[d][0], loc[a][1] + STEP[d][1])
                else:
                    continue
                while (lvl[b],) + p in used:
                    p = (p[0] + 1, p[1])
                loc[b] = p
                used[(lvl[b],) + p] = b
                q.append(b)
    groups, seen = [], set()
    for start in rooms:
        if start in seen:
            continue
        stack, g = [start], []
        seen.add(start)
        while stack:
            a = stack.pop()
            g.append(a)
            for b in rooms[a][1].values():
                if b in rooms and b not in seen:
                    seen.add(b); stack.append(b)
        groups.append(g)
    pos, offx = {}, 0
    for vs in groups:
        x0 = min(loc[v][0] for v in vs)
        y0 = min(loc[v][1] for v in vs)
        for v in vs:
            pos[v] = (loc[v][0] - x0 + offx, loc[v][1] - y0)
        offx += max(loc[v][0] - x0 for v in vs) + 4
    layout_kind, matched = "bfs", 0
    c = db()
    mpos = None
    try:
        pts = {str(r["vnum"]): (r["x"], r["y"], r["l"])
               for r in c.execute("select vnum,x,y,l from room_points")
               if str(r["vnum"]) in rooms}
    except sqlite3.Error:
        pts = {}
    if pts and len(pts) >= 0.5 * len(rooms):
        mpos, matched, layout_kind = pts, len(pts), "map"
    else:
        try:
            ml = mapper_layout(c, zone, rooms)
        except Exception:
            ml = None
        if ml and ml[1] >= 0.5 * len(rooms):
            mpos, matched = ml
            layout_kind = "mapper"
    if mpos:
        right = max(p[0] for p in mpos.values()) + 4
        for v in rooms:
            if v in mpos:
                pos[v] = (mpos[v][0], mpos[v][1]); lvl[v] = mpos[v][2]
        for v in [x for x in rooms if x not in mpos]:
            placed = False
            for d, t in rooms[v][1].items():
                if t in mpos and d in MST:
                    m = MST[OPP[d]]
                    cand = (pos[t][0] + m[1], pos[t][1] + m[0])
                    lvl[v] = lvl[t] + m[2]
                    while any(pos.get(o) == cand and lvl.get(o) == lvl[v] for o in mpos):
                        cand = (cand[0] + 1, cand[1])
                    pos[v] = cand
                    placed = True
                    break
            if not placed:
                pos[v] = (pos[v][0] + right, pos[v][1])
    edges, links = [], []
    for a, (n, ex) in rooms.items():
        for d, b in ex.items():
            if b in rooms and d in STEP:
                if a < b:
                    edges.append([a, b])
            elif b not in rooms:
                # [клетка, направление, зона, клетка назначения, название клетки назначения]
                links.append([a, d, w[b][0] if b in w else "?", b, w[b][1] if b in w else ""])
    sp_links = special_exits()
    for a in rooms:
        for cmd, b in sp_links.get(a, ()):
            if cmd and b in w and b not in rooms and w[b][0] != zone:
                # портальный спецвыход в другую зону: [клетка, команда, зона, клетка назначения, название]
                links.append([a, cmd, w[b][0], b, w[b][1]])
    c.execute("CREATE TABLE IF NOT EXISTS room_flags (vnum TEXT, flag TEXT, PRIMARY KEY (vnum, flag))")
    hidden = [r["vnum"] for r in c.execute("select vnum from room_flags where flag='hidden'") if r["vnum"] in rooms]
    notes = notes_map(c, set(rooms))
    c.close()
    dts = dt_exits()
    dt = [[v, d] for v, (n, ex) in rooms.items() for d in DIRW
          if (_dt_zone_key(zone), _dt_room_key(n), d) in dts]
    return {"zone": zone, "rooms": [[v, rooms[v][0], pos[v][0], pos[v][1], lvl[v]] for v in rooms],
            "edges": edges, "links": links, "hidden": hidden, "hid_links": hid_links, "notes": notes,
            "layout": layout_kind, "matched": matched, "dt": dt,
            "ud": [[a, d, ex[d], rooms[ex[d]][0], lvl[ex[d]]] for a, (n, ex) in rooms.items()
                   for d in ("U", "D") if d in ex and ex[d] in rooms]}


def ensure_notes(c):
    c.execute("CREATE TABLE IF NOT EXISTS room_notes (id INTEGER PRIMARY KEY AUTOINCREMENT, vnum TEXT, text TEXT, ts TEXT)")
    if "grp" not in [r[1] for r in c.execute("PRAGMA table_info(room_notes)")]:
        c.execute("ALTER TABLE room_notes ADD COLUMN grp TEXT")


def notes_map(c, vset):
    ensure_notes(c)
    cnt = {r[0]: r[1] for r in c.execute("select grp,count(*) from room_notes where grp is not null group by grp")}
    out = defaultdict(list)
    for r in c.execute("select id,vnum,text,ts,grp from room_notes order by id"):
        if r["vnum"] in vset:
            out[r["vnum"]].append({"id": r["id"], "text": r["text"], "ts": r["ts"], "grp": r["grp"], "n": cnt.get(r["grp"], 1)})
    return out


def find_path(a, b):
    a, b = str(a or ""), str(b or "")
    w = load_world()
    g = {v: dict(r[2]) for v, r in load_world().items()}
    for x, ex in list(g.items()):                 # скрытые проходы: обратная связь
        for d, y in list(ex.items()):
            if y in g and d in OPP and OPP[d] not in g[y]:
                g[y][OPP[d]] = x
    dts = dt_exits()
    prev, q = {a: None}, deque([a])
    while q:
        v = q.popleft()
        if v == b:
            break
        zone, name, _ = w.get(v, ("", "", {}))
        for d, n in g.get(v, {}).items():
            if n not in prev and not dt_blocked(zone, name, d, dts):
                prev[n] = (v, d); q.append(n)
    if b not in prev:
        return None
    out = []
    while prev[b]:
        v, d = prev[b]
        out.append(d); b = v
    return out[::-1]


def _avatar_portal_destination(vnum, name, w):
    """Куда ведёт «Портал в <город>» с Перекрёстка миров (известные переходы Аватары)."""
    explicit = AVATAR_PORTAL_DEST.get(str(vnum))
    if explicit and explicit in w:
        return explicit
    m = re.match(r"^Портал в\s+(.+)$", (name or "").strip(), re.I)
    if not m:
        return None
    city = _dt_zone_key(m.group(1))
    for v, (z, n, _) in w.items():
        if _dt_room_key(n) != "портал в пустоту":
            continue
        zk = _dt_zone_key(z)
        if zk == city or zk == "город " + city or zk.replace("город ", "") == city:
            return v
    if city in ("ривенделл", "ривен"):
        for v, (z, n, _) in w.items():
            if _dt_room_key(n) == "магический портал" and "ривенделл" in _dt_zone_key(z):
                return v
    return None


def _is_avatar_portal_source(vnum, zone, name):
    """Городской «Портал в пустоту» / магический портал Ривенделла ведёт на Веранду (90001)."""
    nk = _dt_room_key(name)
    if nk == "портал в пустоту":
        return True
    if str(vnum) == "500001" or (nk == "магический портал" and "ривенделл" in _dt_zone_key(zone)):
        return True
    return False


def plan_route(a, b, avoid=None):
    """Маршрут автобега: сначала по карте (без ДТ), иначе через порталы и переходы Аватары.

    Возвращает список шагов {kind: move|portal|buy|special, from, to, dir?, cmd, ...} или None.
    avoid — множество ключей уже заблокированных переходов: "move|откуда|N",
    "portal|откуда|куда", "buy|откуда|куда", "special|откуда|куда|команда" (для поиска обхода).
    """
    a, b = str(a or ""), str(b or "")
    avoid = set(avoid or ())
    w = load_world()
    if not a or not b or a not in w or b not in w:
        return None
    if a == b:
        return []
    dts = dt_exits()
    specials = special_exits()
    g = {v: dict(r[2]) for v, r in w.items()}
    for x, ex in list(g.items()):
        for d, y in list(ex.items()):
            if y in g and d in OPP and OPP[d] not in g[y]:
                g[y][OPP[d]] = x

    def direct():
        prev = {a: None}
        q = deque([a])
        while q:
            v = q.popleft()
            if v == b:
                break
            zone, name, _ = w[v]
            for d, n in g.get(v, {}).items():
                if n in prev or n not in w or d not in DIRW:
                    continue
                if dt_blocked(zone, name, d, dts):
                    continue
                if f"move|{v}|{d}" in avoid:
                    continue
                prev[n] = (v, {"kind": "move", "from": v, "to": n, "dir": d, "cmd": DIRW[d]})
                q.append(n)
        if b not in prev:
            return None
        out, cur = [], b
        while prev[cur] is not None:
            pv, st = prev[cur]
            out.append(st)
            cur = pv
        return out[::-1]

    steps = direct()
    if steps is not None:
        return steps

    prev = {a: None}
    q = deque([a])
    while q:
        v = q.popleft()
        if v == b:
            break
        zone, name, _ = w[v]

        def push(n, st):
            if n in prev or n not in w:
                return
            prev[n] = (v, st)
            q.append(n)

        for d, n in g.get(v, {}).items():
            if n in w and d in DIRW and not dt_blocked(zone, name, d, dts):
                if f"move|{v}|{d}" in avoid:
                    continue
                push(n, {"kind": "move", "from": v, "to": n, "dir": d, "cmd": DIRW[d]})
        # Порталы Аватары идут раньше общих спецвыходов карт: подтверждённая команда
        # игры — «войти портал» (а не «войти» из Mapper), и шаг остаётся kind=portal.
        if _is_avatar_portal_source(v, zone, name) and AVATAR_BANK_VNUM in w:
            if f"portal|{v}|{AVATAR_BANK_VNUM}" not in avoid:
                push(AVATAR_BANK_VNUM, {"kind": "portal", "from": v, "to": AVATAR_BANK_VNUM,
                                        "cmd": "войти портал", "label": "портал → Веранда (Аватара)"})
        if v == AVATAR_BANK_VNUM and AVATAR_HUB_VNUM in w:
            if f"buy|{v}|{AVATAR_HUB_VNUM}" not in avoid:
                push(AVATAR_HUB_VNUM, {"kind": "buy", "from": v, "to": AVATAR_HUB_VNUM,
                                       "cmd": "куп 1", "group_cmd": "куп 2",
                                       "label": "Аватара: перенос на Перекрёсток"})
        if (_dt_zone_key(zone) == _dt_zone_key("Перекресток миров")
                and _dt_room_key(name).startswith("портал в ")
                and _dt_room_key(name) != "портал в пустоту"):
            dest = _avatar_portal_destination(v, name, w)
            if dest and dest in w and f"portal|{v}|{dest}" not in avoid:
                push(dest, {"kind": "portal", "from": v, "to": dest,
                            "cmd": "войти портал", "label": f"{name} → {w[dest][0]}"})
        for cmd, n in specials.get(v, ()):
            if not cmd or not n or re.match(r"^куп\s+[12]\b", cmd.strip(), re.I):
                continue                          # платные порталы Аватары обрабатываются отдельным шагом buy
            if f"special|{v}|{n}|{cmd}" in avoid:
                continue
            push(n, {"kind": "special", "from": v, "to": n, "cmd": cmd,
                     "label": f"портал: {cmd}"})
    if b not in prev:
        return None
    out, cur = [], b
    while prev[cur] is not None:
        pv, st = prev[cur]
        out.append(st)
        cur = pv
    return out[::-1]


# ======================= гаги =======================
GAGS_TXT = os.path.join(HERE, "гаги.txt")


def jmc_to_regex(p):
    """Шаблон JMC (%0..%9 — что угодно, ^ — начало строки) -> регулярное выражение JS/Python."""
    anchored = p.startswith("^")
    p = p[1:] if anchored else p
    parts = re.split(r"%\d+", p.strip())
    rx = "(?:.*?)".join(re.escape(x) for x in parts)
    return ("^" if anchored else "") + rx


def gag_list():
    """Гаги: #substitute {…} {.} из профиля JMC персонажа + МАД ГРАФИКА\\гаги.txt (регулярки, # — комментарий)."""
    out = []
    f = profile_path(NAME) if NAME else None
    if f and os.path.exists(f):
        for ln in open(f, encoding="utf-8", errors="replace"):
            m = re.match(r"^#substitute \{(.+)\} \{\.\}", ln)
            if m:
                out.append(jmc_to_regex(m.group(1)))
    if os.path.exists(GAGS_TXT):
        for ln in open(GAGS_TXT, encoding="utf-8"):
            ln = ln.rstrip("\n")
            if ln.strip() and not ln.lstrip().startswith("#"):
                out.append(ln)
    return out


# ======================= известные мобы (для автоосмотра) =======================
CARDS_CSV = os.path.join(HERE, "карточки_мобов.csv")
BOT_DIR = os.path.join(os.path.dirname(HERE), "ТОЛСТЫЙ", "areas")
BOT_ROUTES = {"амон": {"file": "рр5_АмонСул.botp", "start": "506022", "create": "гг !обл созд север +1",
                       "pre": "", "step": 47, "rest_at": ("504035",),
                       "zone_name": "Башня Амон Сул"},   # 504035 — лестница на 3-й этаж, перед ластом
              "пустоши": {"file": "рр5_Пустоши.botp", "start": "506018", "create": "гг !обл созд север +1",
                          "pre": "реж !бот да", "step": 95}}
ZONE_AREAS = {"Башня Амон Сул", "Пустоши троллей", "Окрестности Мории", "Мория", "Лихолесье", "Лысая гора"}
BOT_WALK = {"амон": "2ws3w5n2ws2wsw2sws5wn6wn3w2n5ws7ws3ws2ws3ws2w3nen",
            "пустоши": "2ws3w5n2ws2wsw2sws5wn3w2nw2ne4nw2ne2n2w"}   # от портала Ривенделла 500001 → 506022 / 506018
WALK_RE = re.compile(r"^(?:\d*[nsewud])+$")
DIR_RU = {"n": "север", "s": "юг", "e": "восток", "w": "запад", "u": "вверх", "d": "вниз"}


def expand_walk(s):
    """«2ws3w» -> [север, север, запад, юг, запад, запад, запад] (как спидволки в окне)."""
    out = []
    for n, d in re.findall(r"(\d*)([nsewud])", (s or "").lower()):
        out += [DIR_RU[d]] * int(n or 1)
    return out
CARDS_HEAD = "дата;зона;клетка;строка в комнате;имя;уровень;класс;особенности;хиты;мана;навыки;раса;описание\n"
_known = set()
_known_loaded = []
_known_lock = threading.Lock()


def norm_line(s):
    s = re.sub(r"\s*\(x\d+\)|\s*\[\d+\]", "", s)
    s = re.sub(r"\s*\.\.\..*$", "", s)             # все ауры: «...светящийся шарик ...освящение ...огненный щит» (набор меняется — ключ не должен)
    s = re.sub(r"\s*\([^)]*\)", "", s)             # «(невидим)» и т.п.
    return s.strip().rstrip(".").lower().replace("ё", "е")


# «<в правой руке> копье древней династии <> [великолепное] ...светится» — состояние вещи в квадратных скобках
EQUIP_COND = re.compile(r"^\s*<([^>]+)>\s+(.+?)\s*\[([^\]]+)\]\s*(?:\.\.\..*)?$")


def equip_items(lines):
    """[(слот, вещь, состояние)] из строк «экип»: состояние в [..], метки (<> * ** #) в название не берём."""
    out = []
    for ln in lines:
        m = EQUIP_COND.match(ln)
        if not m:
            continue
        name = m.group(2).strip()
        while True:
            n2 = re.sub(r"\s*(?:<>|\*{1,2}|#)\s*$", "", name).strip()
            if n2 == name:
                break
            name = n2
        out.append((m.group(1).strip(), name, m.group(3).strip()))
    return out


def known_lines():
    with _known_lock:
        if _known_loaded:
            return _known
        k = set()
        try:
            c = db()
            for tbl, col in (("mob_cards", "room"), ("mob_lines", "line")):
                for (v,) in c.execute(f"select {col} from {tbl}"):
                    if v:
                        k.add(norm_line(v))
            c.close()
        except Exception as e:
            print("known:", e)
        if os.path.exists(KNOWN_TXT):
            k.update(x for x in open(KNOWN_TXT, encoding="utf-8").read().splitlines() if x)
        if os.path.exists(CARDS_CSV):
            for ln in open(CARDS_CSV, encoding="utf-8", errors="replace").read().splitlines()[1:]:
                p = ln.split(";")
                if len(p) > 3:
                    k.add(norm_line(p[3]))
        _known.update(k)
        _known_loaded.append(1)                    # не по «_known не пуст»: save_card может добавить строку раньше первой загрузки
        return _known


_mob_names = set()
_mob_names_lock = threading.Lock()


def mob_names():
    """Имена из карточек мобов (в CSV и game.db): по ним отличаем моба от игрока/питомца при входе в комнату."""
    with _mob_names_lock:
        if not _mob_names:
            try:
                c = db()
                for (n,) in c.execute("select distinct name from mob_cards"):
                    if n:
                        _mob_names.add(norm_line(n))
                c.close()
            except Exception:
                pass
            try:
                for ln in open(CARDS_CSV, encoding="utf-8", errors="replace").read().splitlines()[1:]:
                    p = ln.split(";")
                    if len(p) > 4 and p[4].strip():
                        _mob_names.add(norm_line(p[4]))
            except OSError:
                pass
        return _mob_names


@lru_cache(maxsize=1)
def csv_zone_cards(path, mtime_ns, size):
    by_zone = defaultdict(list)
    with open(path, encoding="utf-8", errors="replace") as f:
        next(f, None)
        for entry in f:
            parts = entry.rstrip("\r\n").split(";")
            if len(parts) > 6:
                by_zone[norm_line(parts[1])].append((parts[4], parts[6], parts[5], parts[3]))
    return by_zone



# после списка комнаты до строки состояния идут чужие события (чат, бой, приходы-уходы): это уже не содержимое комнаты
ROOM_END = re.compile(r"Вы |Вам |\S+ (?:сказал\S*|говорит|крикнул\S*|прошептал\S*|спросил\S*|ответил\S*|воскликнул\S*)(?=\s)"
                      r"|.* (?:вступил\S* в бой|произнес\S* магические слова|(?:прилетел|пришел|улетел|ушел|убежал)\S* (?:(?:с|на) |снизу|сверху|вниз|вверх)"
                      r"|прекратил\S* следовать|начал\S* следовать|передал\S* .*лидерство)")
MOB_POSE = re.compile(r"\b(?:стоит|стоят|сидит|сидят|летает|летают|лежит|лежат|отдыхает|отдыхают|спит|спят|сражается"
                      r"|сражаются|парит|кружит|ползает|висит)\b.*\b(?:здесь|тут)\b", re.I)
# моб вошёл в комнату: «Артиллерист I группы пришел с запада.», «Пещерные жуки приползли с востока.»,
# «Эльф путешественник прибрел с севера.» — глаголы любые на «при…», лишь бы с направлением
ARRIVE = re.compile(r"^(.+?) (при[а-яё]+) (?:с|из|от) [а-яё]+\.$")


def mob_identity(line):
    """Имя в строке комнаты без позы, противника и аур."""
    key = norm_line(line)
    pose = MOB_POSE.search(key)
    return key[:pose.start()].strip() if pose else ""


def mob_label(line, zone=""):
    """Подпись из карточки текущей зоны, включая знакомый вариант позы."""
    if not zone:
        return None
    key, identity = norm_line(line), mob_identity(line)
    try:
        with contextlib.closing(db()) as c:
            direct = c.execute("""select k.name,k.prof,k.level from mob_lines m
                                   join mob_cards k on k.zone=m.zone and k.name=m.name
                                   where m.zone=? and m.line=?""", (zone, key)).fetchone()
            if direct:
                name, prof, level = direct
                return f"{name} · {prof or '?'} · ур.{level}"
            rows = list(c.execute("""select name,prof,level,room from mob_cards where zone=?
                                      union all
                                      select k.name,k.prof,k.level,m.line from mob_lines m
                                      join mob_cards k on k.zone=m.zone and k.name=m.name
                                      where m.zone=?""", (zone, zone)))
        try:
            stamp = os.stat(CARDS_CSV)
            rows.extend(csv_zone_cards(CARDS_CSV, stamp.st_mtime_ns, stamp.st_size).get(norm_line(zone), ()))
        except OSError:
            pass
        for exact in (True, False):
            matches = {}
            for name, prof, level, observed in rows:
                if exact:
                    matched = norm_line(observed or "") == key
                else:
                    matched = identity and identity in (mob_identity(observed or ""), norm_line(name))
                if matched:
                    matches.setdefault(norm_line(name), (name, prof, level))
            if matches:
                if len(matches) == 1:
                    name, prof, level = next(iter(matches.values()))
                    return f"{name} · {prof or '?'} · ур.{level}"
                return None
    except (OSError, sqlite3.Error) as e:
        print("label:", e)
    return None


def card_room_line(ls):
    """Строка существа в ответе сервера."""
    return next((t for s in ls[1:] if (t := s.strip()) and MOB_POSE.search(t)
                 and not t.startswith(("Вы видите", "Квест", "Аффекты", "Навыки", "Хиты"))), None)


def card_matches(line, card, reply_line):
    key = norm_line(line)
    identity = mob_identity(line)
    return bool(key and (key == norm_line(reply_line or "") or key == norm_line(card["name"])
                        or re.search(r"(?<![а-яё])" + re.escape(key) + r"(?![а-яё])", norm_line(card["desc"]))
                        or (identity and identity in (mob_identity(reply_line or ""), norm_line(card["name"])))))


def mob_card_db(card, lines, zone):
    hp = "/".join(map(str, card["hp"])) if card["hp"] else ""
    mp = "/".join(map(str, card["mana"])) if card["mana"] else ""
    kind = "мирный" if any("мирн" in f.lower() for f in card["flags"]) else "моб"
    with contextlib.closing(db()) as c, c:
        c.execute("""insert into mob_cards (zone,name,level,prof,hp,mana,skills,kind,desc,room)
                     values (?,?,?,?,?,?,?,?,?,?)
                     on conflict(zone,name) do update set level=excluded.level,prof=excluded.prof,
                     hp=excluded.hp,mana=excluded.mana,skills=excluded.skills,kind=excluded.kind,
                     desc=excluded.desc,room=excluded.room""",
                  (zone, card["name"], card["level"], card["cls"], hp, mp, card["skills"], kind, card["desc"], lines[0]))
        c.executemany("insert or replace into mob_lines (zone,line,name,word) values (?,?,?,?)",
                      [(zone, key, card["name"], card["name"]) for key in dict.fromkeys(map(norm_line, lines))])
    with _mob_names_lock:
        _mob_names.add(norm_line(card["name"]))


def save_card(card, lines, zone, vnum):
    mob_card_db(card, lines, zone)
    with _known_lock:
        _known.update(map(norm_line, lines))
    clean = lambda x: str(x).replace(";", ",").replace("\n", " ")
    hp = "/".join(map(str, card["hp"])) if card["hp"] else ""
    mp = "/".join(map(str, card["mana"])) if card["mana"] else ""
    row = [time.strftime("%d.%m.%Y %H:%M"), zone, vnum or "", lines[0],
           card["name"], card["level"], card["cls"], " ".join("[%s]" % f for f in card["flags"]), hp, mp,
           card["skills"], card["race"], card["desc"]]
    with open(CARDS_CSV, "a", encoding="utf-8") as f:
        f.write((CARDS_HEAD if not f.tell() else "") + ";".join(clean(x) for x in row) + "\n")


# ======================= миникарта =======================
def parse_minimap(block):
    """block: [(чистая строка, цвета)]. Клетка — 3 символа внутри стен, шаг 4.
    Возвращает {(dx,dy): [обычные m, M, агрессивные (красная m)]} относительно @ (dy>0 — юг)."""
    rows = [(s, c) for s, c in block if "+" not in s]
    me = None
    for ri, (s, c) in enumerate(rows):
        for i, ch in enumerate(s):
            if ch == "@" and "2" in c[i]:            # я — зелёная @
                me = (i // 4, ri)
                break
        if me:
            break
    if me is None:
        for ri, (s, c) in enumerate(rows):
            i = s.find("@")
            if i >= 0:
                me = (i // 4, ri); break
    if me is None:
        return {}
    out = {}
    for ri, (s, c) in enumerate(rows):
        for col in range(0, (len(s) + 3) // 4):
            rng = range(4 * col + 1, min(len(s), 4 * col + 4))
            m = sum(1 for k in rng if s[k] == "m")
            M = sum(1 for k in rng if s[k] == "M")
            a = sum(1 for k in rng if s[k] == "m" and "1" in c[k].lstrip("b")[:1])
            if m or M:
                out[(col - me[0], ri - me[1])] = [m - a, M, a]
    return out


def mobs_to_rooms(rel, cur):
    if not cur or not rel:
        return {}
    w = load_world()
    pos = {(0, 0): cur}
    seen = {cur}
    q = deque([(cur, 0, 0)])
    while q:
        v, x, y = q.popleft()
        for d, b in w.get(v, [None, None, {}])[2].items():
            if d in STEP and b not in seen:
                nx, ny = x + STEP[d][0], y + STEP[d][1]
                if abs(nx) <= 10 and abs(ny) <= 10:
                    seen.add(b)
                    pos.setdefault((nx, ny), b)
                    q.append((b, nx, ny))
    return {pos[k]: v for k, v in rel.items() if k in pos}


# ======================= MSDP =======================
def msdp_parse(data, i=0, end=None):
    end = len(data) if end is None else end
    out, var = {}, None

    def table(i):
        depth, j = 1, i
        while j < len(data) and depth:
            if data[j] == T_OPEN:
                depth += 1
            elif data[j] == T_CLOSE:
                depth -= 1
            j += 1
        return msdp_parse(data, i, j - 1), j

    def value(i):
        if i < end and data[i] == T_OPEN:
            return table(i + 1)
        if i < end and data[i] == A_OPEN:
            arr, i = [], i + 1
            while i < end and data[i] != A_CLOSE:
                if data[i] == M_VAL:
                    v, i = value(i + 1)
                    arr.append(v)
                else:
                    i += 1
            return arr, i + 1
        j = i
        while j < end and data[j] not in (M_VAR, M_VAL, T_CLOSE, A_CLOSE):
            j += 1
        return data[i:j].decode(ENC, "replace"), j

    while i < end:
        b = data[i]
        if b == M_VAR:
            j = i + 1
            while j < end and data[j] != M_VAL:
                j += 1
            var = data[i + 1:j].decode(ENC, "replace")
            i = j
        elif b == M_VAL:
            v, i = value(i + 1)
            if var is not None:
                out[var] = v
        else:
            i += 1
    return out


# ======================= соединение с игрой =======================
PRESENCE_WORDS = os.path.join(DATA, "presence_words.txt")
PRESENCE_VOCAB = os.path.join(DATA, "presence_vocab.txt")   # настоящие слова игры (из логов): строка из незнакомых слов — тарабарщина
PRESENCE_LOG = os.path.join(HERE, "presence_calib.log")
PRESENCE_DUMP = os.path.join(HERE, "presence_dump.log")      # разбор: последние строки перед ответом на проверку / тревогой
PRESENCE_SHADOW = os.path.join(HERE, "presence_shadow.log")   # тень: серии строк без словаря, одна строка на серию
PRESENCE_SEEN = os.path.join(HERE, "presence_seen.txt")      # строки, которые уже встречались: проверка каждый раз новая, обычный текст повторяется
AUTO_MOL = True    # автопроверка всегда включена: «мол тут» на автопроверке, без выключателя


class Presence:
    """Проверка присутствия (справка ПРОВЕРКА_ПРИСУТСТВИЯ): поток строк проверки без префикса — тарабарщина
    (автопроверка) или осмысленные, но нехарактерные для обстановки строки (ручная); цвет любой, кроме чёрного.
    Строка «своя», если подходит под любое выражение из data\\presence_words.txt (словарь бота Чвырла). Остальные считаем.
    Тревога: >= 5 чужих строк за 10 с. 3 одинаковые в раунде больше не тревожат — уходят в лог/тень, окно не открывают.
    Цвет в правиле не участвует (только пишется в лог): тревога по 5 строкам за 10 с, цвет не решает.
    Каждая подозрительная строка пишется туда же; по ответу на проверку и по её исходу последние строки
    (включая те, что словарь счёл «своими») выгружаются в presence_dump.log — так видно, что именно пришло."""
    WINDOW, PER_WINDOW, QUIET = 10.0, 5, 50.0

    def __init__(self):
        self.words = []
        if os.path.exists(PRESENCE_WORDS):
            for ln in open(PRESENCE_WORDS, encoding="utf-8"):
                ln = ln.rstrip("\n")
                if ln and not ln.startswith("#"):
                    try:
                        self.words.append(re.compile(ln))
                    except re.error:
                        pass
        self.vocab = set(open(PRESENCE_VOCAB, encoding="utf-8").read().split()) if os.path.exists(PRESENCE_VOCAB) else set()
        self.seen = set()
        if os.path.exists(PRESENCE_SEEN):
            self.seen = set(open(PRESENCE_SEEN, encoding="utf-8").read().splitlines())
        self.round = 0
        self.hits = deque()                         # (время, раунд, цвет, текст)
        self.last_alarm = 0.0
        self.buf = deque(maxlen=400)                # последние строки для разбора: (время, вид, цвет, текст, №правила)
        self._last_dump = 0.0
        self.sh_seen, self.sh_hits = {}, deque()    # тень: свои повторы и серия
        self.sh_last, self.sh_armed, self.sh_alarm_t = 0.0, True, -1e9
        self.last_auto = False                      # можно жать «мол тут» без человека

    def prompt(self):
        self.round += 1

    def line(self, clean, cols, now=None, raw=None):
        """Вызывать на каждую строку игры. Вернёт список строк проверки или None. Тень только пишет лог, тревогу не трогает."""
        now = time.time() if now is None else now
        chk = self._line(clean, cols, now)
        if chk:
            self.sh_alarm_t = now                         # окно открылось: тень пометит серию alarm=1
        self.shadow(now, clean, raw)
        return chk

    def shadow(self, now, clean, raw):
        """Тень: серия >= 5 строк за 10 с без словаря (слова считаются, «своя» тоже) -> одна строка в presence_shadow.log.
        Вид строки берётся из buf (его заполнил _line). Окно, hits, seen и last_alarm не трогает.
        Нужна, чтобы увидеть, что съедает словарь на ручной проверке; включать вторым триггером — после просмотра лога."""
        if not self.buf:
            return
        t, kind, col, s, idx = self.buf[-1]
        if t != now or s != clean.strip() or kind not in ("своя", "ПнП") or re.search(r"\[\d+\]", s):
            return                                        # buf[-1] не наша строка / статус, отступ, повтор, чёрная, урон
        key = re.sub(r"\d+", "#", s.lower())
        if now - self.sh_seen.get(key, -1e9) < 600.0:     # своя память повторов, на 10 минут от первого появления
            return
        if len(self.sh_seen) > 2000:
            self.sh_seen = {k: v for k, v in self.sh_seen.items() if now - v < 600.0}
            if len(self.sh_seen) > 2000:
                self.sh_seen.clear()
        self.sh_seen[key] = now
        if now - self.sh_last >= self.WINDOW:             # окно опустело — серия кончилась, можно писать следующую
            self.sh_armed = True
        self.sh_last = now
        codes = "".join(re.findall(r"\x1b\[[\d;]*m", raw or ""))
        self.sh_hits.append((now, kind, idx, s, codes))
        while self.sh_hits and now - self.sh_hits[0][0] > self.WINDOW:
            self.sh_hits.popleft()
        if not self.sh_armed or len(self.sh_hits) < self.PER_WINDOW:
            return
        self.sh_armed = False                             # одно событие на серию
        h = list(self.sh_hits)
        own = [x[2] for x in h if x[1] == "своя"]
        cols_seen = []
        for x in h:
            if x[4] not in cols_seen:
                cols_seen.append(x[4])
        try:
            with open(PRESENCE_SHADOW, "a", encoding="utf-8") as f:
                f.write("%s %s: %d за 10 с, %d за 3.5 с | alarm=%d | своя=%d (%s) ПнП=%d | цвета %s | %s\n" % (
                    time.strftime("%d.%m %H:%M:%S"), NAME, len(h), sum(1 for x in h if now - x[0] <= 3.5), int(now - self.sh_alarm_t <= self.WINDOW),
                    len(own), ",".join(map(str, own)), len(h) - len(own),
                    " ".join(ascii(c)[:40] for c in cols_seen[:6]), " | ".join(x[3][:60] for x in h[:3])))
            if os.path.getsize(PRESENCE_SHADOW) > 100_000:      # лог не растёт: остаются последние 300 серий
                with open(PRESENCE_SHADOW, encoding="utf-8", errors="replace") as f:
                    tail = f.readlines()[-300:]
                with open(PRESENCE_SHADOW, "w", encoding="utf-8") as f:
                    f.writelines(tail)
        except (OSError, UnicodeDecodeError):
            pass

    def gibberish(self, s):
        """Только буквы и точка, заглавная в начале, >= 2 слов длиной от 4 и 60%+ из них не слова игры — тарабарщина проверки."""
        if not self.vocab or re.search(r"[^А-Яа-яЁё .]", s) or not s[:1].isupper():
            return False
        w = re.findall(r"[а-яё]{4,}", s.lower())
        return len(w) >= 2 and sum(x not in self.vocab for x in w) >= 0.6 * len(w)

    def _line(self, clean, cols, now):
        s = clean.strip()
        used = {c for ch, c in zip(clean, cols) if not ch.isspace()}
        col = used.pop() if len(used) == 1 else "*"      # "*" — в строке несколько цветов
        if re.match(r"\d+H \d+M \d+V ", s):               # строка состояния без «Вых:» (группа): PROMPT её не знает, раунд считаем здесь
            self.round += 1
            self.note(now, "статус", col, s)
            return None
        if clean[:1].isspace() or s[:1].isdigit() or not re.search(r"[А-Яа-яЁё]{2}", s):
            self.note(now, "пропуск", col, s)
            return None
        gib = self.gibberish(s)                           # короткие шаблоны словаря цепляют бессмыслицу ('(Н|н)а', ' к '): ей словарь не верим
        for i, w in enumerate(() if gib else self.words):
            if w.search(s):
                self.note(now, "своя", col, s, i)
                return None
        key = re.sub(r"\d+", "#", s.lower())
        if now - self.last_alarm >= self.QUIET:           # во время и сразу после тревоги не запоминаем и «виденность» не учитываем
            if key in self.seen:                          # уже видели такую строку: это не случайная бессмыслица проверки
                self.note(now, "видел", col, s)
                return None
            self.seen.add(key)
            try:
                with open(PRESENCE_SEEN, "a", encoding="utf-8") as f:
                    f.write(key + "\n")
            except OSError:
                pass
        if col == "0":                                    # чёрный проверка не использует
            self.note(now, "чёрная", col, s)
            return None
        self.note(now, "ПнП", col, s)
        plog("ПнП цвет %s: %s" % (col or "-", s))         # каждая подозрительная строка — в presence_calib.log (как КЛОД ЕБЛАН у JMC)
        self.hits.append((now, self.round, col, s))
        while self.hits and now - self.hits[0][0] > self.WINDOW:
            self.hits.popleft()
        if len(self.hits) >= self.PER_WINDOW:
            reason = "%d строк за %d с" % (len(self.hits), self.WINDOW)
        else:
            return None
        if now - self.last_alarm < self.QUIET:
            return None
        self.last_alarm = now
        self.last_auto = bool(AUTO_MOL)              # 5 строк за 10 с — автопроверка (ручную за скобки)
        try:                                              # строки проверки в память обычных не попадают (вдруг выпадут снова)
            self.seen -= {re.sub(r"\d+", "#", h[3].lower()) for h in self.hits}
            with open(PRESENCE_SEEN, "w", encoding="utf-8") as f:
                f.write("".join(k + "\n" for k in self.seen))
        except OSError:
            pass
        try:
            with open(PRESENCE_LOG, "a", encoding="utf-8") as f:
                f.write("%s %s: %s\n" % (time.strftime("%d.%m %H:%M:%S"), NAME, reason))
                for t, r, c, x in self.hits:
                    f.write("  %s раунд %d цвет %s  %s\n" % (time.strftime("%H:%M:%S", time.localtime(t)), r, c, x))
        except OSError:
            pass
        self.dump("тревога: " + reason)
        return [h[3] for h in self.hits]

    def note(self, now, kind, col, s, idx=None):
        """Строка в кольцевой буфер — что клиент видел и как её понял (своя / ПнП / видел / пропуск / статус)."""
        self.buf.append((now, kind, col, s, idx))

    def dump(self, tag):
        """Выгрузить последние строки в presence_dump.log: по ответу на проверку видно, что было до него.
        Пишутся и строки, которые словарь счёл «своими»: так видно, не съел ли словарь ручную проверку."""
        now = time.time()
        if now - self._last_dump < 3.0:                  # «усердно помолились» и «прошли проверку» идут подряд
            return
        self._last_dump = now
        try:
            with open(PRESENCE_DUMP, "a", encoding="utf-8") as f:
                f.write("%s ==== %s ====\n" % (time.strftime("%d.%m %H:%M:%S"), tag))
                for t, kind, col, s, idx in self.buf:
                    f.write("  %s.%03d  %-7s цвет %-5s %s%s\n" % (
                        time.strftime("%H:%M:%S", time.localtime(t)), int((t % 1) * 1000),
                        kind, col or "-", s, ("  (правило %d)" % idx) if idx is not None else ""))
        except OSError:
            pass


GRP_HEAD = r"^\s+Имя\s{2,}\S"               # заголовок таблицы: «гр» (Имя H М …) и любой «пгр …» (Имя Рег / Болезнь / Прил.сил)
GROW = r"^(\s{0,2}\d{1,2}\s|\s{2,3})\S"        # строка таблицы группы: номер (1–2 цифры) или 2–3 пробела (без номера: «  Тадия»)


SOUND_CHECK = "icq"            # звук проверки/подозрения; варианты: python server.py --sounds
SOUND_HIZ = "гонг"             # звук на сообщение Хизмедара (разработчик игры, иммплементор)
SOUNDS = {                     # (частота Гц, длительность мс); свой звук — файл data\\звуки\\<имя>.wav, он главнее
    "icq": [(784, 130), (587, 320)],                                  # «ой-ой», как сообщение в ICQ (приблизительно)
    "колокольчик": [(1319, 110), (1568, 110), (2093, 350)],
    "сирена": [(900, 220), (600, 220), (900, 220), (600, 220)],
    "гонг": [(220, 500), (165, 700)],
    "хизмедар": [(523, 100), (659, 100), (784, 100), (1047, 300)],
}


def _hidden_popen_kwargs(detached=False, os_name=None):
    """Флаги Popen: Windows — без консоли, macOS/Linux — отдельная сессия процесса."""
    if (os.name if os_name is None else os_name) == "nt":
        flags = 0x08000000                                  # CREATE_NO_WINDOW
        if detached:
            flags |= 0x00000008                             # DETACHED_PROCESS
        return {"creationflags": flags}
    return {"start_new_session": True}


def play(name):
    def run():
        try:
            wav = os.path.join(DATA, "звуки", name + ".wav")
            if os.name == "nt":
                import winsound
                if os.path.exists(wav):
                    winsound.PlaySound(wav, winsound.SND_FILENAME)
                else:
                    for f, ms in SOUNDS.get(name, []):
                        winsound.Beep(f, ms)
            elif sys.platform == "darwin":
                sound = wav if os.path.exists(wav) else "/System/Library/Sounds/Glass.aiff"
                if os.path.exists(sound):
                    subprocess.run(["/usr/bin/afplay", sound], check=False, timeout=12,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                else:
                    subprocess.run(["/usr/bin/osascript", "-e", "beep"], check=False, timeout=8,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            else:
                sys.stdout.write("\a")
                sys.stdout.flush()
        except Exception:
            pass
    threading.Thread(target=run, daemon=True).start()


def plog(msg):
    """Метка времени в presence_calib.log: когда окно проверки открылось, нажали, дошло ли до клиента и до игры."""
    try:
        with open(PRESENCE_LOG, "a", encoding="utf-8") as f:
            f.write("%s %s\n" % (time.strftime("%d.%m %H:%M:%S"), msg))
    except OSError:
        pass


def _presence_answer(name, port, auto):
    """Отправить «молиться я тут» в локальный клиент (до трёх попыток, каждая до 10 с)."""
    import urllib.request
    t0 = time.time()
    for _ in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(
                    "http://127.0.0.1:%s/send" % port,
                    os.environ.get("PRESENCE_TEST_CMD", "молиться я тут").encode("utf-8"),
                    method="POST"), timeout=10):
                pass
            plog("окно %s: «мол тут» нажато%s, клиент принял за %d мс" % (
                name, " (авто)" if auto else "", (time.time() - t0) * 1000))
            return True
        except OSError as e:
            plog("окно %s: «мол тут» не дошло до клиента: %r" % (name, e))
    return False


def _popup_without_tk(name, port, auto):
    """Запасной режим без Tk: автоответ уходит, ручная проверка видна баннером в браузере."""
    plog("окно %s: Tk недоступно, запасной режим%s" % (name, " (авто)" if auto else ""))
    if auto:
        time.sleep(0.8)
        _presence_answer(name, port, auto)
    else:
        try:
            import webbrowser
            webbrowser.open("http://127.0.0.1:%s" % port)
        except Exception:
            pass


def popup_main(name, port, lines, auto="0"):
    """Окно поверх всех при проверке присутствия: «мол тут» шлёт ответ в клиент name, «ок» переключает на его окно.
    auto="1" — автопроверка: окно само жмёт «мол тут» через 0.8 с (ручная проверка-вопрос остаётся человеку).
    Если tkinter/Tk недоступен (частая ситуация на macOS), включается запасной режим без отдельного окна."""
    auto = str(auto) == "1"
    try:
        import tkinter as tk
    except Exception as exc:
        plog("окно %s: tkinter недоступен: %s" % (name, type(exc).__name__))
        _popup_without_tk(name, port, auto)
        return
    plog("окно %s: открыто%s" % (name, " (авто)" if auto else ""))
    try:
        root = tk.Tk()
    except Exception as exc:
        plog("окно %s: Tk не создано: %s" % (name, type(exc).__name__))
        _popup_without_tk(name, port, auto)
        return
    ui = "Helvetica" if sys.platform == "darwin" else "Segoe UI"
    root.title("ПРОВЕРКА — " + name)
    root.configure(bg="#b00020")
    root.geometry("640x420+%d+%d" % (root.winfo_screenwidth() // 2 - 320, root.winfo_screenheight() // 4))
    tk.Label(root, text="ПРОВЕРКА ПРИСУТСТВИЯ\n" + name, bg="#b00020", fg="white", font=(ui, 16, "bold")).pack(pady=8)
    tk.Label(root, text=lines, bg="#b00020", fg="white", wraplength=430, font=(ui, 9)).pack()

    def mol():
        _presence_answer(name, port, auto)
        root.destroy()

    def ok():
        if sys.platform == "darwin":
            try:                                           # по возможности переключиться на окно браузера
                subprocess.run(["/usr/bin/osascript", "-e",
                                'tell application "System Events" to set frontmost of (first process whose name is in '
                                '{"Google Chrome","Microsoft Edge","Safari","Firefox","Brave Browser"}) to true'],
                               check=False, timeout=4,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            except Exception:
                pass
        elif os.name == "nt":
            import ctypes
            u = ctypes.windll.user32
            found = []
            cb = ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)(lambda h, _: found.append(h) or True)
            u.EnumWindows(cb, 0)
            for h in found:
                b = ctypes.create_unicode_buffer(200)
                u.GetWindowTextW(h, b, 200)
                if u.IsWindowVisible(h) and b.value.startswith(name + " — "):
                    u.ShowWindow(h, 9)
                    u.SetForegroundWindow(h)
                    break
        root.destroy()

    tk.Button(root, text="мол тут", width=22, height=3, command=mol, bg="#2e7d32", fg="white", activebackground="#43a047",
              font=(ui, 26, "bold")).pack(padx=10, pady=(0, 6))
    tk.Button(root, text="ок", width=3, command=ok, font=(ui, 8)).pack(side="right", padx=10, pady=4)

    def beeper():
        while True:
            play(SOUND_CHECK)
            time.sleep(5)
    threading.Thread(target=beeper, daemon=True).start()

    def top():
        try:
            root.attributes("-topmost", True)
        except Exception:
            pass
        try:
            root.lift()
        except Exception:
            pass
        root.after(1000, top)
    if not auto:                                          # автопроверка отвечает сама — поверх всех не лезем
        top()
    root.after(75000, root.destroy)                       # у проверки на ответ 1 минута
    if auto:                                              # автопроверка: не ждём человека
        root.after(800, mol)
    elif os.environ.get("PRESENCE_TEST_CMD"):             # проверка самого окна без настоящей проверки: безопасная команда и «нажатие» через 2 с
        root.after(2000, mol)
    root.mainloop()


class Mud:
    def __init__(self):
        self.hiz_t = 0.0
        self.popup_p = None
        self.presence = Presence()
        self.sock = None
        self.lock = threading.Lock()
        self.subs = []
        self.lines = []                 # весь вывод без цвета (для /log)
        self.partial = ""
        self.state = "off"              # off / charset / user / pass / game
        self.connected = False
        self.msdp_on = False
        self.sgr = Sgr()
        self.map_block = []
        self.room = None                # {name, desc[], exits, items[], mobs[]}
        self.room_stage = None          # None / name / desc / contents
        self.room_raw = []              # строки «комнаты» до «[ Exits: …]»: если Exits не пришёл — это проверка присутствия
        self.room_bound = False         # снимок комнаты сверен с текущей клеткой MSDP: подписи можно брать из её зоны
        self.room_previous_bound = False
        self.card = None
        self.card_vnum = None
        self.look_req = None            # ручной «см …»: (строка, время, клетка, зона)
        self.look_lock = threading.RLock()
        self.card_lines = None
        self.cur = None                 # {vnum, area, name, exits}
        self.cur_fresh = True           # cur подтверждён MSDP текущего подключения (после реконнекта — False)
        self.prompt_coins = None        # «…C» из последней строки состояния
        self.bank_dep = {"room": None, "coins": None, "pending": None, "at": 0.0}
        self.trail = deque(maxlen=60)
        self.mobs = {}
        self.st = {}
        self.minimap = None
        self.autolook = False
        self.yar_enabled = True
        self.yar_t = float("-inf")
        self.yar_lock = threading.Lock()
        self.debuff_lock = threading.RLock()
        self.self_aff = {}
        self.debuff_active = {}
        self.debuff_cleared = {}
        self.debuff_confirmed = set()
        self.self_morph_duration = None
        self.agri = None                # автокаст: None — как раньше (в своих зонах), True — «гг !агри» (везде), False — «гг !неагри» (нигде)
        self.leader_name = None         # текущий лидер группы (№1 в таблице) — помним с момента входа в группу
        self.profile = None
        self.necro = None               # ротация некроманта: {rotation: [индексы], announce: bool}
        self.necro_lock = threading.RLock()
        self.grp = None                 # разбираемая таблица группы
        self.group = None               # последняя таблица группы
        self.column_catalog = None      # список столбцов из «столбцы список»: [{header, name}, ...]
        self.cols_capture = None        # накопление строк списка столбцов
        self.cols_active = False        # сейчас читаем список столбцов
        self.cols_quiet = False         # список запрошен конструктором — не показывать в окне игры
        self.fl_cols = False            # фильтр окна игры: строки списка столбцов скрыты
        self.status_format = None        # последний формат строки статуса из команды «статус»
        self.look_queue = []            # [(позиция, строка моба)]
        self.room_roster_revision = 0
        self.looking = collections.deque()      # активный автоосмотр и снимок его цели
        self.nocard = {}                # строка -> сколько осмотров подряд не дали карточку
        self.not_enemy = set()          # строки, по которым 2 осмотра подряд без карточки: предмет/барьер/чармис, не враг
        self.look_skip = {}             # строка -> когда не вышло; через 5 мин пробуем снова (игроки и т.п. — зря, но не навсегда)
        self.fl_grp = False
        self.grp_show = 0               # до этого времени таблицу группы не прячем от окна игры (ручная команда «группа»)
        self.hide_map = True            # карту «реж карт да» не показывать в окне игры (она рисуется в миникарте)
        self.fl_tail = ""               # фильтр карты: недописанная строка, похожая на строку карты
        self.last_nl = True             # фильтр карты: последний показанный текст закончился переводом строки
        self.fl_open = False            # фильтр карты: блок карты начался на недописанной строке (приглашение)
        self.fl_block = []              # фильтр карты: накопленные строки возможного блока карты [(строка, длина приглашения)]
        self.pw_sent = False            # сохранённый пароль уже отправляли
        self.pw_bad = False             # игра ответила «Неправильный пароль» — больше сам не отправляю
        self.msdp_room_seq = 0          # счётчик обновлений комнаты по MSDP (подтверждение шагов автобега)
        self.map_run = None             # активный автобег с карты
        self.map_run_lock = threading.RLock()
        self.map_run_evt = threading.Event()
        self.map_run_lines = deque()    # строки игры для обработки преград/ошибок автобега

    # ---------- в браузер ----------
    def emit(self, kind, data):
        msg = json.dumps({"t": kind, "d": data}, ensure_ascii=False)
        for q in list(self.subs):
            q.put(msg)

    # ---------- список столбцов из «столбцы список» ----------
    @staticmethod
    def columns_row(line):
        """Строка списка столбцов: « H        здоровье» (формат игры « %-9s%s»)."""
        if len(line) < 11 or line[0] != " ":
            return None
        header, name = line[1:10].strip(), line[10:].strip()
        return {"header": header, "name": name} if header and name else None

    def columns_begin(self):
        self.cols_capture = []
        self.cols_active = True

    def columns_finish(self):
        """Список столбцов закончился — запоминаем его для конструктора в «Опциях»."""
        if not self.cols_active:
            return
        rows, self.cols_capture = self.cols_capture or [], None
        self.cols_active = False
        self.cols_quiet = False
        self.fl_cols = False
        if rows:
            self.column_catalog = rows
            self.emit("columns", rows)

    def columns_timeout(self):
        """Игра не ответила на «столбцы список» — снимаем режим ожидания/фильтр."""
        if self.cols_active or self.cols_quiet:
            self.cols_active = False
            self.cols_capture = None
            self.cols_quiet = False
            self.fl_cols = False

    def columns_idle_finish(self):
        """Строки списка уже пришли, а приглашение задержалось — отдаём список, не ждём его."""
        if self.cols_active and self.cols_capture:
            self.columns_finish()

    def snapshot(self):
        return {"status": "on" if self.connected else "off", "cur": self.cur, "trail": list(self.trail),
                "mobs": self.mobs, "st": self.st, "room": self.room, "card": self.card if self.card_vnum == (self.cur or {}).get("vnum") else None,
                "minimap": self.minimap,
                "group": self.group, "name": NAME,
                "columnCatalog": self.column_catalog, "statusFormat": self.status_format}

    # ---------- карта «реж карт да»: вырезать из потока в окно игры ----------
    def _fl_flush(self, out):
        blk, self.fl_block = self.fl_block, []
        small = bool(blk) and all(len(ANSI.sub("", raw).rstrip(chr(13))[k:]) == 29 for raw, k in blk)       # у края карты видно 2–3 строки, остальное пусто
        if (len(blk) >= 5 or small) and self.hide_map:      # как в finish_map: от 5 строк (или полной ширины 29) — это миникарта, в игре её нет
            raw0, k = blk[0]
            if k:                                           # первая строка карты идёт сразу за приглашением — приглашение оставляем
                out.append(cut_raw(raw0, k) + "\x1b[0m\r\n")
            elif self.fl_open:                              # приглашение уже показано без конца строки — закрыть строку
                out.append("\r\n")
        else:
            out.extend(raw + "\n" for raw, _k in blk)

    def _fl_line(self, raw, out):
        plain = ANSI.sub("", raw).rstrip("\r")
        p = PROMPT.match(plain)
        rs = (plain[p.end():] if p else plain).rstrip()
        if self.cols_quiet:                                 # список столбцов читает конструктор — в окно игры не выводим
            if not self.fl_cols:
                if COL_LIST_HEAD in rs:
                    self.fl_cols = True
                    if p:                                   # приглашение перед заголовком оставить
                        out.append(plain[:p.end()] + "\n")
                    return
            else:
                if rs.strip().startswith("---") or self.columns_row(rs):
                    return
                self.fl_cols = False
        show = time.time() < self.grp_show
        if self.fl_grp and not show:                        # таблица группы идёт только в окно группы
            if rs.startswith("---") or (not p and re.match(GROW, plain) and len(plain) > 20):
                return
            self.fl_grp = False
        if not show and re.match(GRP_HEAD, plain[p.end():] if p else plain):
            self._fl_flush(out)
            self.fl_grp = True
            if p:                                            # заголовок идёт сразу за строкой состояния — её оставить
                out.append(plain[:p.end()] + "\n")
            return
        if self.hide_map and not p and len(plain) == 29 and not plain.strip():     # пустые строки карты (она всегда 29 знаков шириной)
            return
        if self.hide_map and self.fl_block and not p and rs and set(rs) <= MAPCH:
            self.fl_block.append((raw, 0))
            return
        self._fl_flush(out)
        if self.hide_map and (is_map_line(rs) or (len(plain) - (p.end() if p else 0) == 29 and rs and set(rs) <= MAPCH and any(ch in rs for ch in "+|:"))):   # у края карты строка короче 9 знаков, но ширина всегда 29
            prev = out[-1] if out else None
            self.fl_open = (not prev.endswith("\n")) if prev else not self.last_nl
            self.fl_block.append((raw, p.end() if p else 0))
        else:
            out.append(raw + "\n")

    def map_filter(self, s):
        """Текст для окна игры: без блоков карты. Недописанная строка, похожая на карту, ждёт конца строки."""
        buf = self.fl_tail + s
        self.fl_tail = ""
        *full, tail = buf.split("\n")
        out = []
        for ln in full:
            self._fl_line(ln, out)
        plain = re.sub(r"\x1b(?:\[[0-9;]*)?$", "", ANSI.sub("", tail)).rstrip("\r")   # оборванный в середине ANSI-код не считаем
        p = PROMPT.match(plain)
        rs = (plain[p.end():] if p else plain).rstrip()
        half_prompt = (len(plain) < 100 and re.match(r"^\d+(H( |$)|$)", plain)
                       and (not p or (not rs and not plain.endswith(" "))))                # приглашение пришло не целиком
        half_prompt = half_prompt or bool(re.search(r"\x1b(?:\[[0-9;]*)?$", tail))         # оборван ANSI-код
        grp_tail = tail and time.time() >= self.grp_show and (self.fl_grp and not (p and not half_prompt)          # обрыв посреди таблицы группы
                             or (p and plain[p.end():].startswith("  ")))          # или посреди её заголовка (он идёт сразу за приглашением)
        if grp_tail or (self.hide_map and tail and ((rs and set(rs) <= MAPCH) or half_prompt or (not rs and not p and self.fl_block))):
            self.fl_tail = tail                             # возможно, середина строки карты — ждём конца строки
        elif tail:
            self._fl_flush(out)
            out.append(tail)
        res = "".join(out)
        if res:
            self.last_nl = res.endswith("\n")
        return res

    # ---------- текст ----------
    def text(self, s):
        received_at = datetime.now()
        shown = self.map_filter(s)
        if shown:
            self.emit("text", shown)
        self.partial += s
        *full, self.partial = self.partial.split("\n")
        if full:
            plain_lines = [ANSI.sub("", ln).rstrip("\r") for ln in full]
            append_game_log(LOG, plain_lines, received_at)
            self.lines.extend(plain_lines)
            for ln in full:
                try:                                    # сбой разбора строки не должен съедать остаток пакета и триггеры
                    self.parse_line(ln.rstrip("\r"))
                except Exception:
                    self.log_trace()
                plain = ANSI.sub("", ln).rstrip("\r")
                self.check_bad_pw(plain)
                p = PROMPT.match(plain)
                self.run_triggers(self.unmorph(plain[p.end():] if p else plain))
                self.druid_line(plain, p)
                self.staf_line(plain, p)
                if getattr(self, "chek_q", None):
                    self.chek_q.put(self.unmorph(plain[p.end():] if p else plain))
                if getattr(self, "res_q", None):
                    self.res_q.put(plain)
        tail = ANSI.sub("", self.partial)
        if PROMPT.match(tail):
            self.on_prompt(PROMPT.match(tail))
            self.finish_room()
            self.finish_card()
            self.finish_group()
            if self.cols_active:
                self.columns_finish()                        # приглашение после списка столбцов
        self.autologin(tail)

    def check_bad_pw(self, plain):
        if "Неправильный пароль" in plain and self.pw_sent and not self.pw_bad:
            self.pw_bad = True                              # не повторять: иначе блокировка за перебор
            self.emit("sys", "Сохранённый пароль не подошёл — введите вручную (галочка «запомнить» обновит его).")

    def autologin(self, plain):
        if self.state == "charset" and "Enter Charset" in plain:
            self.state = "user"
            self.send_raw("1")
        elif self.state == "user" and "Введите имя" in plain:
            self.state = "wait_pass"
            if not USER and self.profile:                     # триггер профиля «Введите имя своего пользователя…» -> имя
                for t in self.profile.actions:
                    if t["pattern"].startswith("Введите имя своего пользователя") and not t["body"].startswith("#"):
                        remember_account(t["body"].strip())
                        break
            if USER:
                self.send_raw(USER)
                self.emit("sys", "Имя введено. Введите пароль в строке ввода.")
            else:
                self.emit("sys", "Введите имя аккаунта в строке ввода.")
        elif self.state == "wait_pass" and "Пароль" in plain:
            if PW and not self.pw_bad:                      # сохранённый пароль — вход сам (как триггер «Пароль:» в JMC)
                self.state = "game"
                self.pw_sent = True
                self.send_raw(PW)
                self.emit("sys", "Пароль введён автоматически.")
            else:
                self.state = "pass"
                self.emit("password", True)
                self.emit("alert", f"{NAME}: игра просит пароль — введите его в строке ввода")
        self.check_bad_pw(plain)
        m = re.search(r"Пользователь: \[(.+?)\], активный персонаж: \[(.+?)\]", plain)
        if m and m.group(1) and not USER_SAVED.get("v"):
            remember_account(m.group(1))
        if (self.state in ("game", "menu") and not self.menu_sent and plain.rstrip().endswith("Ваш выбор:")
                and "Войти в игру" in "".join(self.lines[-10:])):
            self.menu_sent = True
            self.state = "menu"                     # меню аккаунта: 1) Войти в игру (как триггер «Ваш выбор: » -> 1 в профиле)
            self.send_raw("1")
        # меню персонажа после смерти не выбираем сами: там список, и «Тадия» может оказаться не тем персонажем

    @staticmethod
    def _room_key(name):
        return Mud.room_name_key(name)

    def in_avatar_bank(self):
        """Подтверждённая клетка банка у Аватары: «Веранда» (90001, Перекресток миров)."""
        if self.state != "game" or not getattr(self, "cur_fresh", True):
            return False
        cur = self.cur or {}
        if str(cur.get("vnum") or "") != AVATAR_BANK_VNUM:
            return False
        area = self._room_key(cur.get("area") or "")
        name = self._room_key(cur.get("name") or "")
        if not area or not name:
            known = load_world().get(AVATAR_BANK_VNUM) or ("", "", {})
            area = area or self._room_key(known[0])
            name = name or self._room_key(known[1])
        if area and area != self._room_key(AVATAR_BANK_AREA):
            return False
        if name and name != self._room_key(AVATAR_BANK_NAME):
            return False
        return True

    def avatar_bank_deposit(self, coins, now=None):
        """Вклад наличных в банке Аватары: оставить BANK_KEEP, только в подтверждённой клетке.
        Один и тот же старый статус не повторяет команду; при балансе <= BANK_KEEP вклад не шлётся."""
        now = time.time() if now is None else now
        if not hasattr(self, "bank_dep"):
            self.bank_dep = {"room": None, "coins": None, "pending": None, "at": 0.0}
        g = self.bank_dep
        try:
            coins = int(coins)
        except (TypeError, ValueError):
            return None
        if not self.in_avatar_bank():
            if g.get("room") is not None:                  # ушли из клетки — следующий заход начнёт новый визит
                g["room"] = None
                if now - g.get("at", 0.0) >= BANK_REPEAT_GRACE:
                    g["coins"] = None
                    g["pending"] = None
            return None
        if g.get("room") != AVATAR_BANK_VNUM:
            g["room"] = AVATAR_BANK_VNUM
            if now - g.get("at", 0.0) >= BANK_REPEAT_GRACE:
                g["coins"] = None
                g["pending"] = None
        pending = g.get("pending")
        if pending:
            if coins == pending["coins"]:
                return None                                # тот же старый статус — команду не дублируем
            if coins < pending["coins"]:
                g["pending"] = None                        # вклад (или трата) уже отразился в статусе
            elif now - pending["at"] < BANK_REPEAT_GRACE:
                return None                                # команда ещё в пути — ждём новый баланс
            else:
                g["pending"] = None
        if coins <= BANK_KEEP:
            return None                                    # оставлять нечего или уже не больше 200 000
        if coins == g.get("coins"):
            return None                                    # этот баланс уже обработан в этом визите
        amount = coins - BANK_KEEP
        if amount <= 0:
            return None
        g["coins"] = coins
        g["pending"] = {"coins": coins, "amount": amount, "at": now}
        g["at"] = now
        cmd = f"вложить {amount}"
        self.emit("sys", f"Аватара (банк): вкладываю {amount} монет, оставляю {BANK_KEEP}.")
        self.send_raw(cmd)
        return cmd

    def on_prompt(self, p):
        if self.state == "menu":                        # снова в игре: приглашение пришло
            self.state = "game"
            self.menu_sent = True
            self.emit("sys", "снова в игре")
        hp, mp, mv = int(p["hp"]), int(p["mp"]), int(p["mv"])
        st = dict(self.st)
        conds = prompt_conditions(p)
        foe = conds[-1] if len(conds) >= 2 else ("", "")      # последняя скобка — цель; перед ней «я» и, может быть, защитник
        st.update(hp=hp, mp=mp, mv=mv, exp=p["exp"], coins=int(p["coins"]), exits=p["exits"],
                  fight=[foe[0], foe[1]] if foe[0] else None)
        self.prompt_coins = int(p["coins"])
        self.last_prompt = time.time()
        if not getattr(self, "res_resumed", False) and NAME:       # после перезапуска клиента вернуть прежний автореск
            self.res_resumed = True
            try:
                with open(os.path.join(HERE, f"реск_{NAME}.txt"), encoding="utf-8") as f:
                    r = f.read().strip()
            except OSError:
                r = ""
            if r:
                self.rescue_set(r)
            rows = self.chek_saved()                    # Слот18 из запомненного экипа
            if rows:
                self.chek_slot18(rows)
        self.presence.prompt()
        grp_fight = time.time() - getattr(self, "grp_tbl_t", 0) < ROUND * 2 and any(   # бьётся кто-то из группы, хоть Зорон и нет
            (m.get("cols") or {}).get("Позиция", "").startswith("Сраж") for m in (self.group or {}).get("members") or [])
        fight_any = st.get("fight") or grp_fight
        self.rescue_tick(fight_any)
        self.yar_tick()
        for k, mk in (("hp", "hpm"), ("mp", "mpm"), ("mv", "mvm")):
            st[mk] = max(st.get(mk, 0), st[k])
        if st != self.st:
            self.st = st
            self.emit("st", st)
        self.avatar_bank_deposit(self.prompt_coins)
        if (NAME.lower() in self.DRUID and (self.cur or {}).get("area") in ZONE_AREAS
                and time.time() - getattr(self, "look_t", 0) > LOOK_EVERY):   # смотрим комнату: есть моб — землетрясение
            self.look_t = time.time()
            self.send_raw("смотреть")
        if NAME.lower() == "тадия" and getattr(self, "regen", None) is not None:
            pass
        self.fight_act()                                   # в бою кастуем/пнём/переключаемся на хилера
        self.bandage_check()                               # Зорон подлечивает Тадию перевязкой
        self.regen_keep()                                  # регенерация на обоих: кд 6 мин, живёт 30+ мин
        self.staff_check()
        self.group_poll()                                  # таблица группы 2 раза в раунд — от клиента, а не от таймера окна браузера
        if self.paladin_name():
            self.paladin_shelter_keep()
        if not getattr(self, "bot_resumed", False):       # после перезапуска продолжить бота с запомненного шага
            self.bot_resumed = True
            st = self.bot_state()
            if st.get("state") == "running" and st.get("zone") in BOT_ROUTES:
                steps = self.bot_steps(st["zone"])
                if steps:
                    self.bot["steps"] = steps
                    if not (getattr(self, "bot_thread", None) and self.bot_thread.is_alive()):
                        self.bot_thread = threading.Thread(target=self.bot_loop, daemon=True)
                        self.bot_thread.start()
                        self.bot_say("продолжаю с шага %d после перезапуска" % (st.get("i", 0) + 1))
        if self.state in ("wait_pass", "pass", "game") and not self.msdp_on:
            self.state = "game"
            self.request_msdp()

    def parse_line(self, raw):
        clean, cols = split_colored(raw, self.sgr)
        low = clean.lower()                                # исход проверки: по нему видно, поймали её или нет
        self.affects_line(clean)
        if getattr(self, "bot_acts", None):
            for a in list(self.bot_acts):
                if time.time() > a["until"]:
                    self.bot_acts.remove(a)
                    continue
                if not a["fired"] and a["rx"].search(clean):
                    a["fired"] = True
                    self.bot_acts.remove(a)
                    self.emit("sys", "бот-триггер: " + clean.strip()[:70])
                    import jmcprofile as _jp
                    for c in _jp.split_cmds(a["body"]):
                        c = c.strip()
                        if not c:
                            continue
                        c = c.replace("$pWeapon", "коса" if NAME.lower() == "тадия" else "контос")
                        m_rep = re.match(r"#(\d+)\s+(.*)$", c)
                        if m_rep:
                            for _ in range(int(m_rep.group(1))):
                                self.send_alias(m_rep.group(2))
                        else:
                            self.send_alias(c)
        if self.state == "menu":                           # в меню аккаунта игровые строки не разбираем
            if getattr(self, "map_run", None) and self.map_run.get("state") == "running":
                self.stop_map_run("меню/смерть", quiet=True)
            if PROMPT.match(clean):
                self.state = "game"
                self.menu_sent = True
                self.emit("sys", "снова в игре")
            elif (not self.menu_sent and clean.strip() == "Ваш выбор:"
                  and "Войти в игру" in "".join(self.lines[-10:])):
                self.menu_sent = True                      # приглашение меню пришло отдельной строкой
                self.send_raw("1")
            return
        if clean.strip().startswith("Вы мертвы"):          # смерть: игра уходит в меню персонажа — там только выбор пункта
            self.state = "menu"
            if getattr(self, "map_run", None) and self.map_run.get("state") == "running":
                self.stop_map_run("смерть", quiet=True)
            with self.debuff_lock:
                self.debuff_active.clear()
                self.debuff_cleared.clear()
                self.debuff_confirmed.clear()
                self.self_morph_duration = None
            self.menu_sent = False
            self.emit("sys", "Вы мертвы — выбираю «1) Войти в игру»")
            if getattr(self, "bot", {}).get("run"):
                self.bot_stop()                            # бот после смерти не продолжает с середины маршрута
                self.bot_say("смерть — остановился на шаге %d" % (self.bot.get("i", 0) + 1))
            return
        prompt = PROMPT.match(clean)
        game_line = (clean[prompt.end():] if prompt else clean).strip()
        self.map_run_feed(game_line)
        self.track_area_xp(game_line)
        self.self_debuff_line(game_line)
        if self.paladin_name():
            self.paladin_urgent_line(game_line)
            self.paladin_shelter_line(clean[prompt.end():] if prompt else clean, bool(prompt))
        # групповые команды в чате (фк): «!чин все» — ремонт; «!агри»/«!неагри»/«!не агри» — автокаст
        mg = re.match(r'^(?:Вы сказали|(.+?) сказал[аи]?) группе: "!(.+?)"\s*$', clean.strip())
        if mg:
            who = (mg.group(1) or "").strip()
            cmd = re.sub(r"\s+", "", mg.group(2)).lower()      # «не агри» = «неагри»
            if cmd in ("чин все", "чинить все") and (not who or self.is_ours(who)):
                self.group_cmd_t = time.time()
                self.send_raw("чинить все")
                self.emit("sys", "группа: чиню себя" + ((" (" + who + ")") if who else ""))
            elif cmd in ("агри", "неагри"):
                # автокаст — только от текущего лидера группы (его помним с момента входа в группу)
                if self.is_leader(who or NAME):
                    self.set_agri(cmd == "агри", who)
            return
        # дошли по «путь ремонт»: игра пишет «Вы достигли пункта назначения.» — кричим группе чиниться
        if (clean.strip().startswith("Вы достигли пункта назначения")
                and getattr(self, "repair_wait", 0) and time.time() - self.repair_wait < 120):
            self.repair_wait = 0
            self.repair_arrived = self.repair_sent = time.time()
            self.send_raw("гг !чин все")
            self.emit("sys", "ремонт: дошли — «гг !чин все»")
        if getattr(self, "creating", False) and "должны еще" in clean:
            self.creating = False                        # +1 пока недоступен — создаём обычную сложность
            self.emit("sys", "+1 пока нельзя (нужно ещё 8 заданий) — создаю обычную область")
            self.send_cmd("гг !обл созд север")
        if "пока не можете применять это заклинание" in low:
            self.quake_guard = time.time() + 4            # кд заклинания ещё не прошёл — не бьём в стену
        m_obl = re.match(r"^(.+?) потерял\S* часть своего мастерства", game_line)
        if m_obl and m_obl.group(1).strip().lower() not in ("вы", NAME.lower()):
            self.afflict(self.member_by_form(m_obl.group(1).strip()) or m_obl.group(1).strip(), "забв")
        if (re.search(r"Вам лучше встать на ноги|Вы упали(?: и больно ударились)?\.|сбил\S* вас с ног|Вы полетели на землю", clean)
                and time.time() >= getattr(self, "stand_t", 0)):
            self.stand_t = time.time() + 1.5
            self.send_raw("вст")
        if "создал экземпляр зоны" in clean or "создан экземпляр зоны" in clean:
            self.obl_save((getattr(self, "bot", {}) or {}).get("zone", ""))   # помним время: КД 60 мин
        if "Руны охранного свитка" in clean:              # сработал охранный свиток: унесло, хитов мало
            self.bandage_t = 0                            # перевязка сразу, без паузы
            if time.time() >= getattr(self, "mst_t", 0):  # бой пошёл не по плану — сразу в ренту, не ждём «Мст» в таблице
                self.mst_t = time.time() + 300
                self.send_raw("путь рента")
            self.emit("sys", "охранный свиток сработал — путь рента, перевязка")
        if (clean.strip().startswith("Вы ослепли") and (NAME or "").lower() in ("тадия", "зорон")
                and not self.oliron_ok((self.group or {}).get("members") or []) and time.time() >= getattr(self, "dm_t", 0)):
            self.dm_t = time.time() + ROUND               # строка приходит раньше таблицы; дальше — debuff_mass по столбцу «Слеп»
            self.emit("sys", "ослепли, Олирон не снимает — слово света")
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw("к слов.свет")
            self.mass_pend = ("слеп", time.time())
        mp = getattr(self, "mass_pend", None)            # наш массовый каст ещё в очереди игры, а снял кто-то другой — отменяем
        if mp and time.time() - mp[1] < 8:
            if clean.strip().startswith("Вы произнесли магические слова"):
                self.mass_pend = None                     # наш каст ушёл — отменять нечего
            elif mp[0] == "слеп" and re.match(r"^(Вы прозрели|\S+ прозрел)", clean.strip()):
                self.mass_pend = None
                self.send_raw("очистить")
                self.emit("sys", "слепоту сняли раньше нас — слово света отменил (очистить)")
        if clean.startswith("Вы прекратили следовать") and time.time() >= getattr(self, "refollow_t", 0):
            self.refollow_t = time.time() + 15            # смерть/обрыв рвёт «след» — через 3 с идём за лидером снова
            threading.Timer(3.0, self.refollow).start()
        # страх: бегут ровно на одну клетку — «Вы убежали на юг»; свой шаг возвращаем. Кто-то другой убежал — не наше дело.
        m_fear = re.match(r"^(?:Вы|([А-ЯЁ][^.!]*?)) убежал[аи]? на (север|юг|восток|запад)", clean.strip())
        if m_fear:
            who = (m_fear.group(1) or "").strip()
            d = m_fear.group(2)
            if not who or who.lower() in ("вы", (NAME or "").lower()):
                opp = {"север": "юг", "юг": "север", "восток": "запад", "запад": "восток"}[d]
                self.send_raw(opp)
                self.emit("sys", "страх: убежали на %s — возвращаюсь (%s)" % (d, opp))
        m_cast = None
        if re.match(r"^Вы хотите (есть|пить)", clean.strip()):
            self.hunger_fix()                             # голод/жажда: насыщение
        if "не смогли удержать" in low and "выронили" in low:   # слабость выбила оружие: поднять и надеть (как #action в JMC)
            threading.Thread(target=self.pick_dropped, daemon=True).start()
        if "мгновенно исцеляется от смертельной раны" in low and (self.cur or {}).get("vnum") == "503102" \
                and time.time() >= getattr(self, "heart_t", 0):
            self.heart_t = time.time() + 3               # сердце открылось — бьём лучом
            self.emit("sys", "сердце бури исцеляется — пронзить лучом")
            for _ in range(5):
                self.send_raw("пронзить сердце бури")
        if getattr(self, "regen", None) is not None:
            m_r = re.search(r"(тадия|зорон).*?(\d+):(\d+)", low)
            if m_r:
                self.regen[m_r.group(1)] = int(m_r.group(2)) * 60 + int(m_r.group(3))
        if re.search(r"(^|> )ваш посох", low) and ("утратил силу" in low or "потерял силу" in low or "потеряла силу" in low
                               or "погас" in low or "сила покинула" in low):
            if NAME.lower() == "тадия" and time.time() - getattr(self, "staff_cast_t", 0) > 30:
                self.staff_cast_t = time.time()           # посох только у друида (Тадия)
                self.send_raw("гг ПОСОХ КОНЧИЛСЯ, ЗАРЯДИ")
                lead = next((m for m in (self.group or {}).get("members") or [] if re.match(r"^1\s", m["name"])), None)
                lead_nm = ((lead or {}).get("real") or (lead or {}).get("name") or "").lower()
                if "тади" in lead_nm or "зорон" in lead_nm:
                    self.send_alias("заряжай")             # лидер наш — заряжаем сами (алиас профиля, а не команда игры)
                    self.emit("sys", "посох потерял силу — гг и заряжай (лидер %s)" % lead_nm)
                else:
                    self.emit("sys", "посох потерял силу — гг, зарядку даст лидер (%s)" % (lead_nm or "лидер неизвестен"))
        if "маг" in low and "пос" in low and "зем" in low:
            m_t = re.search(r"(\d+):(\d+)", clean)
            if m_t:
                self.staff_until = time.time() + int(m_t.group(1)) * 60 + int(m_t.group(2))
                self.emit("sys", "посох земли: остаток %s" % m_t.group(0))
        # каменное проклятие: столбца в «пгр» нет, поэтому ловим по строке «Мряка начал медленно превращаться в камень...»
        m_pet = re.match(r"^(?:Вы|(.+?)) (?:начал|стал)[аи]? (?:медленно )?(?:(?:превращаться|обращаться) в камень|каменеть)",
                         game_line)
        if m_pet:
            who = (m_pet.group(1) or "").strip()
            if who and who.lower() not in ("вы", (NAME or "").lower()):   # себя не лечим: на Тадию свиток читает Зорон, на Зорона — Тадия
                nm = self.group_member(who)
                if nm:
                    self.petrifying = {k: t for k, t in getattr(self, "petrifying", {}).items() if t > time.time()}
                    self.petrifying[nm.lower()] = time.time() + 60
                    self.afflict(nm, "камен")
        # подтверждения снятия: отодвигаем следующий каст, чтобы зря не жечь фляги, свитки и освобождения
        for pat, kind in ((r"^Утраченное мастерство вернулось к (.+?)\.?$", "забв"),
                          (r"^Черное безмолвие отступило от (.+?)\.?$", "молч"),
                          (r"^Живительная сила заполнила (.+?),", "камен")):
            mm = re.match(pat, clean.strip())
            if mm:
                self.aff_clear(mm.group(1).strip(), kind)
        if clean.strip().startswith("Болезнь отступила"):      # «Болезнь отступила, вы снова здоровы.»
            self.aff_clear(None, "болезнь")
        if clean.strip().startswith("Вы снова можете двигаться"):
            self.aff_clear(NAME, "холд")
        if "вы усердно помолились" in low:
            self.presence.dump("ответ на проверку: " + clean.strip()[:140])
        elif "древние осколки" in low and ("взял" in low or "взяла" in low or "дал" in low):
            vn = (self.cur or {}).get("vnum", "")
            if low.startswith("вы взяли") or "дал вам древние осколки" in low:
                self.shards = getattr(self, "shards", 0) + 1
                if vn:
                    self.shard_done = getattr(self, "shard_done", set()) | {vn}
            elif low.startswith("вы дали"):
                self.shards = 0
            if vn:
                try:
                    with open(os.path.join(HERE, f"осколки_{NAME}.log"), "a", encoding="utf-8") as f:
                        f.write(f"{time.strftime('%d.%m %H:%M:%S')} {vn} {clean.strip()[:140]}\n")
                except OSError:
                    pass
                self.emit("sys", f"ОСКОЛОК: клетка {vn}")
        if "R.I.P." in clean:
            self.kill_n = getattr(self, "kill_n", 0) + 1   # трупы обираем не сразу, а перед выходом из клетки
            m_dead = re.match(r"^(.+?) мертв", clean.strip())
            if m_dead and self.room and m_dead.group(1).strip().lower() not in ("кто-то", "кто-либо"):
                key = m_dead.group(1).strip().lower()
                self.room["mobs"] = [m for m in self.room["mobs"] if key not in m[0].lower()]
        elif "прошли проверку на ботинг" in low:
            self.presence.dump("проверка пройдена: " + clean.strip()[:140])
        elif "не прошли автоматическую проверку" in low:
            self.presence.dump("проверка НЕ пройдена: " + clean.strip()[:140])
        # строка состояния в начале строки (после неё может идти миникарта)
        p = PROMPT.match(clean)
        raw_tail = raw
        if p:
            self.on_prompt(p)
            self.finish_room()
            self.finish_card()
            self.finish_group()                              # приглашение закрывает и таблицу группы: иначе она теряется
            k = p.end()
            raw_tail = raw[len(cut_raw(raw, k)):]            # ANSI без приглашения — для лога тени
            clean, cols = clean[k:], cols[k:]
            if self.cols_active and not clean.strip():
                self.columns_finish()                        # приглашение после списка — список закончился
            if not clean.strip():
                return
        # список столбцов «столбцы список» (конструктор в «Опциях»)
        if COL_LIST_HEAD in clean:
            self.columns_begin()
            return
        if self.cols_active:
            if clean.strip().startswith("---"):
                return
            row = self.columns_row(clean)
            if row:
                self.cols_capture.append(row)
                return
            self.columns_finish()
        # формат строки статуса из команды «статус»
        m_status = re.search(r"(?:Текущий формат статуса|Новый формат статуса для '[^']*'):\s*(.*?)\s*$", clean)
        if m_status:
            self.status_format = m_status.group(1)
            self.emit("status_format", self.status_format)
        # откат кд: «Вы вновь можете использовать заклинание/умение 'имя'»
        m_cd = CD_READY.match(clean.strip())
        if m_cd:
            self.ability_ready(m_cd.group(1))
        if clean.strip().startswith("Вы приняты в группу") and self.is_necro():
            if self.necro_state().get("announce", True):
                self.necro_say_info()
        # моб вошёл в комнату («Артиллерист I группы пришел с запада.») — землетрясение сразу, не ждём разбора комнаты
        if ARRIVE.match(clean.strip()) or re.search(r"\b(?:уш[её]л[аи]?|ушли|улетел[аи]?|убежал[аи]?)\b|R\.I\.P\.", clean):
            self.room_roster_revision += 1
        self.mob_arrived(clean)
        # таблица группы (команды гр / группа / пгр)
        if re.match(GRP_HEAD, clean):
            if self.grp is not None and self.grp.get("rows"):
                self.finish_group()                          # новая таблица пришла раньше закрытия старой — не теряем её
            self.grp = {"head": clean.rstrip(), "rows": [], "t": time.strftime("%H:%M:%S")}
            return
        if self.grp is not None:
            if clean.startswith("---"):
                return
            if re.match(GROW, clean) and len(clean) > 20:
                self.grp["rows"].append(clean.rstrip())
                return
            self.finish_group()
        # миникарта
        if is_map_line(clean.rstrip()) or (self.map_block and set(clean.rstrip()) <= MAPCH and clean.strip()):
            self.map_block.append((clean.rstrip(), cols[:len(clean.rstrip())]))
            return
        if self.map_block:
            self.finish_map()
        # карточка моба
        m = MOBHEAD.match(clean.strip())
        if m and first_color(cols, clean).startswith("b7"):
            self.finish_room()
            self.card_lines = [clean.strip()]
            return
        if self.card_lines is not None:
            self.card_lines.append(clean.rstrip())
            if re.search(r"состояни", clean) or len(self.card_lines) > 40:
                self.finish_card()
            return
        # комната
        fc = first_color(cols, clean)
        if (fc in ("6", "b6") and clean.strip() and not clean.startswith((" ", "[")) and len(clean.strip()) < 80
                and self.room_stage is None):            # игроки в комнате тоже бирюзовые — не путать с названием
            self.finish_room()
            self.room_previous = self.room
            self.room_previous_bound = getattr(self, "room_bound", False)
            self.room_bound = False
            self.room = {"name": clean.strip(), "desc": [], "exits": "", "items": [], "mobs": [], "cr": 0}
            self.room_stage = "desc"
            # бирюзовую строку запоминаем: если «[ Exits: …]» так и не придёт, это не комната, а проверка присутствия
            self.room_raw = [(clean.rstrip(), cols[:len(clean.rstrip())], raw_tail)]
            return
        if self.room_stage == "desc":
            if clean.strip().startswith("[ Exits:"):
                self.room["exits"] = clean.strip()[8:-1].strip()
                self.room_stage = "contents"
            else:
                self.room["desc"].append(clean.strip())
                self.room_raw.append((clean.rstrip(), cols[:len(clean.rstrip())], raw_tail))
            return
        if self.room_stage == "contents":
            if not clean.strip():
                return
            txt = clean.strip()
            if txt.startswith("[Зона") or txt.startswith("["):   # подсказка зоны/служебная строка — не моб и не считаем в нумерации
                return
            if ROOM_END.match(txt):     # событие после комнаты («Вы достигли пункта назначения.»), не моб
                self.finish_room()
                return
            if fc in ("3", "b3"):
                self.room["items"].append([txt, fc])
                if re.search(r" (летает|стоит|сидит|отдыхает|спит|лежит|сражается)[^.]*здесь", txt):
                    self.room["cr"] += 1                    # игрок/группа окрашены как предметы, но в нумерации «N.» считаются
                return
            # содержимое клетки: существа игра отдаёт цветом b5 (или строкой «… стоит/сидит/летает … здесь/тут»)
            if fc == "b5" or MOB_POSE.search(txt):
                self.room["mobs"].append([txt, fc, None, self.room["cr"]])     # [строка, цвет, подпись, место среди существ]
                self.room["cr"] += 1
                return
            if fc in ("6", "b6"):
                # бирюзовое внутри содержимого: игрок в клетке (занимает номер) либо проверка присутствия
                if re.search(r" (летает|стоит|сидит|отдыхает|спит|лежит)[^.]*здесь", txt):
                    self.room["mobs"].append([txt, fc, None, self.room["cr"]])
                    self.room["cr"] += 1
                else:
                    self.presence_feed(clean, cols, raw_tail)
                return
            # всё остальное — не содержимое клетки: строки «реж …», бой, касты, таблицы. Не считаем и не осматриваем.
            return
        # проверка присутствия / опасное
        self.presence_feed(clean, cols, raw_tail)

    def track_polymorph(self, old, members):
        """Полиморф: в прошлом чеке на месте N был X, теперь на месте N другое имя (и больше ничего не изменилось) — это X."""
        al = self.alias = getattr(self, "alias", {})
        names = [re.sub(r"^\d+\s+", "", m["name"]) for m in members]      # без номера: он меняется при сортировке
        back = [k for k, v in al.items() if v in names]        # настоящее имя вернулось
        for k in back:
            del al[k]
        if back or not old:
            return
        prev = [re.sub(r"^\d+\s+", "", m["name"]) for m in old["members"]]
        import difflib     # группа может расти/сжиматься: сопоставляем по порядку, «замена» одинаковой длины = полиморф
        for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, prev, names, autojunk=False).get_opcodes():
            if tag == "replace" and i2 - i1 == j2 - j1:
                for a, b in zip(prev[i1:i2], names[j1:j2]):
                    if a in names or b in prev:     # таблица сортируется по хитам — перестановка не полиморф
                        continue
                    if b[:1].isupper():             # имя с большой буквы — это персонаж вернулся из облика, не новый морф
                        al.pop(a.lower(), None)
                        continue
                    real = al.get(a.lower(), a)     # зверь -> зверь: настоящее имя берём у прошлого облика
                    if not real[:1].isupper():      # настоящего имени не знаем (окно перезапущено во время морфа)
                        continue
                    al.pop(a.lower(), None)
                    al[b.lower()] = real
                    self.emit("sys", f"Полиморф: {b} = {al[b.lower()]}")

    def unmorph(self, ln):
        m = re.match(r"(\S+)( сказал\S* (?:группе|вам): )", ln)
        o = m and getattr(self, "alias", {}).get(m.group(1).lower())
        return o + ln[m.end(1):] if o else ln

    @staticmethod
    def aff_on(v):
        """Столбец группы: «Н» — аффекта нет; «Д», таймер «0:33» или число (Укр: -3 уровня) — есть."""
        return (v or "").strip() not in ("", "Н", "-", "0:00")

    def finish_group(self):
        g, self.grp = self.grp, None
        if not g:
            return
        head = g["head"]
        cols = [(m.start(), m.group()) for m in re.finditer(r"\S+", head)]
        vals = [(s, w) for s, w in cols[1:] if w not in ("H", "М", "M", "V", "Позиция")]
        members = []
        for row in g["rows"]:
            # значения столбцов-аффектов: каждое слово строки — тому заголовку, с которым больше всего перекрывается
            # (таймер «3:35» шире заголовка «Яд» и раньше резался на «3:3» в Яд и «5 Н» в соседнюю Болезнь)
            got = {}
            v0 = vals[0][0] - 2 if vals else len(row)
            for t in re.finditer(r"\S+", row):
                if t.start() < v0:
                    continue                                  # имя, полоски хп и позиция — до первого столбца-аффекта
                best = max(vals, key=lambda h: (min(t.end(), h[0] + len(h[1])) - max(t.start(), h[0]),
                                                -abs((t.start() + t.end()) / 2 - (h[0] + len(h[1]) / 2))))
                got.setdefault(best[1], t.group())
            pos_i = next((s for s, w in cols if w == "Позиция"), None)
            h_i = next((s for s, w in cols if w == "H"), 20)
            name = row[:h_i - 3].strip()
            ld = "*" in name                                  # красная «*» у имени — обрыв связи (ЛД), не часть имени
            m = {"name": name.replace("*", "").strip(), "cols": {}, "ld": ld}
            for s, w in cols[1:]:
                if w in ("H", "М", "M", "V"):
                    seg = row[max(0, s - 4):s + 3]
                    m["cols"][w] = seg.count("#") + seg.count("¦")
                elif w == "Позиция":
                    m["cols"][w] = next((t.group() for t in re.finditer(r"\S+", row)
                                         if t.end() > s and t.start() < s + 10), "")
                else:
                    m["cols"][w] = got.get(w, "")
            members.append(m)
        if time.time() - getattr(self, "regen_ask_t", 0) < 5 and any(w.lower().startswith("рег") for _, w in cols[1:]):
            self.regen_ask_t = 0                          # ответ «пгр реген»: только реген, полную таблицу не подменяем
            al = getattr(self, "alias", {})
            for x in members:
                nm0 = re.sub(r"^\d+\s+", "", x["name"]).strip()
                x["real"] = al.get(nm0.lower()) or nm0
            self.regen_pick_table([w for _, w in cols[1:]], members)
            return
        if "H" not in [w for _, w in cols[1:]]:          # частичная таблица «пгр …» (прил.сил, боле здоро ряд …):
            key = lambda x: re.sub(r"^\d+\s+", "", x["name"]).replace("*", "").strip().lower()
            by = {key(x): x for x in (self.group or {}).get("members") or []}
            for x in members:                            # столбцы вливаем в основную таблицу, её не подменяем
                if key(x) in by:
                    by[key(x)]["cols"].update(x["cols"])
            self.refresh_summon_eligibility(by.values())
            return
        self.track_polymorph(getattr(self, "group", None), members)
        self.group = {"t": g["t"], "head": [w for _, w in cols[1:]], "members": members}
        self.grp_tbl_t = time.time()                     # когда таблица пришла (keep_group просит свежую)
        self.emit("group", self.group)
        al = getattr(self, "alias", {})                   # морф: имя зверя -> настоящее (track_polymorph по таблице)
        for x in members:
            x["real"] = al.get(re.sub(r"^\d+\s+", "", x["name"]).strip().lower()) or re.sub(r"^\d+\s+", "", x["name"]).strip()
        self.refresh_summon_eligibility(members)
        lead = next((x for x in members if re.match(r"^1\s", x["name"])), None)   # помним текущего лидера группы
        if lead:
            self.leader_name = lead.get("real") or re.sub(r"^\d+\s+", "", lead["name"]).strip()
        me = next((x for x in members if norm_line(NAME) == norm_line(x["real"])), None)
        self.self_aff = ({k: self.aff_on(me["cols"].get(k))
                          for k in ("Молч", "Холд", "Забв", "Укр", "Прокл", "Яд", "Болезнь")} if me else {})
        if me:
            self.sync_self_debuffs(me["cols"])
        if self.paladin_name():
            self.paladin_dispel(members)
            return
        muted = bool(self.self_aff.get("Молч"))                    # молчим — кастовать не можем вообще
        # забвение (забыты касты), холд (не двигаемся) и УД (режет уровень и раскачку) — сначала снимаем с себя флягой
        crippled = muted or bool(self.self_aff.get("Забв")) or bool(self.self_aff.get("Холд")) or bool(self.self_aff.get("Укр"))
        urgent = any(
            self.aff_on(m["cols"].get(col))
            for m in members if not m.get("ld")
            for col in ("Молч", "Холд", "Укр", "Забв")
        ) or any(t > time.time() for t in getattr(self, "petrifying", {}).values())
        if urgent:
            if getattr(self, "mass_pend", None):
                self.mass_pend = None
                self.send_raw("очистить")
        for m in members:
            nm = m["real"]
            if not nm:
                continue
            if "тади" in nm.lower():                     # в облике имя «Подгорная гнома Тадия» — приводим к своему
                nm = "Тадия"
            elif "зорон" in nm.lower():
                nm = "Зорон"
            if nm.lower() == NAME.lower():                # своё состояние — в первую очередь
                if (m["cols"].get("Голод") or "").strip().upper() == "Д":
                    self.hunger_fix()
                continue
            if re.match(r"^1\s", m["name"]):              # лидер всегда под номером 1; молчим — перевязка (умение) ему
                self.leader_free(nm, m)
            self.partner_free(nm, m)                      # напарник в холде/молчании: Зорон Тадии перевязку, Тадия Зорону ор
            if self.aff_on(m["cols"].get("Забв")) and (
                not crippled or (self.flask_target(nm, m) and not (muted or self.self_aff.get("Холд")))
            ):
                self.afflict(nm, "забв")
            if crippled:
                continue
            if (m["cols"].get("Голод") or "").strip().upper() == "Д":
                self.hunger_fix(nm)                       # голоден согрупник — насыщение на него
            pol_s = self.pol_secs(m)                      # длительность морфа: 0:18 / 18
            if pol_s is not None:
                if not hasattr(self, "poly_now"):
                    self.poly_now = {}
                if not hasattr(self, "poly_init"):
                    self.poly_init = {}
                if self.poly_now.get(nm.lower()) is None:     # морф только прилетел: запоминаем его градацию
                    self.poly_init[nm.lower()] = pol_s
                self.poly_now[nm.lower()] = pol_s
                if self.poly_init.get(nm.lower(), pol_s) <= 20:   # градация <= 6 (<= 20 с) — пробуем рм; больше 20 с — ждём
                    self.morph_try(m, nm)
            else:
                if hasattr(self, "poly_now"):
                    self.poly_now[nm.lower()] = None
                getattr(self, "poly_init", {}).pop(nm.lower(), None)
                getattr(self, "poly_try", {}).pop(nm.lower(), None)
        if not urgent:
            self.debuff_mass(members, me)
        if not getattr(self, "cols_logged", False) and members:
            self.cols_logged = True
            self.emit("sys", "столбцы группы: " + " ".join(w for _, w in cols[1:]))   # видно, каких дебафф-столбцов нет
        # авто-призыв выключен: когда напарник уехал реколом по делам, призыв только мешает
        # self.summon_check(members)

    def finish_map(self):
        blk, self.map_block = self.map_block, []
        if len(blk) < 5:
            return
        self.minimap = [[s, c] for s, c in blk]
        self.emit("minimap", self.minimap)
        if self.cur:
            self.mobs = {k: v for k, v in mobs_to_rooms(parse_minimap(blk), self.cur["vnum"]).items()}
            self.emit("mobs", self.mobs)

    def finish_room(self):
        stage, self.room_stage = self.room_stage, None       # сбрасываем сразу: сбой ниже не оставит комнату «открытой» навсегда
        if stage == "desc":
            self.room = self.room_previous
            self.room_bound = getattr(self, "room_previous_bound", False)
        if stage != "contents" and self.room_raw:            # «комната» без «[ Exits: …]» — это не комната, а строки проверки
            raw, self.room_raw = self.room_raw, []
            for txt, rcols, rraw in raw:                     # проверка приходит цветом имени комнаты — до Presence иначе не дойдёт
                self.presence_feed(txt, rcols, rraw)
        if stage == "contents" and self.room:                # без «[ Exits: …]» это не комната (бирюзовая реплика чата и т.п.)
            self.room["desc"] = " ".join(x for x in self.room["desc"] if x)
            self.room_seq = getattr(self, "room_seq", 0) + 1
            self.room_t = time.time()
            self.room["seq"] = self.room_seq
            bound = bool(self.cur) and self.room_matches_cur(self.room, self.cur)
            self.room_bound = bound
            self.room["vnum"] = (self.cur or {}).get("vnum") if bound else None
            self.publish_room()
            if (self.cur or {}).get("vnum") == "503015" and not getattr(self, "spirit_q", False):
                self.spirit_q = True                     # квест у духа: только когда реально зашли в его клетку
                self.emit("sys", "беру квест у духа святыни")
                threading.Timer(0.8, self.spirit_ask).start()
            if self.autolook:
                self.queue_unknown(self.room["mobs"])
            self.auto_fight(self.room["mobs"])
            self.auto_quake(self.room["mobs"])               # автокаст: мобов в клетке агрим сразу, не ждём раунда/боя
        self.room_raw = []                                  # к следующей комнате — с чистого листа
        self.room_stage = None

    def presence_feed(self, clean, cols, raw):
        """Строка игры -> детектор проверки присутствия; при тревоге открываем окно «мол тут» (автопроверка)."""
        chk = self.presence.line(clean, cols, raw=raw)
        if not chk:
            return
        self.emit("check", chk[-6:])
        if not (self.popup_p and self.popup_p.poll() is None):       # окно поверх всех: «мол тут» / «ок»
            auto = "1" if getattr(self.presence, "last_auto", False) else "0"
            kwargs = _hidden_popen_kwargs()
            self.popup_p = subprocess.Popen([sys.executable, "-X", "utf8", os.path.abspath(__file__), "--popup", NAME,
                                             str(WEB_PORT), " | ".join(chk[-6:]), auto], **kwargs)

    def peaceful(self, line):
        """Мирный моб (в карточке «Особенности: [Мирный]») — не враг: не бить и не кастовать по нему."""
        key = norm_line(line)
        try:
            c = db()
            rows = c.execute("select name,room from mob_cards where kind='мирный'").fetchall()
            c.close()
            for r in rows:
                nm, rm = norm_line(r["name"] or ""), norm_line(r["room"] or "")
                if (rm and rm == key) or (nm and nm in key):
                    return True
        except Exception:
            pass
        return False

    def auto_fight(self, mobs):
        """Тадия «пнуть» не умеет — бой ведут землетрясение (auto_quake) и Зорон; здесь ничего не шлём."""
        return

    def group_member(self, name):
        """Имя участника группы по строке из игры (номер в таблице и «*» ЛД не в счёт), иначе None."""
        key = norm_line(name)
        for m in (self.group or {}).get("members", []) or []:
            nm = re.sub(r"^\d+\s+", "", m["name"]).replace("*", "").strip()
            if nm and norm_line(nm) == key:
                return nm
        return None

    def member_by_form(self, word):
        """Имя персонажа из строки в любом падеже: «Тэйросу», «Мряку», «вас» -> имя из таблицы группы."""
        w = norm_line(word)
        if w in ("вы", "вас", "вам", "вами"):
            return NAME or ""
        cands = [NAME or ""] + [re.sub(r"^\d+\s+", "", m["name"]).replace("*", "").strip()
                                for m in (self.group or {}).get("members", []) or []]
        for c in cands:
            k = norm_line(c)
            if not k:
                continue
            if w == k or w.rstrip("аяуюеёиыо") == k.rstrip("аяуюеёиыо"):
                return c
        return None

    def aff_clear(self, name, kind):
        """Подтверждение снятия: отодвигаем следующий каст этого аффекта (не жжём фляги и свитки)."""
        now = time.time()
        if not hasattr(self, "aff_t"):
            self.aff_t = {}
        if name is None:                                  # «Болезнь отступила…» — не назван, чистим все
            for k in list(self.aff_t):
                if k[1] == kind:
                    self.aff_t[k] = now
            return
        nm = self.member_by_form(name)
        if nm:
            self.aff_t[(nm.lower(), kind)] = now
            if kind == "камен":
                getattr(self, "petrifying", {}).pop(nm.lower(), None)

    def group_poll(self):
        """Тадия/Зорон: «гр» каждые ROUND/2 (1.25 с), пока мы в группе (таблица приходила за последние 60 с).
        Команда «группа» в режиме «форс» идёт без очереди и задержки (справка РЕЖИМ). Таймер окна браузера (галочка
        «обновлять каждый раунд») остаётся, но на нём держаться нельзя: свёрнутое окно Chrome замедляет."""
        if self.state != "game" or ((NAME or "").lower() not in ("тадия", "зорон") and not self.paladin_name()):
            return
        now = time.time()
        if now < getattr(self, "gp_t", 0) or now - getattr(self, "grp_tbl_t", 0) > 60 \
                or len((self.group or {}).get("members") or []) < 2:
            return                                        # не в группе: «Вы не в группе» не спамим
        self.gp_t = now + ROUND / 2
        self.send_raw("гр")

    def paladin_name(self):
        return getattr(self.profile, "vars", {}).get("ПаладинИмя", "").strip()

    def paladin_shelter_line(self, raw_line, prompt):
        line = raw_line.strip()
        if line == "Убежище, окружавшее вас, сверкнуло последний раз и исчезло.":
            self.paladin_shelter_cooldown = time.monotonic() + 5
            self.paladin_shelter_checked = False
            self.paladin_shelter_pending = None
            self.paladin_shelter_result = None
            return

        pending = getattr(self, "paladin_shelter_pending", None)
        if pending is None:
            return
        if line == "Аффекты:" and not self.card_lines:
            pending["reading"] = True
            return
        if not pending["reading"]:
            return
        if prompt:
            self.paladin_shelter_result = pending["active"]
            self.paladin_shelter_pending = None
        elif raw_line.startswith("   ") and line:
            if re.search(r"(?<![а-яё])убежище тела(?![а-яё])", line, re.I):
                pending["active"] = True
        elif line:
            self.paladin_shelter_pending = None         # прерванный список не подтверждает отсутствие бафа

    def paladin_shelter_keep(self):
        now = time.monotonic()
        wall_time = time.time()
        members = (self.group or {}).get("members", [])
        nearby = [m for m in members if not m.get("ld") and m["cols"].get("Рядом") == "Д"]
        group_fighting = wall_time - getattr(self, "grp_tbl_t", 0) < 2 * ROUND and any(
            m["cols"].get("Позиция", "").startswith("Сраж") for m in nearby
        )
        if self.st.get("fight") or group_fighting:
            self.paladin_shelter_quiet = None
            self.paladin_shelter_checked = False
            self.paladin_shelter_pending = None
            self.paladin_shelter_result = None
            return
        quiet = getattr(self, "paladin_shelter_quiet", None)
        if quiet is None:
            self.paladin_shelter_quiet = now
            return
        if (now - quiet < 2 * ROUND or now < getattr(self, "paladin_shelter_cooldown", 0)
                or getattr(self, "paladin_shelter_checked", False)):
            return

        result = getattr(self, "paladin_shelter_result", None)
        if result is True:
            self.paladin_shelter_checked = True
            self.paladin_shelter_result = None
            return
        me = next((m for m in members if norm_line(m.get("real", "")) == norm_line(self.paladin_name())), None)
        if (me and any(self.aff_on(me["cols"].get(col)) for col in ("Холд", "Молч", "Пол", "Укр"))
                or wall_time < getattr(self, "paladin_blocked_until", 0)
                or wall_time < getattr(self, "paladin_cast", (None, 0))[1]
                or any(self.aff_on(m["cols"].get(col)) for m in nearby for col in ("Холд", "Молч"))):
            # После срочных действий спрашиваем состояние заново.
            self.paladin_shelter_result = None
            self.paladin_shelter_pending = None
            return
        if result is False:
            self.paladin_shelter_checked = True
            self.paladin_shelter_result = None
            self.send_raw("убежище тела")
            self.emit("sys", "Паладин: после боя включаю убежище тела.")
        elif now >= getattr(self, "paladin_shelter_next_check", 0):
            self.paladin_shelter_next_check = now + 2 * ROUND
            self.paladin_shelter_pending = {"reading": False, "active": False}
            self.send_raw("аффекты")

    def paladin_urgent_line(self, line):
        hit = re.match(r"^(.+?) (?:замер[а-я]* на месте, не в силах шевельнуться|потерял[аио]? способность разговаривать)[.!]?$", line)
        if not hit:
            return
        kind = "Холд" if "шевельнуться" in line else "Молч"
        target = self.member_by_form(hit[1])
        if norm_line(hit[1]) in ("вы", "вас", "вам") or (target and norm_line(target) == norm_line(self.paladin_name())):
            self.paladin_blocked_until = time.time() + ROUND
            return
        if not target:
            return
        members = (self.group or {}).get("members", [])
        row = next((m for m in members if norm_line(m.get("real", "")) == norm_line(target)), None)
        if kind == "Холд" and row and not row.get("ld") and row["cols"].get("Рядом") == "Д":
            self.paladin_dispel(members, urgent=True)

    def paladin_dispel(self, members, urgent=False):
        now = time.time()
        key = norm_line(self.paladin_name())
        me = next((m for m in members if key and norm_line(m.get("real", "")) == key), None)
        if not me or me.get("ld") or now < getattr(self, "paladin_blocked_until", 0):
            return
        if any(self.aff_on(me["cols"].get(col)) for col in ("Молч", "Холд", "Забв", "Пол", "Укр")):
            return
        nearby = [m for m in members if not m.get("ld") and (m is me or m["cols"].get("Рядом") == "Д")]
        active = lambda *cols: any(self.aff_on(m["cols"].get(c)) for m in nearby for c in cols)
        previous = getattr(self, "paladin_mute_since", {})
        self.paladin_mute_since = {m["name"]: previous.get(m["name"], now) for m in nearby
                                   if self.aff_on(m["cols"].get("Молч"))}
        priority = urgent or active("Холд") or any(now - t >= ROUND for t in self.paladin_mute_since.values())
        last_kind, ready = getattr(self, "paladin_cast", (None, 0))
        if now < ready and (not priority or last_kind == "Свободная воля"):
            return
        if priority:
            name, command = "Свободная воля", "к своб.вол"
            self.send_raw("очистить")
            self.send_raw("вст")
        else:
            if me["cols"].get("Позиция") in ("Сидит", "Лежит", "Спит", "Отдыхает"):
                return
            if active("Прокл"):
                name, command = "Обряд очищения", "к обр.очищ"
            elif active("Яд", "Болезнь"):
                name, command = "Слово жизни", "к слов.жи"
            elif active("Слеп"):
                name, command = "Слово света", "к слов.свет"
            else:
                return
        self.paladin_cast = (name, now + ROUND)
        self.send_raw(command)
        self.emit("sys", f"Паладин: {name}")

    @staticmethod
    def tnum(m, nm):
        """Цель каста: имя; номер из таблицы группы — только у морфа (в таблице имя зверя, а номер тот же;
        справка ГРУППА: номер годится вместо имени в любой команде)."""
        shown = re.sub(r"^\d+\s+", "", m["name"]).strip()
        mm = re.match(r"^(\d+)", m["name"])
        return mm.group(1) if mm and nm and nm.lower() not in shown.lower() else nm

    def morph_try(self, m, nm):
        """Морф <= 20 с (градация <= 6): «рм» по номеру в группе. Морф дольше 20 с не трогаем (finish_group вызывает
        только короткие). Себе не кидаем — на себе фляга."""
        me = (NAME or "").lower()
        if me not in ("тадия", "зорон"):
            return
        pt = getattr(self, "poly_try", None)
        if pt is None:
            pt = self.poly_try = {}
        key = nm.lower()
        now = time.time()
        st = pt.get(key)
        if not st or now - st["t0"] > 60:                   # прошлый морф с таким именем давно кончился
            st = pt[key] = {"t0": now, "n": 0, "last": 0}
        # nm — настоящее имя (морф опознаётся по таблице: track_polymorph). Напарник в морфе — кидаю я, два раза;
        # третий — Тадия сразу, Зорон через раунд, по разу (вместе — «пару раз»)
        partner = ("зорон" if me == "тадия" else "тадия") in key
        lead = re.match(r"^1\s", m["name"]) is not None   # морф на лидере — его «!команды» никто не исполнит
        limit, wait = (2, 0) if partner else (2 if lead else 1, 0 if me == "тадия" else ROUND)
        if st["n"] >= limit or now - st["t0"] < wait or now - st["last"] < ROUND:
            return
        st["n"] += 1
        st["last"] = now
        self.emit("sys", "морф у %s — рм (%d)" % (nm, st["n"]))
        self.send_raw("очистить")
        self.send_raw("к раз.маг " + self.tnum(m, nm))

    @staticmethod
    def pol_secs(m):
        """Длительность морфа из столбца «Пол» («0:18» / «18»), иначе None."""
        pol = (m["cols"].get("Пол") or m["cols"].get("Полиморф") or "").strip()
        mm = re.match(r"^(\d{1,3}):(\d{2})$", pol)
        return int(mm.group(1)) * 60 + int(mm.group(2)) if mm else (int(pol) if pol.isdigit() else None)

    def oliron_ok(self, members):
        """Олирон в группе и может снимать: не ЛД, не в холде/молчании/забвении/УД, не в морфе."""
        o = next((x for x in members if PALADIN in x.get("real", x["name"]).lower()), None)
        if not o or o.get("ld"):
            return False
        return not any(self.aff_on(o["cols"].get(c)) for c in ("Холд", "Молч", "Забв", "Укр", "Пол"))

    SELF_DEBUFFS = {
        "Укр": ("осуш осв", 1),
        "Забв": ("осуш фляг.раз", ROUND),
        "Молч": ("осуш фляг.раз", ROUND),
        "Пол": ("осуш фляг.раз", None),
    }

    def self_debuff_line(self, line):
        text = norm_line(line)
        for pattern, effect in (
            (r"^вы потеряли часть своей жизнен.*сил", "Укр"),
            (r"^вы потеряли часть своего мастерства", "Забв"),
            (r"^вы потеряли способность разговаривать|^черное безмолвие нависло над вами", "Молч"),
        ):
            if re.search(pattern, text):
                self.start_self_debuff(effect)
                return
        for pattern, effect in (
            (r"^жизненная сила вернулась к вам$", "Укр"),
            (r"^утраченное мастерство вернулось(?: к вам)?$", "Забв"),
            (r"^черное безмолвие отступило от вас$|^вы вновь можете разговаривать", "Молч"),
            (r"^вы перестали быть .+ и вернулись в свой настоящий облик", "Пол"),
        ):
            if re.search(pattern, text):
                self.stop_self_debuff(effect)
                return

    def sync_self_debuffs(self, cols):
        with self.debuff_lock:
            for effect in self.SELF_DEBUFFS:
                col = "Полиморф" if effect == "Пол" and "Пол" not in cols else effect
                if col not in cols:
                    continue
                now = time.monotonic()
                if self.aff_on(cols[col]) and cols[col] != "0":
                    if now - self.debuff_cleared.get(effect, float("-inf")) < ROUND:
                        continue
                    if effect == "Пол":
                        duration = self.pol_secs({"cols": cols})
                        if duration is None:
                            continue
                        if self.self_morph_duration is None:
                            self.self_morph_duration = duration
                        if not 0 < self.self_morph_duration <= 20:
                            continue
                    self.start_self_debuff(effect)
                    self.debuff_confirmed.add(effect)
                else:
                    active = self.debuff_active.get(effect)
                    if active is None and effect == "Пол":
                        self.self_morph_duration = None
                    if active is not None and (effect in self.debuff_confirmed or now - active[0] >= ROUND):
                        self.stop_self_debuff(effect)
            self.self_aff.update(dict.fromkeys(self.debuff_active, True))

    def start_self_debuff(self, effect):
        with self.debuff_lock:
            if effect in self.debuff_active or not self.connected or self.state != "game":
                return
            active = (time.monotonic(), self.sock)
            self.debuff_active[effect] = active
            self.self_aff = getattr(self, "self_aff", {})
            self.self_aff[effect] = True
            self.try_self_debuff(effect, active)

    def stop_self_debuff(self, effect):
        with self.debuff_lock:
            self.debuff_active.pop(effect, None)
            self.debuff_confirmed.discard(effect)
            if effect == "Пол":
                self.self_morph_duration = None
            self.debuff_cleared[effect] = time.monotonic()
            getattr(self, "self_aff", {})[effect] = False

    def try_self_debuff(self, effect, active):
        with self.debuff_lock:
            if self.debuff_active.get(effect) is not active:
                return
            if not self.connected or self.state != "game" or self.sock is not active[1]:
                self.stop_self_debuff(effect)
                return
            command, interval = self.SELF_DEBUFFS[effect]
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw(command)
            if interval is not None:
                if effect == "Молч" and time.monotonic() - active[0] >= 2 * ROUND:
                    if not self.oliron_ok((self.group or {}).get("members", [])) and time.time() >= getattr(self, "bandage_t", 0):
                        self.bandage_t = time.time() + 30
                        self.send_raw("перевязка")
                timer = threading.Timer(interval, self.try_self_debuff, args=(effect, active))
                timer.daemon = True
                timer.start()

    def partner_free(self, nm, m):
        """Напарник в холде: «ор». Если молчание пережило раунд, пробуем «рм».
        Олирон в строю — мы на подсосе: даём ему раунд на «свободную волю», кастуем только если столбец не очистился.
        Перевязка (кд 30 с — потом полминуты без подстраховки) — только если сам кастовать не могу (молчу/забвение)."""
        me = (NAME or "").lower()
        if me not in ("тадия", "зорон") or ("зорон" if me == "тадия" else "тадия") not in nm.lower() \
                or re.match(r"^1\s", m["name"]) or m.get("ld"):
            return
        if not (self.aff_on(m["cols"].get("Холд")) or self.aff_on(m["cols"].get("Молч"))):
            self.partner_bad = None
            return
        sa = getattr(self, "self_aff", None) or {}
        now = time.time()
        hold = self.aff_on(m["cols"].get("Холд"))
        if not hold or self.oliron_ok((self.group or {}).get("members") or []):
            pb = getattr(self, "partner_bad", None)
            if not pb or pb[0] != nm:
                self.partner_bad = (nm, now)
                return
            if now - pb[1] < ROUND:
                return
        else:
            self.partner_bad = None
        if sa.get("Холд") or now < getattr(self, "partner_t", 0):
            return
        self.partner_t = now + ROUND
        if not (sa.get("Молч") or sa.get("Забв")):
            self.emit("sys", f"{nm}: " + ("холд — ор" if hold else "молчание осталось — рм"))
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw(("к осв.разу " if hold else "к раз.маг ") + self.tnum(m, nm))
        elif now >= getattr(self, "bandage_t", 0):
            self.bandage_t = now + 30
            self.emit("sys", "%s в холде/молчании, я кастовать не могу — перевязка" % nm)
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw("перевязка " + self.tnum(m, nm))

    def debuff_mass(self, members, me_row):
        """Слепота, проклятие, болезнь/яд на группе: массовое снятие по столбцам. Олирона нет или он выбит — сразу;
        Олирон в строю — только то, что он не снял за 2 раунда (подстраховка).
        Каст к персонажу не привязан: активные дебаффы по приоритету, Тадия берёт первый, Зорон — второй (каждый свой,
        не оба одно). Дебафф один — Тадия, Зорон резервом через раунд. Напарник молчит/в холде/нет его — беру по очереди сам.
        Не чаще раза в раунд, «очистить; вст» перед кастом."""
        me = (NAME or "").lower()
        if me not in ("тадия", "зорон"):
            return
        able = [n for n in ("тадия", "зорон")
                if any(n in x.get("real", "").lower() and not x.get("ld")
                       and not self.aff_on(x["cols"].get("Молч")) and not self.aff_on(x["cols"].get("Холд")) for x in members)]
        if me not in able:
            return                                        # молчим/в холде — не скастуем
        now = time.time()
        seen = getattr(self, "dm_seen", None)
        if seen is None:
            seen = self.dm_seen = {}
        olo = self.oliron_ok(members)                     # Олирон в строю — снимает он, мы подстраховываем
        act = []
        mp = getattr(self, "mass_pend", None)
        for cols_, kind, cmd in ((("Прокл",), "прокл", "к обр.очищ"),
                                 (("Болезнь", "Яд"), "жизнь", "к слов.жи"),
                                 (("Слеп",), "слеп", "к слов.свет")):
            if any(self.aff_on(x["cols"].get(c)) for x in members for c in cols_):
                seen.setdefault(kind, now)
                act.append((kind, cmd))
            else:
                seen.pop(kind, None)
                if mp and mp[0] == kind and now - mp[1] < 8:   # столбец чист, а наш каст ещё не произнесён — снял кто-то другой
                    self.mass_pend = mp = None
                    self.send_raw("очистить")
                    self.emit("sys", "%s сняли раньше нас — %s отменил (очистить)" % (kind, cmd))
        base = 2 * ROUND if olo else 0    # у Олирона кривая очередь (24.11: болезнь висела ~20 с и спала сама) — подстраховка
        act = [a for a in act if now - seen[a[0]] >= base]
        if not act or now < getattr(self, "dm_t", 0):
            return
        if len(able) == 1:
            pick, wait = act[0], base                     # я один — по приоритету
        elif me == "тадия":
            pick, wait = act[0], base
        else:                                             # Зорон: второй дебафф или резерв первого (на раунд позже Тадии)
            pick, wait = (act[1], base) if len(act) > 1 else (act[0], base + ROUND)
        if now - seen[pick[0]] < wait:
            return
        self.dm_t = now + ROUND
        self.emit("sys", "дебафф %s у группы — %s" % pick)
        self.send_raw("очистить")
        self.send_raw("вст")
        self.send_raw(pick[1])
        self.mass_pend = (pick[0], now)

    def leader_free(self, nm, m):
        """Лидер (№1 в группе): «ор» от холда, «рм» от молчания, если оно осталось.
        Тадия первая, Зорон — резерв на раунд позже (окна не связаны: второй просто видит чистый столбец и молчит)."""
        me = (NAME or "").lower()
        if me not in ("тадия", "зорон") or m.get("ld"):
            return
        now = time.time()
        if not (self.aff_on(m["cols"].get("Холд")) or self.aff_on(m["cols"].get("Молч"))):
            self.lead_bad = None
            return
        lb = getattr(self, "lead_bad", None)
        if not lb or lb[0] != nm:
            self.lead_bad = (nm, now)                     # впервые увидели у этого лидера
            return
        wait = ROUND * (2 if (me == "зорон" and "тади" not in nm.lower()) else 1)   # резерв — на раунд позже Тадии
        if self.oliron_ok((self.group or {}).get("members") or []):
            wait += ROUND                                 # паладин в группе — даём ему раунд на «свободную волю»
        if now - lb[1] < wait or now < getattr(self, "lead_or_t", 0):
            return
        sa = getattr(self, "self_aff", None) or {}
        if sa.get("Холд"):
            return                                        # сами в холде — ничего не можем, снимет напарник
        self.lead_or_t = now + ROUND                      # раз в раунд, пока в таблице холд/молчание не ушли
        if sa.get("Молч") or sa.get("Забв"):              # молчим / касты забыты — умение перевязка (кд 30 с – 3 мин)
            if now < getattr(self, "bandage_t", 0):
                return
            self.bandage_t = now + 30
            self.emit("sys", "лидер %s в холде/молчании, я не могу кастовать — перевязка ему" % nm)
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw("перевязка " + self.tnum(m, nm))
            return
        hold = self.aff_on(m["cols"].get("Холд"))
        self.emit("sys", f"лидер {nm}: " + ("холд — ор" if hold else "молчание осталось — рм"))
        self.send_raw("очистить")
        self.send_raw("вст")
        self.send_raw(("к осв.разу " if hold else "к раз.маг ") + self.tnum(m, nm))

    def flask_target(self, name, row=None):
        partner = {"тадия": "зорон", "зорон": "тадия"}.get((NAME or "").lower())
        if not partner or name.lower() != partner:
            return False
        if row is None:
            row = next((m for m in (self.group or {}).get("members", [])
                        if m.get("real", "").lower() == partner), None)
        return bool(row and not row.get("ld") and not self.aff_on(row["cols"].get("Холд")))

    def afflict(self, name, kind, late=False):
        """КП и забвение на согрупнике."""
        if norm_line(name) == norm_line(NAME):
            return
        key = (name.lower(), kind)
        now = time.time()
        # Забвение на третьем: Тадия сразу, Зорон резервом через раунд.
        if kind == "забв" and not late and (NAME or "").lower() == "зорон" and "тади" not in name.lower():
            pend = getattr(self, "stag_pend", None)
            if pend is None:
                pend = self.stag_pend = set()
            if key not in pend and now - getattr(self, "aff_t", {}).get(key, 0) >= 8:
                pend.add(key)
                def _late(k=key, t0=now, nm=name, kd=kind):
                    time.sleep(ROUND)
                    self.stag_pend.discard(k)
                    if getattr(self, "aff_t", {}).get(k, 0) <= t0:      # не подтверждено — снимаем сами
                        self.afflict(nm, kd, late=True)
                threading.Thread(target=_late, daemon=True).start()
            return
        window = {"забв": 8, "камен": 6}.get(kind, 15)    # повтор, если подтверждения снятия так и не пришло
        if now - getattr(self, "aff_t", {}).get(key, 0) < window:
            return
        if not hasattr(self, "aff_t"):
            self.aff_t = {}
        self.aff_t[key] = now
        self.emit("sys", f"аффект: {kind} у {name} — снимаю")
        if kind == "камен":
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw("зач камней " + name)          # свиток заклинателя камней — на согрупника
        elif kind == "забв":
            if self.flask_target(name) and (self.st.get("fight") or getattr(self, "self_aff", {}).get("Забв") or getattr(self, "self_aff", {}).get("Укр")):
                self.send_raw("ск " + name.lower() + " !осуш фляг.раз")
                return
            self.send_raw("очистить")
            self.send_raw("вст")
            self.send_raw("к раз.маг " + name)

    def partner_in_group(self):
        partner = "зорон" if NAME.lower() == "тадия" else "тадия"
        return any(partner in re.sub(r"^\d+\s+", "", m["name"]).strip().lower()
                   for m in (self.group or {}).get("members", []))

    def summon_check(self, members):
        """Напарник «Рядом: Н» и область создавали мы в группе — призываем его к себе."""
        if NAME.lower() not in ("тадия", "зорон") or not (getattr(self, "created_area", False) or self.partner_in_group()):
            return
        if (self.cur or {}).get("area", "") not in ZONE_AREAS:
            self.notnear_since = 0
            return
        partner = "зорон" if NAME.lower() == "тадия" else "тадия"
        near = None
        for m in members:
            nm = re.sub(r"^\d+\s+", "", m["name"]).strip().lower()
            if nm == partner:
                near = m["cols"].get("Рядом")
                break
        if near is None:
            near = "Н"                                   # напарника нет в таблице (другая зона) — считаем, что не рядом
        now = time.time()
        if near == "Н":
            if not getattr(self, "notnear_since", 0):
                self.notnear_since = now
            elif now - self.notnear_since > 5:
                self.summon_once(partner)
        else:
            self.notnear_since = 0

    def group_names(self):
        """Имена из последней таблицы группы: без номера, «*» ЛД и без питомцев (они со строчной)."""
        out = []
        for m in (self.group or {}).get("members") or []:
            nm = re.sub(r"^\d+\*?\s*", "", m["name"]).replace("*", "").strip()
            if nm and nm[:1].isupper() and nm.lower() != (NAME or "").lower():
                out.append(nm)
        return out

    @staticmethod
    def summon_member_name(member):
        return re.sub(r"^\s*\d+\*?\s*", "", member.get("real") or member["name"]).replace("*", "").strip()

    def karis_in_group(self):
        return any(norm_line(self.summon_member_name(m)) == "карис"
                   for m in (self.group or {}).get("members", []))

    def refresh_summon_eligibility(self, members):
        called = getattr(self, "summoned_far", None)
        if called:
            called.difference_update(norm_line(self.summon_member_name(m)) for m in members
                                     if m["cols"].get("Рядом", "").strip().upper() == "Д")

    def summon_targets(self, members):
        """Делим полный состав: изменение «Рядом» не меняет владельца цели."""
        roster = {}
        for member in members:
            name = self.summon_member_name(member)
            if name and name[0].isupper() and not member.get("ld"):
                roster.setdefault(norm_line(name), (name, member))
        numbered = [(re.match(r"^\s*(\d+)", member["name"]), key) for key, (_, member) in roster.items()]
        if all(match for match, _ in numbered):
            order = [key for _, key in sorted((int(match[1]), key) for match, key in numbered)]
        else:
            order = sorted(roster)  # одинаковый порядок в двух окнах, даже если «гр» пришла без номеров
        me = norm_line(NAME or "")
        mains = {"тадия", "зорон"}
        if me in mains and mains <= roster.keys():
            ordinary = [key for key in order if key not in mains]
            half = (len(ordinary) + 1) // 2
            owned = set(ordinary[:half] if me == "зорон" else ordinary[half:])
            owned.update(mains - {me})  # одного из мейнов может призвать только другой
            order = [key for key in order if key in owned]
        if me == "тадия":
            order.reverse()
        called = getattr(self, "summoned_far", set())
        return [roster[key][0] for key in order if key != me and key not in called
                and roster[key][1]["cols"].get("Рядом", "").strip().upper() == "Н"]

    def summon_far(self):
        members = (self.group or {}).get("members") or []
        if not members:
            self.emit("sys", "сумм: таблицы группы нет — сначала «гр»")
            return
        if self.karis_in_group():
            self.emit("sys", "сумм: Карис в группе, призыв за ней")
            return
        if not any("Рядом" in m["cols"] for m in members):
            self.emit("sys", "сумм: в таблице группы нет столбца «Рядом» — сделайте «гр»")
            return
        if getattr(self, "summon_busy", False):
            return
        far = self.summon_targets(members)
        if not far:
            self.emit("sys", "сумм: нет новых целей для призыва")
            return
        self.summon_busy = True
        direction = "снизу" if norm_line(NAME or "") == "тадия" else "сверху"
        self.emit("sys", f"сумм: призываю {direction} — " + ", ".join(far))
        threading.Thread(target=self.summon_loop, args=(far,), daemon=True).start()

    def summon_once(self, name):
        key = norm_line(name)
        if self.state != "game" or self.karis_in_group():
            return
        members = (self.group or {}).get("members", [])
        target = next((m for m in members if norm_line(self.summon_member_name(m)) == key), None)
        if not target or target.get("ld") or target["cols"].get("Рядом", "").strip().upper() != "Н":
            return
        with self.lock:
            if not hasattr(self, "summoned_far"):
                self.summoned_far = set()
            if key in self.summoned_far:
                return
            self.summoned_far.add(key)
        self.send_raw("к призыв " + name)

    def summon_loop(self, names):
        """Перед каждым кастом сверяем текущую группу и призываем только один раз."""
        try:
            for i, name in enumerate(names):
                if i:
                    time.sleep(1.6)
                if self.karis_in_group():
                    return
                self.summon_once(name)
        finally:
            self.summon_busy = False

    def hostile_mobs(self):
        """Враги в комнате: не свои, не мирные, не барьер (он снимается, когда убьют следопыта)."""
        out = []
        for m in (self.room or {}).get("mobs") or []:
            line = m[0]
            if line.lstrip().startswith("[") or "барьер" in line.lower():
                continue
            if line.startswith("Труп") or line.lower().startswith("внутри трупа"):
                continue                                     # трупы — не живые мобы
            if "дух потерянной святыни" in line.lower():      # дух у алтаря — не враг, его не бьём
                continue
            if self.is_ours(line, by_charm_name=False) or self.peaceful(line):
                continue                                     # чармис — по пометке «(очарован)» в строке
            if norm_line(line) in self.not_enemy:
                continue                                     # осмотр дважды не дал карточки — это не моб (кираса, барьер, чармис)
            core = re.sub(r"\s*\(.*?\)|\s*\.\.\..*$", "", line).strip()
            if re.search(r"\s[А-ЯЁ][а-яё]+(,| (стоит|сидит|летает|отдыхает|спит|лежит|сражается)\b)", core) and "здесь" in core:
                continue
            # моб — только строка существа («… стоит/летает … здесь/тут») или строка из карточек; события
            # («Вам лучше встать на ноги!», «Зорон замотал головой…», название клетки) в список попадают, но это не мобы
            if not ((len(m) > 2 and m[2]) or mob_label(line, self.cur_zone()) or MOB_POSE.search(core)):
                continue                                     # моб = есть подпись из карточки или строка существа «… здесь/тут»
            out.append(m)
        return out

    def partner_near(self):
        """«Рядом» напарника из последней таблицы группы: True — рядом, False — нет, None — не знаем."""
        partner = "зорон" if (NAME or "").lower() == "тадия" else "тадия"
        for m in (self.group or {}).get("members", []):
            nm = re.sub(r"^\d+\*?\s*", "", m["name"]).replace("*", "").strip().lower()
            if nm == partner:
                v = (m["cols"].get("Рядом") or "").strip().upper()
                return None if not v else (v != "Н")
        return None

    def keep_group(self, st, limit=30):
        """Напарник не рядом (страх, бегство, обрыв): зовём и ждём, дальше по маршруту не идём."""
        if not st.get("run") or not self.partner_in_group():
            return
        if time.time() - getattr(self, "grp_tbl_t", 0) > 10:     # таблица старая — сначала свежая
            self.grp_tbl_t = time.time()
            self.send_raw("пгр боле здоро ряд пози холд молч слеп яд")
            time.sleep(1.5)
        if self.partner_near() is not False:
            return
        partner = "зорон" if (NAME or "").lower() == "тадия" else "тадия"
        t0 = time.time()
        self.bot_say("напарник не рядом — жду до %d с" % limit)
        while st.get("run") and time.time() - t0 < limit:
            self.summon_once(partner)
            time.sleep(1.0)
            if self.partner_near() is not False:
                self.bot_say("напарник снова рядом")
                return
            if time.time() >= getattr(self, "grp_t", 0):   # таблица могла не обновиться — просим свежую
                self.grp_t = time.time() + 3
                self.send_raw("пгр боле здоро ряд пози холд молч слеп яд")
        self.bot_say("напарник так и не рядом — иду дальше")

    def clear_room(self, st, moved=False):
        """Клетка: землетрясение → смотреть; есть мобы — ещё раз; потом дебаффы/позиция всей группы."""
        if moved:                                        # ждём, пока придёт описание НОВОЙ клетки
            cur_v = (self.cur or {}).get("vnum")
            seq = getattr(self, "room_seq", 0)
            end = time.time() + 0.8
            while time.time() < end and ((self.room or {}).get("vnum") != cur_v
                                         or getattr(self, "room_seq", 0) <= seq):
                time.sleep(0.05)
        in_zone = (self.cur or {}).get("area", "") in ZONE_AREAS
        if in_zone and self.quake_ok() and (self.cur or {}).get("vnum") != "503015":   # у духа святыни не бьём
            for k in range(2):                           # второй раз — только по свежей комнате, иначе бьём впустую
                if not self.hostile_mobs():
                    break
                self.send_raw("к землетряс")
                seq = getattr(self, "room_seq", 0)
                time.sleep(0.2)
                self.send_raw("смотреть")
                end = time.time() + 1.2
                while time.time() < end and getattr(self, "room_seq", 0) <= seq:
                    time.sleep(0.1)
                if getattr(self, "room_seq", 0) <= seq:   # комната не обновилась — второй раз не бьём
                    break
        self.keep_group(st)
        return not self.hostile_mobs()

    def pick_dropped(self):
        """Выронили из рук: поднимать и надевать, пока вещи не вернутся.
        В холде/слепоте «взя все» не пройдёт — повторяем, пока не снимут холд/слепоту и вещи не окажутся в руках."""
        self.drop_pending = True
        if getattr(self, "drop_busy", False):            # повтор той же строки в пачке — не дублируем поток
            return
        self.drop_busy = True
        try:
            want = self.CHEK_EXPECT.get((NAME or "").lower())
            for _ in range(40):                          # ~2 минуты попыток, дальше — предупреждение
                if not getattr(self, "drop_pending", False) or self.state != "game":
                    break
                self.send_raw("взя все")
                time.sleep(0.5)
                self.send_raw("од все")
                time.sleep(1.0)
                if not getattr(self, "chek_q", None):
                    rows = self.chek_read_eq()
                    if not want or (rows and len(rows) >= want):
                        self.drop_pending = False
                        self.emit("sys", "оружие снова в руках")
                        break
                time.sleep(3.0)
            if getattr(self, "drop_pending", False):
                self.emit("sys", "оружие не поднялось — уйдёт на склад через 1–20 минут (проверь там)")
        finally:
            self.drop_busy = False

    def quake_now(self, why=""):
        """Землетрясение по событию (моб вошёл) — не дожидаясь разбора комнаты."""
        if NAME.lower() not in self.DRUID:
            return False
        if not self.quake_ok():                                  # в городе не кастуем, кроме «гг !агри»
            return False
        if time.time() < getattr(self, "quake_guard", 0):
            return False
        self.quake_guard = time.time() + 1.5
        self.send_raw("к землетряс")
        self.emit("sys", "землетрясение: " + (why or "моб в комнате"))
        return True

    def quake_ok(self):
        """Можно ли агрить землетрясением: «гг !агри» — везде, «гг !неагри» — нигде, по умолчанию — в своих зонах."""
        if self.agri is True:
            return True
        if self.agri is False:
            return False
        return (self.cur or {}).get("area", "") in ZONE_AREAS

    def regen_check(self):
        """«Вы вновь можете … регенерация» (кд 6 мин откатился): сразу спрашиваем «пгр реген» (одна цель за каст)."""
        self.regen_t = 0
        self.regen_keep()

    def group_say(self, text):
        """Сказать в группу, только если в таблице группы есть хотя бы один согрупник."""
        members = (self.group or {}).get("members") or []
        if len(members) < 2:
            return False
        self.send_raw("гг " + text)
        return True

    def ability_ready(self, name):
        """Игра сказала «Вы вновь можете использовать … 'имя'»: снять свой кд и оповестить группу."""
        key = (name or "").strip().lower()
        if not key:
            return
        if key not in self.CD_GROUP_SKIP:                 # полиморф уже говорит «морф готов», корни слишком частые
            self.group_say(key + " готово")
        if key == "регенерация":
            self.regen_check()
        elif key == "перевязка":
            self.bandage_t = 0                            # кд перевязки кончилось — можно снова при низком хп

    def regen_pick(self):
        r = getattr(self, "regen", None)
        self.regen = None
        if r is None:
            return
        t, z = r.get("тадия"), r.get("зорон")
        if t is None and z is None:
            self.send_raw("к реген тадия")
            self.send_raw("к реген зорон")
            self.emit("sys", "регенерация: таймеров нет — на обоих")
        elif t is None or (z is not None and t < z):
            self.send_raw("к реген тадия")
            self.emit("sys", "регенерация: на Тадию (%s)" % (t if t is not None else "нет"))
        else:
            self.send_raw("к реген зорон")
            self.emit("sys", "регенерация: на Зорона (%s)" % (z if z is not None else "нет"))

    def send_alias(self, c):
        """Выполнить строку как алиас профиля (заряжай и т.п.), а не как команду игры."""
        try:
            if self.profile:
                for x in self.profile.expand(c, notes=[]):
                    self.send_cmd(x)
                return
        except Exception:
            pass
        self.send_raw(c)

    def spirit_ask(self):
        """Дух святыни: зашли в клетку — «г помогу», затем «г да»."""
        self.send_raw("г помогу")
        time.sleep(1.0)
        self.send_raw("г да")

    def staff_charge(self, why=""):
        """Заряжаем магический посох: снять 18-ю вещь, надеть розу, «посох», одеть обратно (как алиас «заряжай»)."""
        self.staff_cast_t = time.time()
        for c in ("сня 18.", "од роза", "посох", "од все"):
            self.send_raw(c)
            time.sleep(0.4)
        self.staff_until = 0                          # точный остаток придёт строкой «магический посох: земля M:SS»
        self.emit("sys", "магический посох: заряжаю" + (" — " + why if why else ""))

    def healers(self):
        """Имена мобов-хилеров из базы (в карточке есть «исцеление»)."""
        if getattr(self, "_healers", None) is None:
            s = set()
            try:
                c = db()
                for n, sk in c.execute("select name, skills from mob_cards"):
                    if n and sk and "исцел" in sk.lower():
                        s.add(norm_line(n))
                c.close()
            except Exception:
                pass
            self._healers = s
        return self._healers

    def healer_in_room(self):
        """Хилер в клетке: его бьём/переключаемся первым (иначе он отлечивает цель)."""
        hs = self.healers()
        for m in (self.room or {}).get("mobs") or []:
            line = m[0] or ""
            if line.startswith("Труп") or self.is_ours(line, by_charm_name=False) or self.peaceful(line):
                continue
            core = re.sub(r"\s*\(.*?\)|\s*\.\.\..*$", "", line).strip()
            nm = re.sub(r"^(?:[А-ЯЁ][а-яё]+ )?(?:[А-ЯЁ][а-яё]+ )", "", core)   # грубо: без прилагательных
            for cand in (norm_line(core), norm_line(nm)):
                if cand in hs:
                    return core.lower()
        return ""

    def fight_act(self):
        """Бой: Тадия бьёт землетрясением, Зорон — пнуть по цели, хилеров переключаем первыми."""
        st = self.st or {}
        f = st.get("fight")
        tgt = (f[0] if isinstance(f, list) else str(f or "")).strip()
        me_fight = tgt
        if not me_fight:                                  # «fight» в MSDP бывает пустым — смотрим комнату и столбец
            mobs = self.hostile_mobs()
            if mobs:
                line = mobs[0][0]
                me_fight = re.sub(r"\s*\(.*?\)|\s*\.\.\..*$", "", line).strip().lower()
        if not me_fight:
            for m in (self.group or {}).get("members", []):
                nm = re.sub(r"^\d+\s+", "", m["name"]).strip().lower()
                if nm == (NAME or "").lower() and (m["cols"].get("Позиция") or "").startswith("Сражается"):
                    me_fight = "цель"
                    break
        if not me_fight:
            return
        now = time.time()
        if (NAME or "").lower() in self.DRUID:
            if (self.cur or {}).get("area", "") not in ZONE_AREAS:
                return                                   # в городе землетрясением не бьём (мирных жителей положили)
            if not self.hostile_mobs():
                return                                   # в клетке нет агро-моба — кастовать не по кому
            if not tgt and time.time() - getattr(self, "room_t", 0) > 3:
                return                                   # список мобов устарел и боя нет — ждём свежий «смотреть», в пустоту не кастуем
            self.send_raw("к землетряс")                  # в бою кастуем каждый раунд, свой кд игра сама держит
            self.emit("sys", "землетрясение (бой): цель «%s», в комнате: %s" % (me_fight[:30], "; ".join(m[0][:30] for m in self.hostile_mobs()[:3])))
            return
        # «пнуть» по сражающейся цели не проходит — не спамим; хилер: сражается с нами/Зороном -> переключ
        if self.healer_in_room() and now - getattr(self, "sw_t", 0) > 15:
            self.sw_t = now
            self.send_raw("переключ " + self.healer_in_room())
            self.emit("sys", "бой: переключаюсь на хилера — " + self.healer_in_room())

    def hunger_fix(self, name=None):
        """Голод/жажда: игра пишет «Вы хотите есть/пить» или в таблице столбец «Голод» = Д — кастуем насыщение."""
        now = time.time()
        if now < getattr(self, "hunger_t", 0):
            return
        self.hunger_t = now + 60
        if name and name.lower() != (NAME or "").lower():
            self.send_raw("к насыщение " + name)
            self.emit("sys", "насыщение: на " + name)
        else:
            self.send_raw("к насыщение")
            self.emit("sys", "насыщение: на себя")

    def regen_keep(self):
        """Регенерация — заклинание друида (Тадия), кд 6 мин, одна цель за каст. Раз в 6 мин (и сразу по сообщению
        об откате, см. regen_check) спрашиваем «пгр реген»; кому кидать — решает regen_pick_table по ответу."""
        if (NAME or "").lower() != "тадия":
            return                                        # у Зорона (варвар) регенерации нет
        now = time.time()
        if now < getattr(self, "regen_t", 0) or now - getattr(self, "grp_tbl_t", 0) > 60:
            return                                        # не в группе — некому решать
        self.regen_t = now + 60                           # ответа не будет — спросим ещё раз через минуту
        self.regen_ask_t = now
        self.send_raw("пгр реген")

    def regen_pick_table(self, head, members):
        """Ответ «пгр реген»: у Тадии просто «Д» (свой родной реген) или «Н» — кидаю на себя; у неё таймер (наш каст висит) —
        на Зорона. У обоих таймеры — тому, у кого меньше. Зорона в группе нет, а у Тадии таймер — не кидаем."""
        col = next((w for w in head if w.lower().startswith("рег")), None)
        if not col:
            self.emit("sys", "регенерация: в «пгр реген» нет столбца — не кидаю")
            return
        def secs(name):
            x = next((m for m in members if name in m.get("real", "").lower()), None)
            v = ((x or {}).get("cols", {}).get(col) or "").strip()
            mm = re.match(r"^(\d+):(\d{2})$", v)
            return (int(mm.group(1)) * 60 + int(mm.group(2))) if mm else None, x is not None
        t, _ = secs("тадия")
        z, z_in = secs("зорон")
        if t is None:
            tgt = "тадия"
        elif not z_in:                                    # Тадия уже под регеном, а другого в группе нет — не кидаем
            self.regen_t = time.time() + 370
            self.emit("sys", "регенерация: у Тадии ещё %d:%02d, Зорона нет — не кидаю" % divmod(t, 60))
            return
        else:
            tgt = "зорон" if z is None or z < t else "тадия"
        self.regen_t = time.time() + 370                  # кд 6 мин + запас: строка отката приходит чуть позже
        self.emit("sys", "регенерация: на %s (Тадия %s, Зорон %s)" % (tgt, t if t is not None else "без таймера",
                                                                     z if z is not None else ("без таймера" if z_in else "нет")))
        self.send_raw("очистить")
        self.send_raw("к реген " + tgt)

    def staff_check(self):
        """Тадия: раз в 10 с «аф» — оттуда яд/болезнь (к сло.жи) и остаток посоха (< 60 с — заряжай)."""
        if NAME.lower() != "тадия":
            return
        now = time.time()
        if (self.cur or {}).get("area", "") not in ZONE_AREAS and not getattr(self, "staff_on", False):
            return
        if now - getattr(self, "aff_q_t", 0) > 10:
            self.aff_q_t = now
            self.aff_open = now
            self.send_raw("аф")
        left = getattr(self, "staff_until", 0) - now
        # автозарядку выключил: «заряжай» тратит розы и снимает вещи, пользователь делает это сам
        if getattr(self, "staff_until", 0) and left < 60 and now - getattr(self, "staff_warn_t", 0) > 60:
            self.staff_warn_t = now
            self.emit("sys", "посох земли: осталось %d с — пора «заряжай»" % max(0, int(left)))

    def affects_line(self, clean):
        """Строки «аф»: «яд: слабое недомогание [2] 4:03», «магический посох: земля 18:19» и т.п."""
        if not getattr(self, "aff_open", 0) or time.time() - self.aff_open > 3:
            return
        if "регенерац" in clean.lower():                 # «регенерация: степень 11 [11] 17:08» / «быстрая регенерация [6]»
            self.regen_seen_t = time.time()
            mr = re.search(r"(\d+):(\d{2})", clean)
            if mr:
                self.regen_until = time.time() + int(mr.group(1)) * 60 + int(mr.group(2))
            elif time.time() > getattr(self, "regen_until", 0):
                self.regen_until = time.time() + 1800    # без таймера в «аф» — считаем, что висит (30+ мин)
        m = re.match(r"^\s*([А-Яа-яЁё][А-Яа-яЁё' ]*?):\s*(.*?)(\d+):(\d{2})\s*$", clean)
        if not m:
            return
        name = m.group(1).strip().lower()
        sec = int(m.group(3)) * 60 + int(m.group(4))
        if ("посох" in name or "посох" in m.group(2).lower()) and "земл" in (name + m.group(2).lower()):
            self.staff_until = time.time() + sec

    def auto_quake(self, mobs):
        """Друид (Тадия): мобы в комнате — землетрясение сразу: в своих зонах всегда, в чужих — по «гг !агри»."""
        if not self.quake_ok():
            return
        real = self.hostile_mobs()
        if real:
            self.quake_now("в комнате мобов %d" % len(real))

    def known_mob_name(self, who):
        """Моб (есть карточка в базе/CSV), а не игрок и не питомец."""
        key = norm_line(who)
        return bool(key) and key in mob_names()

    def mob_arrived(self, line):
        """Моб вошёл: «Артиллерист I группы пришел с запада.» — землетрясение сразу.

        Глагол любой на «при…» (прилетел, приполз, приковылял, припрыгала, прибрел…). В своих зонах бьём по
        любому вошедшему не своему, вне зон — только по известному мобу из карточек, чтобы не задеть игрока.
        """
        m = ARRIVE.match(line.strip())
        if not m:
            return False
        who = m.group(1).strip()
        if not who or who.lower() in ("вы", (NAME or "").lower()):
            return False
        if self.is_ours(who) or self.peaceful(who):
            return False
        if self.quake_ok() or self.known_mob_name(who):
            return self.quake_now("вошёл: " + who[:40])
        return False

    # ---------- автоосмотр незнакомых мобов ----------
    def cur_zone(self):
        """Зона текущей комнаты: из MSDP, а если после переподключения его ещё нет — по vnum из живой карты/базы."""
        cur = self.cur or {}
        if cur.get("area"):
            return cur["area"]
        vn = str(cur.get("vnum") or "")
        if vn:
            live = LIVE.get(vn)
            if live:
                return live[0] or ""
            try:
                c = db()
                r = c.execute("select zone from rooms where vnum=?", (vn,)).fetchone()
                c.close()
                if r and r[0]:
                    return r[0]
            except Exception:
                    pass
        return ""

    @staticmethod
    def room_name_key(name):
        return re.sub(r"\s+", " ", (name or "").strip().lower().replace("ё", "е"))

    @staticmethod
    def room_exit_dirs(exits):
        """Направления выходов из строки комнаты «S W» или словаря MSDP/карты."""
        if isinstance(exits, dict):
            return {str(k).strip().upper()[:1] for k in exits if str(k).strip().upper()[:1] in DIRW}
        return {x for x in re.findall(r"[A-Za-z]+", str(exits or "").upper()) if x in DIRW}

    def cur_room_signature(self, cur):
        """Название и выходы клетки из MSDP; если их нет в cur — из уже известной карты по vnum."""
        cur = cur or {}
        name = cur.get("name") or ""
        exits = cur.get("exits") or {}
        if (not name or not exits) and cur.get("vnum"):
            known = load_world().get(str(cur["vnum"]))
            if known:
                name = name or known[1] or ""
                exits = exits or known[2] or {}
        return name, exits

    def room_matches_cur(self, room, cur=None):
        """Похожа ли разобранная комната на клетку из MSDP: явное расхождение названия/выходов — нет."""
        if not room or not cur:
            return False
        cn, cex = self.cur_room_signature(cur)
        rn = room.get("name") or ""
        if cn and rn and self.room_name_key(cn) != self.room_name_key(rn):
            return False
        cdirs, rdirs = self.room_exit_dirs(cex), self.room_exit_dirs(room.get("exits"))
        if cdirs and rdirs and cdirs != rdirs:
            return False
        return True

    def room_zone(self):
        """Зона для подписи снимка: только если он привязан к текущей клетке, а не к старой/чужой зоне."""
        if not getattr(self, "room_bound", False) or not self.room:
            return ""
        cur = self.cur or {}
        rv, cv = self.room.get("vnum"), cur.get("vnum")
        if rv is not None and cv is not None and str(rv) != str(cv):
            return ""
        return self.cur_zone()

    def room_mob(self, line, color):
        core = norm_line(line)
        if not (color == "b5" or MOB_POSE.search(core)):
            return False
        if len(core) < 6 or line.lstrip().startswith(("[", "-", "Имя")) or "#####" in line or "¦" in line:
            return False
        if re.match(r"^\s*\(очарован", line, re.I):
            return False
        identity = mob_identity(line) or core
        for member in (self.group or {}).get("members", []):
            name = norm_line(re.sub(r"^\d+\s+", "", member["name"]))
            if name and re.search(r"(?<![а-яё])" + re.escape(name) + r"(?![а-яё])", identity):
                return False
        return not re.search(r"\s[А-ЯЁ][а-яё]+(?:,| (?:стоит|сидит|летает|отдыхает|спит|лежит|сражается)\b)", line)

    def publish_room(self, only_changed=False):
        before = None
        if only_changed:
            before = (self.room.get("vnum"), [m[2] for m in self.room["mobs"]],
                      list(self.room.get("mob_positions") or []))
        zone = self.room_zone()
        visible = []
        for mob in self.room["mobs"]:
            line, color, _, pos = mob
            candidate = self.room_mob(line, color)
            mob[2] = mob_label(line, zone) if candidate else None
            if candidate:
                visible.append(pos)
        self.room["mob_positions"] = visible
        after = (self.room.get("vnum"), [m[2] for m in self.room["mobs"]], list(visible))
        changed = before is None or before != after
        if changed:
            self.emit("room", self.room)
        return changed

    def sync_room_with_msdp(self):
        """MSDP пришёл позже описания комнаты: переподписать тот же снимок без finish_room и боевой автоматики.
        Старый снимок при переходе в другую клетку не трогаем — его подпись остаётся от прежней клетки."""
        room = self.room
        if not room or self.room_stage is not None:
            return False
        cur = self.cur or {}
        vn = cur.get("vnum")
        if vn is None or str(vn) == "":
            return False
        vn = str(vn)
        bound_v = room.get("vnum")
        if getattr(self, "room_bound", False) and bound_v is not None and str(bound_v) != vn:
            return False                                  # уже подписан другой vnum — это переход, ждём новое описание
        if not self.room_matches_cur(room, cur):
            return False
        if not getattr(self, "room_bound", False) or bound_v is None or str(bound_v) != vn:
            room["vnum"] = vn
        self.room_bound = True
        return self.publish_room(only_changed=True)

    def queue_unknown(self, mobs, retries=3):
        with self.look_lock:
            room = self.room
            if not self.autolook or not room or room["mobs"] is not mobs or room.get("vnum") != (self.cur or {}).get("vnum"):
                return
            zone = self.cur_zone()
            if not zone:
                if retries:
                    threading.Timer(2.0, self.queue_unknown, args=(mobs, retries - 1)).start()
                return
            if not (self.group or {}).get("members") and time.time() - getattr(self, "t_conn", 0) < 20:
                return
            self.look_queue = []
            for line, color, label, pos in mobs:
                if not self.room_mob(line, color):
                    continue
                nl = norm_line(line)
                if label or mob_label(line, zone):
                    continue                                 # пропуск только при наличии карточки, а не знакомой строки
                if self.looking and norm_line(self.looking[0][0]) == nl:
                    continue
                if nl and nl not in self.not_enemy and time.time() - self.look_skip.get(nl, 0) > (4 if self.nocard.get(nl) == 1 else 300):
                    self.look_queue.append((pos, line))
            if self.look_queue:
                self.emit("sys", "Незнакомых мобов: %d — осматриваю." % len(self.look_queue))
            self.pump_look()

    def look_failed(self, line):
        """Осмотр не дал карточки: со 2-го раза подряд строка перестаёт быть врагом (hostile_mobs). Строки с известной карточкой — никогда."""
        nl = norm_line(line)
        if not nl or mob_label(line, self.cur_zone()):
            return
        self.look_skip[nl] = time.time()
        self.nocard[nl] = self.nocard.get(nl, 0) + 1
        if self.nocard[nl] >= 2 and nl not in self.not_enemy:
            self.not_enemy.add(nl)
            self.emit("sys", f"Не враг (2 осмотра без карточки): {line[:50]}")

    def pump_look(self):
        """По одному «смотреть»: следующий уходит сразу, как пришла карточка (или через 2 с без неё). Пачкой нельзя: стоит
        одной карточке не прийти — все следующие записываются под чужими строками."""
        with self.look_lock:
            if self.looking and time.time() - self.looking[0][1] > 3:        # карточки нет (игрок, моб ушёл)
                line, _, origin, zone, _, _, _ = self.looking.popleft()
                if origin == (self.cur or {}).get("vnum") and zone == self.cur_zone():
                    self.emit("sys", f"Осмотр не дал карточки: {line[:50]}")
                    self.look_failed(line)
            if self.look_req and time.time() - self.look_req[1] >= 3:
                self.look_req = None
            if self.looking or self.look_req or not self.look_queue or not self.autolook:
                return
            vnum = (self.cur or {}).get("vnum")
            room = self.room or {}
            if self.room_stage:
                return
            if room.get("vnum") != vnum:
                self.look_queue.clear()
                return
            zone = self.cur_zone()
            while self.look_queue:
                pos, line = self.look_queue.pop(0)
                key = norm_line(line)
                mob = next((m for m in room.get("mobs", []) if m[3] == pos and norm_line(m[0]) == key), None)
                if not mob or mob[2] or mob_label(line, zone):
                    continue
                cmd = "смотреть %d." % (mob[3] + 2)
                self.looking.append((line, time.time(), vnum, zone, room.get("seq"), pos, self.room_roster_revision))
                self.emit("echo", f"{cmd}   (автоосмотр: {line.split('...')[0][:50]})")
                self.send_raw(cmd)
                threading.Timer(3.1, self.pump_look).start()
                return

    def finish_card(self):
        with self.look_lock:
            if self.card_lines is None:
                return
            ls, self.card_lines = self.card_lines, None
            m = MOBHEAD.match(ls[0])
            if not m:
                return
            card = {"name": m[1], "level": int(m[2]), "cls": m[3], "flags": [], "hp": "", "mana": "", "skills": "",
                    "desc": [], "race": "", "cond": ""}
            for s in ls[1:]:
                t = s.strip()
                if t.startswith("Особенности:"):
                    card["flags"] = re.findall(r"\[([^\]]+)\]", t)
                elif t.startswith("Хиты:"):
                    h = re.search(r"Хиты: (\d+)/(\d+)", t)
                    mm = re.search(r"мана: (\d+)/(\d+)", t)
                    card["hp"] = [int(h[1]), int(h[2])] if h else ""
                    card["mana"] = [int(mm[1]), int(mm[2])] if mm else ""
                elif t.startswith("Навыки:"):
                    card["skills"] = t[7:].strip()
                elif t.startswith("Вы видите перед собой"):
                    card["race"] = t[21:].strip(" .")
                elif "состояни" in t:
                    card["cond"] = t
                elif t:
                    card["desc"].append(t)
            card["desc"] = " ".join(card["desc"])
            vnum = (self.cur or {}).get("vnum")
            self.card, self.card_vnum = card, vnum
            self.emit("card", card)
            zone = self.cur_zone()
            reply_line = card_room_line(ls)
            manual = self.look_req
            manual_line = manual[0] if manual and manual[2:] == (vnum, zone) else None
            line = None
            if self.looking:
                observed, sent, origin, origin_zone, seq, pos, revision = self.looking[0]
                same_cell = (origin, origin_zone) == (vnum, zone)
                room = self.room or {}
                roster = room.get("mobs", [])
                # При неизменном списке существ числовая цель связывает ответ даже с другим именем.
                stable_target = (not manual and not self.room_stage and time.time() - sent < 3
                                 and room.get("seq") == seq and self.room_roster_revision == revision
                                 and any(m[3] == pos and m[0] == observed for m in roster)
                                 and not any(norm_line(m[0]) != norm_line(observed) and card_matches(m[0], card, reply_line)
                                             for m in roster))
                if same_cell and (card_matches(observed, card, reply_line) or stable_target):
                    self.looking.popleft()
                    line = observed
                elif manual_line and card_matches(manual_line, card, reply_line):
                    self.look_req = None
                    line = manual_line
                elif not manual:
                    self.looking.popleft()
                    if (origin, origin_zone) != (vnum, zone):
                        threading.Timer(0.05, self.pump_look).start()
                        return
            elif manual:
                self.look_req = None
                if manual[2:] != (vnum, zone):
                    threading.Timer(0.05, self.pump_look).start()
                    return
                if manual_line and card_matches(manual_line, card, reply_line):
                    line = manual_line
            line = line or reply_line
            if not zone or not line:
                self.emit("sys", f"Карточка {card['name']}: не удалось подтвердить зону или строку моба.")
            else:
                aliases = [line]
                if reply_line and reply_line != line:
                    aliases.append(reply_line)
                try:
                    save_card(card, aliases, zone, vnum)
                except sqlite3.Error as e:
                    self.emit("sys", f"Карточку {card['name']} не удалось записать в базу: {e}")
                except OSError as e:
                    self.emit("sys", f"Карточка {card['name']} записана в базу, ошибка записи CSV: {e}")
                    self.card_saved(aliases, zone)
                else:
                    self.emit("sys", f"Карточка записана: {card['name']} (ур. {card['level']}, {card['cls']}).")
                    self.card_saved(aliases, zone)
            threading.Timer(0.05, self.pump_look).start()

    def card_saved(self, aliases, zone):
        for line in aliases:
            key = norm_line(line)
            self.nocard.pop(key, None)
            self.not_enemy.discard(key)
        if self.room and not self.room_stage and self.room.get("vnum") == (self.cur or {}).get("vnum"):
            self.publish_room()
        self.emit("mob_card_saved", zone)

    def resolve_look(self, arg):
        """«см 3.» / «см монах» -> строка моба в текущей комнате (для записи карточки)."""
        if not self.room:
            return None
        arg = (arg or "").strip().rstrip(".").strip()
        mobs = self.room.get("mobs") or []
        if arg.isdigit():
            pos = int(arg) - 2
            return next((mob[0] for mob in mobs if mob[3] == pos), None)
        key = arg.lower()[:4]
        if key:
            for mob in mobs:
                if re.search(r"(?<![а-яё])" + re.escape(key), mob[0].lower()):
                    return mob[0]
        return None


    # ---------- MSDP ----------
    def request_msdp(self):
        self.msdp_on = True
        self.raw(bytes([IAC, DO, MSDP]))
        self.msdp_send("REPORT", *MSDP_VARS)
        self.msdp_send("SEND", *MSDP_VARS)

    def msdp_send(self, var, *vals):
        b = bytes([IAC, SB, MSDP, M_VAR]) + var.encode()
        for v in vals:
            b += bytes([M_VAL]) + v.encode()
        self.raw(b + bytes([IAC, SE]))

    def on_msdp(self, payload):
        d = msdp_parse(payload)
        room = d.get("ROOM")
        room_updated = False
        if isinstance(room, dict) and room.get("VNUM"):
            ex = {}
            for k, v in (room.get("EXITS") or {}).items():
                k = str(k).strip().upper()[:1]
                if isinstance(v, dict):
                    v = v.get("VNUM") or next(iter(v.values()), "")
                if k in DIRW:
                    ex[k] = str(v)
            vn = str(room["VNUM"])
            moved = bool(self.cur) and self.cur["vnum"] != vn
            self.cur = {"vnum": vn, "area": room.get("AREA", ""), "name": room.get("NAME", ""), "exits": ex}
            self.cur_fresh = True
            room_updated = True
            if moved:
                self.area_xp_relocated(self.cur["area"])
            w = load_world()
            known = w.get(vn)
            if not known or any(known[2].get(k) != v for k, v in ex.items()):
                LIVE[vn] = (self.cur["area"], self.cur["name"], ex)
                with _world_lock:
                    _world.clear()
                self.emit("rooms", True)
            if not self.trail or self.trail[-1][0] != vn:
                self.trail.append([vn, self.cur["area"], self.cur["name"], time.strftime("%H:%M:%S")])
            self.emit("pos", {**self.cur, "trail": list(self.trail)})
            self.sync_room_with_msdp()
            if moved:
                self.poly_move()
        st, ch = dict(self.st), False
        for src, k in (("HEALTH", "hp"), ("HEALTH_MAX", "hpm"), ("MANA", "mp"), ("MANA_MAX", "mpm"),
                       ("MOVEMENT", "mv"), ("MOVEMENT_MAX", "mvm"), ("MONEY", "coins"), ("LEVEL", "level"),
                       ("EXPERIENCE", "xp"), ("EXPERIENCE_MAX", "xpm")):
            if src in d:
                try:
                    st[k] = int(d[src]); ch = True
                except (TypeError, ValueError):
                    pass
        if "AFFECTS" in d:
            a = d["AFFECTS"]
            st["affects"] = list(a.keys()) if isinstance(a, dict) else a if isinstance(a, list) else [str(a)]
            ch = True
        if ch and st != self.st:
            self.st = st
            self.emit("st", st)
        if room_updated:
            self.msdp_room_seq = getattr(self, "msdp_room_seq", 0) + 1
            if getattr(self, "map_run_evt", None):
                self.map_run_evt.set()
            coins = self.prompt_coins if getattr(self, "prompt_coins", None) is not None else self.st.get("coins")
            self.avatar_bank_deposit(coins)

    # ---------- соединение ----------
    def connect(self):
        """Подключение в фоне с повторами: связь с игрой бывает нестабильной (соединение то мгновенное, то 20 с, то обрыв)."""
        if self.connected or getattr(self, "connecting", False):
            return
        self.connecting = True
        threading.Thread(target=self._connect_retry, daemon=True).start()

    def _connect_retry(self):
        try:
            for k in range(1, 6):
                if self.connected:
                    return
                self.emit("sys", f"Подключаюсь к {HOST}:{PORT} (попытка {k} из 5) …")
                if self._connect_once():
                    t = time.time()                     # игра должна прислать приветствие; молчит — пробуем заново
                    while time.time() - t < 25 and self.connected and self.state == "charset":
                        time.sleep(0.3)
                    if not self.connected or self.state != "charset":
                        return
                    self.emit("sys", "Игра не ответила приветствием — переподключаюсь.")
                    self.disconnect()
                    time.sleep(1)
                else:
                    time.sleep(2)
            self.emit("sys", "Не удалось подключиться после 5 попыток. Проверьте связь и нажмите «Подключиться» снова.")
        finally:
            self.connecting = False

    def _connect_once(self):
        try:
            self.sock = socket.create_connection((HOST, PORT), 30)
            self.sock.settimeout(None)
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
            self.t_conn = time.time()
        except OSError as e:
            self.emit("sys", f"Не удалось подключиться: {e}")
            return False
        self.connected = True
        self.user_closed = False
        self.menu_sent = False
        self.msdp_on = False
        self.cur_fresh = False
        self.prompt_coins = None
        self.bank_dep = {"room": None, "coins": None, "pending": None, "at": 0.0}
        self.state = "charset"
        self.emit("status", "on")
        threading.Thread(target=self.reader, daemon=True).start()
        return True

    def disconnect(self):
        self.user_closed = True
        if getattr(self, "map_run", None) and self.map_run.get("state") == "running":
            self.stop_map_run("обрыв связи", quiet=True)
        try:
            self.sock.close()
        except Exception:
            pass

    def raw(self, b):
        if self.connected:
            with self.lock:
                self.sock.sendall(b)

    def send_raw(self, s):
        self.raw(s.encode(ENC, "replace").replace(b"\xff", b"\xff\xff") + b"\r\n")
        if self.connected and self.state == "game" and re.fullmatch(r"сня(?:ть)?\s+вс[её]", s.strip(), re.I):
            mark = "Изменение стафа — " + s.strip()
            try:
                append_game_log(LOG, [mark], datetime.now())
                self.lines.append(mark)
            except OSError as e:
                self.emit("sys", f"Не удалось записать отметку об изменении стафа: {e}")

    def send_password(self, s, save=False):
        """Пароль из поля ввода окна (запрос /password); save — галочка «запомнить» -> аккаунт_<имя>.txt."""
        if self.state != "pass":
            return
        if save:
            remember_password(s)
            self.pw_bad = False
        self.state = "game"
        self.emit("password", False)
        self.emit("echo", "********")
        self.send_raw(s)

    def send_user(self, s):
        if self.state in ("pass", "charset", "user", "off"):
            self.emit("sys", "Команда не отправлена: идёт вход в игру (пароль вводит человек).")
            return
        if s.strip() and getattr(self, "map_run", None) and self.map_run.get("state") == "running":
            self.stop_map_run("ручная команда", quiet=True)
        if self.state == "menu":
            self.emit("sys", "меню персонажа — команда уходит в игру как есть")   # не блокируем: смерть/выбор перса
        if self.state == "wait_pass" and s.strip() and not USER:        # человек сам ввёл имя аккаунта — запомнить
            remember_account(s.strip())
        for ln in s.split("\n"):
            if self.paladin_name() and ln.strip().lower() == "убежище тела":
                self.paladin_shelter_checked = True
                self.paladin_shelter_pending = None
                self.paladin_shelter_result = None
            self.emit("echo", ln)
            mlook = re.match(r"^(?:см|смотр\S*|look)\s+(.+)$", ln.strip(), re.I)
            if mlook:
                with self.look_lock:
                    self.look_req = (self.resolve_look(mlook.group(1)), time.time(), (self.cur or {}).get("vnum"), self.cur_zone())
                threading.Timer(3.1, self.pump_look).start()
            if ln.strip().lower().startswith("мол"):
                plog("%s: в игру уходит «%s»" % (NAME, ln.strip()))
            if ln.strip().lower() == "сумм" and self.state == "game":
                self.summon_far()                       # алиас: призыв всех, у кого «Рядом: Н»
                continue
            if ln.strip().lower() in ("рас", "расс") and self.state == "game":
                threading.Thread(target=self.do_rest, args=(True,), daemon=True).start()   # оба перса
                continue
            if ln.strip().lower() == "ремонт" and self.state == "game":
                self.repair_run("вручную", force=True)   # вручную всегда идём: «путь ремонт» -> «гг !чин все»
                continue
            if self.profile and re.match(r"^#(alias|action|unalias|unaction|hot|unhot|variable|group)\b", ln.strip(), re.I):
                self.emit("sys", self.profile.command(ln.strip()))      # как в JMC: #alias/#action из строки ввода -> в профиль
                self.emit("profile", True)
                continue
            if self.profile and self.state == "game" and ln.strip():
                notes = []
                self.sync_vars()
                cmds = self.profile.expand(ln, notes=notes)
                for n in notes:
                    self.emit("sys", n)
                if cmds != [ln.strip()]:
                    self.emit("sys", "→ " + "; ".join(cmds)[:300])
                for c in cmds:
                    self.send_cmd(c)
            else:
                self.send_raw(ln)

    # ---------- ЧЕК: чс (экипировка), чколб (расходники), проверка = оба, -сет ----------
    CHEK_WORDS = ("чс", "чколб", "проверка", "-сет", "сетгр", "стафгр")
    CHEK_LEADERS = ("зорон", "тадия")                       # когда они лидеры, «груп сортв» / «груп номер обычн» запускает проверку стафа группы
    CHEK_EXPECT = {"зорон": 17, "тадия": 18, "кейб": 18}       # сколько вещей должно быть надето
    CHEK_ITEMS = [("панац", 5, "ПАНАЦЕИ"), ("камней", 5, "КАМНЕЙ"), ("охр", 10, "ОХРАНОК"),
                  ("освоб", 10, "ОСВОБОЖДЕНИЯ"), ("фляг", 4, "ФЛЯГ")]    # ключ для осм, порог, что МАЛО

    def surge_left(self):
        """Остаток прилива сил по таблице «пгр прил.сил»: 0 — ни у кого нет (можно садиться)."""
        self.send_raw("пгр прил.сил")
        time.sleep(1.2)
        best = 0
        for m in (self.group or {}).get("members", []):
            v = ""
            for k in ("ПрСил", "ПрилСил", "Прилив"):
                v = (m["cols"].get(k) or "").strip()
                if v:
                    break
            mm = re.match(r"(\d+):(\d{2})", v)
            if mm:
                best = max(best, int(mm.group(1)) * 60 + int(mm.group(2)))
            elif v and v not in ("Н", "-", "0:00"):
                best = max(best, 1)
        return best

    def do_rest(self, announce=False, minsec=0):
        """«рас»: оба перса отд → расс → ждём HP → вст. announce — позвать напарника группой.
        minsec — минимальное время в «расс» (прилив сил набирается не мгновенно)."""
        if getattr(self, "resting", False) or time.time() < getattr(self, "rest_done_t", 0):
            return                                       # не отдыхаем дважды подряд (иначе таймеры прилива разъезжаются)
        left = self.surge_left()
        if left:                                         # прилив ещё висит (кд общий, длительность разная) — не садимся
            self.emit("sys", "рас: прилив сил ещё %d:%02d — не сажусь" % (left // 60, left % 60))
            self.rest_done_t = time.time() + 30
            return
        self.resting = True
        try:
            if announce and NAME.lower() == "тадия":
                self.send_cmd("гг !рас")                 # Зорон по фк тоже сядет отдыхать
            self.send_raw("отд")
            time.sleep(0.6)
            self.send_raw("расслаб")                     # только прилив сил; хиты лечим перевязкой
            time.sleep(0.6)
            self.send_raw("вст")
            self.emit("sys", "рас: отд; расслаб; вст")
        finally:
            self.resting = False
            self.rest_done_t = time.time() + 30

    def bandage_check(self):
        """Перевязка на лечение (кд 30 с у обоих): Тадия — себе при < 40% хп (других лечений у неё нет); Зорон лечится
        вампиризмом и перевязку тратит на Тадию — при её хп <= 2/5. Снятие дебаффов перевязкой — try_self_debuff/partner_free/leader_free."""
        now = time.time()
        if now < getattr(self, "bandage_t", 0):
            return
        st = self.st or {}
        me = (NAME or "").lower()
        if me == "тадия":
            if st.get("hpm") and st.get("hp", 0) < st["hpm"] * 0.40:
                self.bandage_t = now + 30
                self.send_raw("перевязка")
                self.emit("sys", "перевязка: хп %d/%d — на себя" % (st.get("hp"), st.get("hpm")))
        elif me == "зорон":
            t = next((m for m in (self.group or {}).get("members", []) if "тади" in m.get("real", m["name"]).lower()), None)
            bar = (t or {}).get("cols", {}).get("H")
            if isinstance(bar, int) and bar <= 2:
                self.bandage_t = now + 30
                self.send_raw("перевязка " + self.tnum(t, "тадия"))
                self.emit("sys", "перевязка: Тадия %d/5 хитов — на неё" % bar)

    def yar_tick(self):
        if NAME.lower() != "зорон":
            return
        with self.yar_lock:
            now = time.monotonic()
            if self.yar_enabled and self.state == "game" and now - self.yar_t >= 5 * ROUND:
                self.send_raw("яр х")
                self.yar_t = now

    def yar_set(self, enabled):
        if NAME.lower() != "зорон" or self.state != "game":
            return
        with self.yar_lock:
            changed = self.yar_enabled != enabled
            self.yar_enabled = enabled
            if enabled and changed:
                self.yar_t = float("-inf")
        if enabled:
            self.yar_tick()
        self.emit("sys", "Ярость Зорона: " + ("включена, раз в 5 раундов" if enabled else "выключена"))

    def send_cmd(self, c):
        """Команда из алиаса/триггера: слова ЧЕК делает клиент, остальное уходит в игру."""
        w = c.strip().lower()
        if self.is_necro() and self.necro_cmd(c):
            return
        if w in ("ярон", "яроф"):
            self.yar_set(w == "ярон")
            return
        if w.startswith("ждать"):                       # «ждать 75» из #act/маршрута — пауза, не команда в игру
            try:
                time.sleep(min(5.0, float(w.split()[1]) / 10.0))
            except (IndexError, ValueError):
                pass
            return
        if w in ("рас", "расс", "#рас"):               # отдых + расслабиться, ждём HP, встаём
            threading.Thread(target=self.do_rest, daemon=True).start()
            return
        if w in ("стоп", "stop"):                       # остановить бота, шаг запомнить
            self.bot_stop()
            return
        if w == "старт" or w.startswith("старт "):      # продолжить с запомненного шага
            self.bot_start(c.strip()[5:].strip())
            return
        if w == "сумм":                                 # алиас из триггера/профиля: призыв всех, у кого «Рядом: Н»
            self.summon_far()
            return
        if w == "ремонт":                               # из триггера/профиля: «путь ремонт» -> «гг !чин все»
            self.repair_run("из триггера", force=True)
            return
        if NAME.lower() in self.DRUID and w.split(" ")[0] in ("поли", "морф") and " " in w:
            if self.cd_ready("поли"):                    # «!поли карл 2карл» от лидера: цели на следующий переход
                self.poly_targets = c.strip().split(None, 1)[1]
                self.chek_say("полиморф: цели запомнены — " + self.poly_targets)
            else:                                        # на кд — цели не ждут, лидеру сразу говорим
                self.send_raw("гг морф кд")
                self.chek_say("полиморф на кд — цели от лидера пропущены, «морф кд» в группу")
        elif w.split(" ")[0] == "реск":                 # реск 2 3 — автоспас номеров каждый раунд; реск — выключить
            r = " ".join(w.split()[1:])
            self.rescue_set("" if r in ("0", "выкл") else r)
        elif w.startswith("обл соз") or w.startswith("обл с "):
            self.created_area = self.partner_in_group()
            self.send_raw(c)
        elif w in self.CHEK_WORDS:                      # по очереди, в порядке команд
            if getattr(self, "chek_jobs", None) is None:
                self.chek_jobs = queue.Queue()
                threading.Thread(target=self.chek_worker, daemon=True).start()
            self.chek_jobs.put(w)
        elif w.startswith("след ") or w == "след":      # запоминаем, за кем идём: после страха «след» рвётся
            self.follow_who = c.strip()[5:].strip()
            try:
                with open(os.path.join(HERE, f"след_{NAME}.txt"), "w", encoding="utf-8") as f:
                    f.write(self.follow_who)
            except OSError:
                pass
            self.send_raw(c)
        else:
            self.send_raw(c)

    def refollow(self):
        """«Вы прекратили следовать» (страх, смерть, сбитая строка) — снова идём за тем, за кем шли."""
        who = getattr(self, "follow_who", "") or ""
        if not who:
            try:
                who = open(os.path.join(HERE, f"след_{NAME}.txt"), encoding="utf-8").read().strip()
            except OSError:
                who = ""
        if not who or not self.partner_in_group():
            return
        self.follow_who = who
        self.send_raw("след " + who)
        self.emit("sys", "след сбился — снова следую за " + who)

    # ---------- некромант: ротация ----------
    def is_necro(self):
        """Профиль некроманта: маркер в профиле, старые переменные ротации или имя профиля."""
        if not NAME:
            return False
        v = getattr(self.profile, "vars", None) or {}
        if str(v.get("Класс", "")).strip().lower() in ("некр", "некромант", "necromancer"):
            return True
        if str(v.get("РотацияНекра", "")).strip() not in ("", "0"):
            return True
        if all(k in v for k in ("каст1", "каст2", "каст3", "каст4")):
            return True
        if self.profile and any(k in self.profile.aliases for k in ("крайс", "каст1", "каст2", "каст3", "каст4")):
            return True
        return (NAME or "").strip().lower() in ("некр", "некромант")

    @staticmethod
    def necro_spell_index(text):
        t = re.sub(r"\s+", " ", str(text or "").strip().lower())
        if not t:
            return None
        for i, (name, cmd) in enumerate(NECRO_SPELLS):
            low, c = name.lower(), cmd.lower()
            if t in (low, c, low.replace(" ", "."), low.replace(" ", ""),
                     c.replace(".", " "), c.replace(".", "")):
                return i
        for i, (name, cmd) in enumerate(NECRO_SPELLS):
            if name.lower().startswith(t) or cmd.lower().startswith(t):
                return i
        return None

    def necro_rotation_from_vars(self):
        """Начальная ротация из старых переменных каст1..кастN (для существующих профилей)."""
        v = getattr(self.profile, "vars", None) or {}
        out = []
        for i in range(1, NECRO_MAX_SLOTS + 1):
            val = str(v.get(f"каст{i}", "")).strip()
            if not val:
                continue
            idx = self.necro_spell_index(val)
            if idx is not None:
                out.append(idx)
        return out[:NECRO_MAX_SLOTS]

    def necro_path(self):
        return os.path.join(HERE, f"ротация_{NAME}.json")

    def necro_state(self):
        with self.necro_lock:
            if self.necro is not None:
                return self.necro
            data = {}
            try:
                with open(self.necro_path(), encoding="utf-8") as f:
                    raw = json.load(f)
                if isinstance(raw, dict):
                    data = raw
            except (OSError, ValueError):
                pass
            rot = data.get("rotation")
            if not (isinstance(rot, list) and all(isinstance(x, int) and 0 <= x < len(NECRO_SPELLS) for x in rot)):
                rot = self.necro_rotation_from_vars()
            if not rot:
                rot = [0, 3, 4, 1]
            self.necro = {"rotation": list(rot[:NECRO_MAX_SLOTS]),
                          "announce": bool(data.get("announce", True))}
            return self.necro

    def necro_save(self):
        if not NAME:
            return False
        with self.necro_lock:
            st = self.necro_state()
            path = self.necro_path()
            try:
                with open(path + ".tmp", "w", encoding="utf-8") as f:
                    json.dump(st, f, ensure_ascii=False, indent=2)
                os.replace(path + ".tmp", path)
            except OSError:
                return False
            return True

    def necro_configure(self, rotation=None, announce=None):
        with self.necro_lock:
            st = self.necro_state()
            old_rot, old_ann = list(st["rotation"]), st["announce"]
            if rotation is not None:
                if not (isinstance(rotation, list) and 1 <= len(rotation) <= NECRO_MAX_SLOTS
                        and all(isinstance(x, int) and 0 <= x < len(NECRO_SPELLS) for x in rotation)):
                    return False
                st["rotation"] = list(rotation)
            if announce is not None:
                st["announce"] = bool(announce)
            if self.necro_save():
                return True
            st["rotation"], st["announce"] = old_rot, old_ann
            return False

    def necro_set_rotation(self, indices):
        return self.necro_configure(rotation=indices)

    def necro_messages(self):
        st = self.necro_state()
        cur = " ".join(f"{i + 1}.{NECRO_SPELLS[idx][0]}" for i, idx in enumerate(st["rotation"])
                       if 0 <= idx < len(NECRO_SPELLS))
        avail = " ".join(f"{i + 1}.{name}" for i, (name, _cmd) in enumerate(NECRO_SPELLS))
        example = f"сказ {NAME} !рот 6 1 2 5"
        return {"current": "текущая ротация:" + ((" " + cur) if cur else ""),
                "available": "доступные заклинания: " + avail,
                "example": "пример: " + example + ", инфо по ротации: гг !рот",
                "example_command": example}

    def necro_public(self):
        st = self.necro_state()
        return {"ok": True, "necro": True, "profile": NAME, "name": NAME,
                "available": [{"name": name, "cmd": cmd} for name, cmd in NECRO_SPELLS],
                "rotation": list(st["rotation"]), "announce": st["announce"],
                "max_slots": NECRO_MAX_SLOTS, "messages": self.necro_messages()}

    def necro_say_info(self):
        m = self.necro_messages()
        for text in (m["current"], m["available"], m["example"]):
            self.send_raw("гг " + text)

    def necro_say_current(self):
        self.send_raw("гг " + self.necro_messages()["current"])

    def necro_cast(self):
        """фраг некроманта: каст текущей ротации (первый каст, пом, остальные)."""
        rot = self.necro_state()["rotation"]
        spells = [NECRO_SPELLS[idx][1] for idx in rot if isinstance(idx, int) and 0 <= idx < len(NECRO_SPELLS)]
        if not spells:
            return
        self.send_raw("колд " + spells[0])
        self.send_raw("пом")
        for sp in spells[1:]:
            self.send_raw("колд " + sp)

    def necro_cmd(self, c):
        """Команды некроманта: фраг, рот [номера...], крайс, кастN."""
        if not self.is_necro():
            return False
        s = c.strip()
        if not s:
            return False
        word = s.split()[0].lower()
        rest = s[len(word):].strip()
        args = re.split(r"[\s,]+", rest) if rest else []
        if word == "фраг":
            self.necro_cast()
            return True
        if word == "рот":
            if not args:
                self.necro_say_info()
                return True
            idxs = []
            for a in args:
                if a.isdigit():
                    n = int(a)
                    if 1 <= n <= len(NECRO_SPELLS):
                        idxs.append(n - 1)
                    else:
                        self.send_raw("гг !рот: нет заклинания %s" % a)
                        return True
                else:
                    idx = self.necro_spell_index(a)
                    if idx is None:
                        self.send_raw("гг !рот: нет заклинания %s" % a)
                        return True
                    idxs.append(idx)
            if len(idxs) > NECRO_MAX_SLOTS:
                self.send_raw("гг !рот: не больше %d заклинаний" % NECRO_MAX_SLOTS)
                return True
            if not self.necro_set_rotation(idxs):
                self.send_raw("гг !рот: не удалось сохранить ротацию")
                return True
            self.necro_say_current()
            return True
        if word == "крайс":
            if len(args) == 4:
                idxs = [self.necro_spell_index(a) for a in args]
                if any(x is None for x in idxs):
                    self.send_raw("гг !рот: не понял заклинание")
                    return True
                if not self.necro_set_rotation(idxs):
                    self.send_raw("гг !рот: не удалось сохранить ротацию")
                else:
                    self.necro_say_current()
                return True
            if len(args) == 2 and all(re.fullmatch(r"каст[1-9]", a.lower()) for a in args):
                i, j = int(args[0][4:]) - 1, int(args[1][4:]) - 1
                rot = list(self.necro_state()["rotation"])
                if 0 <= i < len(rot) and 0 <= j < len(rot):
                    rot[i], rot[j] = rot[j], rot[i]
                    if not self.necro_set_rotation(rot):
                        self.send_raw("гг !рот: не удалось сохранить ротацию")
                    else:
                        self.necro_say_current()
                return True
            return True
        m = re.fullmatch(r"каст([1-9])", word)
        if m:
            n = int(m.group(1)) - 1
            rot = list(self.necro_state()["rotation"])
            if args:
                idx = self.necro_spell_index(" ".join(args))
                if idx is None:
                    self.send_raw("гг !рот: нет заклинания %s" % " ".join(args))
                    return True
                if n < len(rot):
                    rot[n] = idx
                else:
                    rot.append(idx)
            elif 0 <= n < len(rot):
                rot.pop(n)
            if not rot:
                self.send_raw("гг !рот: нужна хотя бы одна ротация")
                return True
            if not self.necro_set_rotation(rot):
                self.send_raw("гг !рот: не удалось сохранить ротацию")
            else:
                self.necro_say_current()
            return True
        return False

    def necro_setup(self):
        """При загрузке профиля: зарезервировать команды ротации и поднять её состояние."""
        if not self.profile:
            return
        if self.is_necro():
            self.profile.reserved = set(NECRO_CMDS)
            self.necro_state()
        else:
            self.profile.reserved = set()

    # ---------- друид (Тадия): полиморф по целям лидера, землетрясение -> живые корни ----------
    DRUID = ("тадия",)
    CD_FALLBACK = {"корни": 30, "поли": 300}           # кд (с): корни 30 с, полиморф 5 мин; сообщение «Вы вновь можете…» сбрасывает раньше
    CD_GROUP_SKIP = {"живые корни", "полиморф"}        # полиморф уже озвучен «морф готов», корни слишком частые

    def cd_ready(self, k):
        return time.time() >= getattr(self, "cd_until", {}).get(k, 0)

    def cd_clear(self, k):
        getattr(self, "cd_until", {}).pop(k, None)

    def cd_start(self, k):
        if not hasattr(self, "cd_until"):
            self.cd_until = {}
        self.cd_until[k] = time.time() + self.CD_FALLBACK[k]

    # сбитые с ног враги из любых источников (землетрясение, удар, выстрел, течение, «завалить»): "(кому)" -> ключ из первых букв
    DOWN = re.compile(r"^(?:(.+?) упал[аио]? и больно ударил|(.+?) попытал\S* завалить .*, и (?:он|она|оно|они) упал"
                      r"|.* сби(?:л|ла|ло|ли|вает) (.+?) с ног)")
    UP = re.compile(r"^(.+?) встал[аио]? на ноги")

    @staticmethod
    def down_key(n):
        return re.sub(r"[^а-яёa-z]", "", n.lower())[:4]

    def set_agri(self, on, who=""):
        """Переключить автокаст и подтвердить группе: «гг АГРЮ» / «гг НЕ АГРЮ» (так же отвечает Карис)."""
        self.agri = bool(on)
        self.emit("sys", "автокаст: %s%s" % ("включён" if self.agri else "выключен",
                                             (" (" + who + ")") if who else ""))
        self.send_raw("гг " + ("АГРЮ" if self.agri else "НЕ АГРЮ"))

    def is_leader(self, who):
        """Текущий лидер группы (№1 в таблице; помним его с момента входа в группу)."""
        key = norm_line(who)
        if not key:
            return False
        lead = norm_line(getattr(self, "leader_name", "") or "")
        if not lead:                                     # таблица ещё не приходила — ищем по последней
            for m in (self.group or {}).get("members", []) or []:
                if re.match(r"^1\s", m["name"]):
                    lead = norm_line(m.get("real") or re.sub(r"^\d+\s+", "", m["name"]))
                    break
        return bool(lead) and (key == lead or (len(key) >= 4 and len(lead) >= 4 and key[:4] == lead[:4]))

    def is_ours(self, n, by_charm_name=True):
        """Свой: из таблицы группы (в том числе в падеже: «Кейба», «Штыру») или чармис — в комнате строка
        «(очарован) Гигантский драколич, … стоит тут.»; его имя запоминаем, чтобы и «Гигантский драколич прилетел…»
        не считать врагом."""
        n = n.strip().lower()
        ch = getattr(self, "charmies", None)
        if ch is None:
            ch = self.charmies = set()
        mc = re.match(r"^\(очарован\S*\)\s*(.+?)(?:,|\s+(?:стоит|сидит|летает|отдыхает|спит|лежит|сражается|кружит|парит)\b|\.)", n)
        if mc:
            ch.add(mc.group(1).strip())
            return True
        nw = n.split() if by_charm_name else []           # строка комнаты без «(очарован)» — враг, даже если имя как у чармиса
        for c in ch if nw else ():                        # слово за словом по основе: «гигантского драколича» = «гигантский драколич»
            cw = c.split()
            if len(nw) >= len(cw) and all(a.startswith(b[:max(4, len(b) - 2)]) for a, b in zip(nw, cw)):
                return True
        if re.split(r"[\s,.!]", n, maxsplit=1)[0] in ("тадия", "зорон", (NAME or "").lower()):
            return True                                   # своя пара — своя, даже пока таблицы группы нет (после перезапуска)
        for g in (self.group or {}).get("members", []):
            m = re.sub(r"^\d+\s+", "", g["name"]).strip().lower()
            if m and (n == m or n.startswith(m) or (len(m) >= 4 and n.startswith(m[:-1]))):
                return True
        return False

    ROOTS = re.compile(r"^Множество ползучих корней вылезло из-под земли и обвилось вокруг (.+?)\.")

    def roots_report(self, auto):
        n, self.roots = self.roots, None
        self.emit("sys", f"ЧЕК: {'автокаст корней' if auto else 'корни'} — задело {n} целей")     # «ЧЕК: » — в окно «Проверки», где ты видишь «сбито врагов»

    def druid_line(self, plain, p):
        if NAME.lower() not in self.DRUID:
            return
        s = self.unmorph(plain[p.end():] if p else plain)
        if getattr(self, "roots", None) is not None and (m := self.ROOTS.match(s)) and not self.is_ours(m.group(1)):
            self.roots += 1
        if s.startswith("Вы произнесли магические слова 'живые корни'"):
            self.cd_start("корни")
            self.down = []
            self.roots = 0                                   # считаем «обвилось вокруг …» чужих и сообщаем итог
            threading.Timer(2, self.roots_report, (getattr(self, "roots_auto", False),)).start()
            self.roots_auto = False
        elif s.startswith("Вы произнесли магические слова 'полиморф'"):
            self.cd_start("поли")
        elif s.startswith("Вы вновь можете использовать заклинание "):
            if "'живые корни'" in s:
                self.cd_clear("корни")
                self.down = []
                self.chek_say("живые корни откатились — слежу за сбитыми врагами")
            elif "'полиморф'" in s:
                self.cd_clear("поли")
                self.send_raw("гг морф готов")
                self.chek_say("полиморф откатился — «морф готов» в группу")
        elif self.cd_ready("корни"):                    # на кд корней сбитых не считаем
            now = time.time()
            down = [(k, t) for k, t in getattr(self, "down", []) if now - t < 12]      # сбитый встаёт сам: старше 12 с не в счёте
            if m := self.UP.match(s):
                k = self.down_key(m.group(1))
                for e in down:
                    if e[0] == k:
                        down.remove(e)
                        break
            elif (m := self.DOWN.match(s)):
                n = next(g for g in m.groups() if g)
                if not self.is_ours(n) and n.strip().lower() != "вас":
                    down.append((self.down_key(n), now))
                    if len(down) > 3:
                        self.chek_say(f"сбито врагов: {len(down)} — живые корни")
                        self.cd_start("корни")
                        self.roots_auto = True
                        self.send_raw("к живы.корни")
                        down = []
            self.down = down

    def staf_line(self, plain, p):
        """Лидер (Зорон/Тадия) отсортировал группу — игра отвечает «Группа отсортирована…» только ему: проверяем стаф группы."""
        if NAME.lower() in self.CHEK_LEADERS and (plain[p.end():] if p else plain).startswith("Группа отсортирована")                 and time.time() - getattr(self, "staf_t", 0) > 60:
            self.staf_t = time.time()
            self.send_cmd("стафгр")

    def poly_move(self):
        """При переходе на другую клетку: цели лидера есть и полиморф готов — кастуем и сбрасываем."""
        t = getattr(self, "poly_targets", None)
        if NAME.lower() not in self.DRUID or not t:
            return
        self.poly_targets = None
        if not self.cd_ready("поли"):
            return
        self.cd_start("поли")
        self.send_raw("к полим " + t)
        self.chek_say("полиморф: к полим " + t)

    # ---------- автобег с карты: шаг по MSDP, преграды, известные переходы Аватары ----------
    def map_run_say(self, s):
        self.emit("sys", "АВТОБЕГ: " + s)

    def map_run_status(self):
        with self.map_run_lock:
            r = self.map_run
            if not r:
                return {"active": False, "state": "idle", "dest": None, "from": None,
                        "i": 0, "total": 0, "error": None, "route": []}
            return {"active": r.get("state") == "running" and not r.get("stop"),
                    "state": r.get("state", "idle"), "dest": r.get("dest"), "from": r.get("from"),
                    "i": int(r.get("i", 0)), "total": len(r.get("route") or []),
                    "error": r.get("error"), "route": r.get("route") or []}

    def map_run_feed(self, line):
        text = (line or "").strip()
        if not text:
            return
        with self.map_run_lock:
            r = self.map_run
            if not r or r.get("state") != "running":
                return
            self.map_run_lines.append(text)
            if len(self.map_run_lines) > 200:
                self.map_run_lines.popleft()
            self.map_run_evt.set()

    def map_run_take_lines(self):
        with self.map_run_lock:
            lines = list(self.map_run_lines)
            self.map_run_lines.clear()
            self.map_run_evt.clear()
            return lines

    def map_run_clear_lines(self):
        with self.map_run_lock:
            self.map_run_lines.clear()
            self.map_run_evt.clear()

    def map_run_grouped(self):
        members = (self.group or {}).get("members") or []
        if len(members) > 1:
            return True
        try:
            return bool(self.partner_in_group())
        except Exception:
            return False

    def stop_map_run(self, why="", quiet=False):
        with self.map_run_lock:
            r = self.map_run
            if not r or r.get("state") != "running":
                state = r.get("state") if r else "idle"
                if not quiet and why:
                    self.map_run_say(why)
                return {"ok": True, "active": False, "state": state}
            r["stop"] = True
            r["error"] = why or "остановлен"
            self.map_run_evt.set()
        if not quiet:
            self.map_run_say("остановлен" + (": " + why if why else ""))
        return {"ok": True, "active": False, "state": "stopping", "dest": r.get("dest")}

    def start_map_run(self, dest):
        dest = str(dest or "").strip()
        if not dest:
            return {"ok": False, "error": "не выбрана клетка"}
        if self.state != "game" or not self.connected:
            self.map_run_say("нет подключения к игре")
            return {"ok": False, "error": "нет подключения к игре"}
        v0 = str((self.cur or {}).get("vnum") or "")
        if not v0:
            self.map_run_say("неизвестна текущая клетка")
            return {"ok": False, "error": "неизвестна текущая клетка"}
        w = load_world()
        if dest not in w:
            msg = f"клетка {dest} не найдена на карте"
            self.map_run_say(msg)
            return {"ok": False, "error": msg}
        route = plan_route(v0, dest)
        if route is None:
            msg = f"пути {v0} → {dest} нет"
            self.map_run_say(msg)
            return {"ok": False, "error": msg}
        with self.map_run_lock:
            old = self.map_run
            if old and old.get("state") == "running":
                old["stop"] = True
                old["error"] = "новый запуск"
                self.map_run_evt.set()
            old_thread = old.get("thread") if old else None
        if old_thread and old_thread.is_alive() and old_thread is not threading.current_thread():
            old_thread.join(timeout=0.5)
        with self.map_run_lock:
            run = {"from": v0, "dest": dest, "route": route, "i": 0, "state": "running",
                   "stop": False, "error": None, "started": time.time(), "door_tries": {},
                   "blocked": set(), "thread": None}
            self.map_run = run
            self.map_run_lines.clear()
            self.map_run_evt.clear()
        if not route:
            with self.map_run_lock:
                run["state"] = "done"
            self.map_run_say(f"уже на месте: {dest} ({w[dest][1]})")
            self.emit("run", self.map_run_status())
            return {"ok": True, "route": route, "steps": 0, "state": "done", "dest": dest, "from": v0}
        via = " через Аватару" if any(s.get("kind") != "move" for s in route) else ""
        self.map_run_say(f"маршрут {v0} → {dest}: шагов {len(route)}{via}")
        self.emit("run", self.map_run_status())
        th = threading.Thread(target=self.map_run_loop, args=(run,), daemon=True)
        run["thread"] = th
        th.start()
        return {"ok": True, "route": route, "steps": len(route), "state": "running",
                "dest": dest, "from": v0, "via_avatar": bool(via)}

    def _map_run_finish(self, run, state, error=None, message=None):
        with self.map_run_lock:
            run["state"] = state
            run["error"] = error
            current = self.map_run is run
        if current:
            if message:
                self.map_run_say(message)
            self.emit("run", self.map_run_status())

    def map_run_loop(self, run):
        try:
            while run.get("i", 0) < len(run.get("route") or []):
                if run.get("stop"):
                    raise MapRunStop(run.get("error") or "остановлено")
                if self.state != "game":
                    raise MapRunStop("не в игре")
                if not self.connected:
                    raise MapRunStop("обрыв связи")
                step = run["route"][run["i"]]
                try:
                    ok, err = self.map_run_step(run, step)
                except MapRunDetour as det:
                    cur_v = str((self.cur or {}).get("vnum") or "")
                    if cur_v and cur_v != str(step.get("from")):
                        raise MapRunStop(det.reason)
                    blocked = run.setdefault("blocked", set())
                    blocked.add(det.key)
                    new_route = plan_route(cur_v or step.get("from"), run["dest"], avoid=blocked)
                    if new_route is not None:
                        run["route"] = new_route
                        run["i"] = 0
                        self.map_run_say(f"обход: {det.reason}; новый маршрут {len(new_route)} шагов")
                        if self.map_run is run:
                            self.emit("run", self.map_run_status())
                        continue
                    raise MapRunStop(det.reason + "; обхода нет")
                if not ok:
                    raise MapRunStop(run.get("error") if run.get("stop") else (err or "шаг не выполнен"))
                run["i"] += 1
                if self.map_run is run:
                    self.emit("run", self.map_run_status())
            name = (load_world().get(run["dest"]) or ["", "?"])[1]
            self._map_run_finish(run, "done", None, f"на месте: {run['dest']} ({name})")
        except MapRunStop as e:
            self._map_run_finish(run, "stopped", str(e), "стоп: " + str(e))
        except Exception as e:
            self._map_run_finish(run, "error", repr(e), "сбой: %r" % (e,))

    def map_run_step(self, run, step):
        cur_v = str((self.cur or {}).get("vnum") or "")
        if cur_v != str(step.get("from")):
            return False, f"сбился: ожидали {step.get('from')}, сейчас {cur_v}"
        kind = step.get("kind")
        if kind == "move":
            return self.map_run_move(run, step)
        if kind == "portal":
            return self.map_run_action(run, step, step.get("cmd") or "войти портал")
        if kind == "special":
            return self.map_run_action(run, step, step.get("cmd") or "")
        if kind == "buy":
            cmd = (step.get("group_cmd") if self.map_run_grouped() else step.get("cmd")) or "куп 1"
            return self.map_run_action(run, step, cmd)
        return False, f"неизвестный шаг {kind!r}"

    def map_run_action(self, run, step, cmd):
        start, expected = str(step.get("from") or ""), str(step.get("to") or "")
        kind = step.get("kind")
        self.map_run_clear_lines()
        seq = getattr(self, "msdp_room_seq", 0)
        self.send_raw(cmd)
        deadline = time.monotonic() + MAP_PORTAL_TIMEOUT
        while time.monotonic() < deadline:
            if run.get("stop"):
                return False, run.get("error") or "остановлено"
            if self.state != "game":
                return False, "не в игре"
            for text in self.map_run_take_lines():
                if MAP_ACTION_FAIL_RE.match(text.strip()):
                    key = (f"special|{start}|{expected}|{cmd}" if kind == "special"
                           else f"{kind}|{start}|{expected}")
                    raise MapRunDetour(key, f"«{cmd}»: {text.strip()[:100]}")
            if getattr(self, "msdp_room_seq", 0) > seq:
                ev = str((self.cur or {}).get("vnum") or "")
                if ev and ev != start:
                    if ev == expected:
                        return True, ""
                    return False, f"телепорт/сбился после «{cmd}»: ожидали {expected}, пришли {ev}"
                seq = getattr(self, "msdp_room_seq", 0)
            self.map_run_evt.wait(min(0.05, max(0.0, deadline - time.monotonic())))
        if kind == "special":
            raise MapRunDetour(f"special|{start}|{expected}|{cmd}",
                               f"«{cmd}»: нет подтверждения перехода")
        return False, f"не подтверждено по MSDP: «{cmd}» {start} → {expected}"

    def map_run_door_line(self, run, text, step, door):
        s = (text or "").strip()
        if not s or step.get("kind") != "move":
            return ("", "")
        m = DOOR_CLOSED_RE.match(s) or DOOR_SHUT_RE.match(s)
        if m:
            name = m.group(1).strip()
            key = door_key_word(name)
            d = step.get("dir")
            dir_full = DIRW.get(d, d) or step.get("cmd")
            tkey = f"{step.get('from')}|{d}"
            tries = run.setdefault("door_tries", {})
            tries[tkey] = int(tries.get(tkey, 0)) + 1
            if tries[tkey] > MAP_DOOR_RETRIES:
                return "detour", f"преграда «{name}» ({dir_full}): попытки исчерпаны"
            door.clear()
            door.update(name=name, key=key, dir=d, dir_full=dir_full, stage="open")
            cmd = f"откр {key} {dir_full}"
            self.map_run_say(f"преграда «{name}» ({dir_full}) — {cmd}")
            self.send_raw(cmd)
            return "", ""
        if door.get("key"):
            if DOOR_NO_KEY_RE.match(s):
                return "detour", f"заперто, нет ключа: «{door['name']}» ({door['dir_full']})"
            if DOOR_CANT_RE.match(s):
                return "detour", f"не удалось открыть/отпереть «{door['name']}» ({door['dir_full']}): {s[:90]}"
            if DOOR_ALREADY_RE.match(s):
                return "resend", ""
            if DOOR_UNLOCKED_RE.match(s):
                door["stage"] = "opening"
                cmd = f"откр {door['key']} {door['dir_full']}"
                self.map_run_say(f"отперли — {cmd}")
                self.send_raw(cmd)
                return "", ""
            if DOOR_OPENED_RE.match(s):
                door["stage"] = "opened"
                return "resend", ""
            if DOOR_LOCKED_RE.match(s) and "не заперт" not in s.lower():
                door["stage"] = "unlock"
                cmd = f"отпер {door['key']} {door['dir_full']}"
                self.map_run_say(f"заперто — {cmd}")
                self.send_raw(cmd)
                return "", ""
        else:
            if DOOR_NO_KEY_RE.match(s):
                return "detour", f"нет ключа: {s[:90]}"
            if DOOR_CANT_RE.match(s):
                return "detour", f"преграда: {s[:90]}"
            if DOOR_ALREADY_RE.match(s):
                return "resend", ""
            ml = DOOR_LOCKED_RE.match(s)
            if ml and "не заперт" not in s.lower():
                name = ml.group(1).strip()
                key = door_key_word(name)
                d = step.get("dir")
                dir_full = DIRW.get(d, d) or step.get("cmd")
                tkey = f"{step.get('from')}|{d}"
                tries = run.setdefault("door_tries", {})
                tries[tkey] = int(tries.get(tkey, 0)) + 1
                if tries[tkey] > MAP_DOOR_RETRIES:
                    return "detour", f"преграда «{name}» ({dir_full}): попытки исчерпаны"
                door.update(name=name, key=key, dir=d, dir_full=dir_full, stage="unlock")
                cmd = f"отпер {key} {dir_full}"
                self.map_run_say(f"заперто — {cmd}")
                self.send_raw(cmd)
                return "", ""
        if MOVE_FAIL_RE.match(s):
            return "detour", f"шаг не выполнен: {s[:100]}"
        return "", ""

    def map_run_move(self, run, step):
        d = step.get("dir")
        dir_full = DIRW.get(d, d) or step.get("cmd")
        wk = load_world().get(str(step.get("from"))) or ["", "", {}]
        if dt_blocked(wk[0], wk[1], d):
            return False, f"ДТ/запрет: {step.get('from')} ({wk[1]}) {dir_full}"
        door = {}
        self.map_run_clear_lines()
        seq = getattr(self, "msdp_room_seq", 0)
        self.send_raw(step.get("cmd") or dir_full)
        deadline = time.monotonic() + MAP_STEP_TIMEOUT
        resends = 0
        while time.monotonic() < deadline:
            if run.get("stop"):
                return False, run.get("error") or "остановлено"
            if self.state != "game":
                return False, "не в игре"
            for text in self.map_run_take_lines():
                action, err = self.map_run_door_line(run, text, step, door)
                if action == "stop":
                    return False, err
                if action == "detour":
                    raise MapRunDetour(f"move|{step.get('from')}|{d}", err)
                if action == "resend":
                    resends += 1
                    if resends > 4:
                        raise MapRunDetour(
                            f"move|{step.get('from')}|{d}",
                            f"преграда не поддалась: {step.get('from')} → {step.get('to')} ({dir_full})")
                    self.send_raw(step.get("cmd") or dir_full)
                    deadline = time.monotonic() + MAP_STEP_TIMEOUT
            if getattr(self, "msdp_room_seq", 0) > seq:
                ev = str((self.cur or {}).get("vnum") or "")
                if ev and ev != str(step.get("from")):
                    if ev == str(step.get("to")):
                        return True, ""
                    return False, f"телепорт/сбился: ожидали {step.get('to')}, пришли {ev}"
                seq = getattr(self, "msdp_room_seq", 0)
            self.map_run_evt.wait(min(0.05, max(0.0, deadline - time.monotonic())))
        return False, f"шаг не подтверждён по MSDP: {step.get('from')} → {step.get('to')} ({dir_full})"

    def bot_state(self):
        if not hasattr(self, "bot"):
            self.bot = {"zone": "", "i": 0, "run": False, "state": "idle"}
            try:
                with open(os.path.join(HERE, f"бот_{NAME}.json"), encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, dict):
                    self.bot.update({k: d[k] for k in ("zone", "i", "state", "zones") if k in d})
            except Exception:
                pass
        return self.bot

    def bot_save(self):
        st = self.bot_state()
        try:
            with open(os.path.join(HERE, f"бот_{NAME}.json"), "w", encoding="utf-8") as f:
                json.dump({"zone": st.get("zone", ""), "i": st.get("i", 0), "state": st.get("state", "idle"),
                           "zones": int(st.get("zones") or 0)}, f, ensure_ascii=False)
        except OSError:
            pass

    def repair_run(self, why="вручную", force=False):
        """Починка: состояния из «экип» -> «путь ремонт» -> дошли -> «гг !чин все» (каждый чинит себя)."""
        if self.state != "game" or getattr(self, "repair_busy", False):
            self.emit("sys", "ремонт: сейчас нельзя (не в игре или уже иду)")
            return False
        rows = [] if force else self.equip_state()
        bad = [(s, n, c) for s, n, c in rows if "плохое" in c.lower() or "слом" in c.lower()]
        if not force and rows and not bad:
            self.emit("sys", "ремонт (%s): вещи в порядке — чинить нечего" % why)
            return False
        self.repair_busy = True
        if bad:
            self.emit("sys", "ремонт (%s): прочитал %d вещей, чинить %d — %s"
                      % (why, len(rows), len(bad), ", ".join(n for _, n, _ in bad[:4])))
        elif not rows:
            self.emit("sys", "ремонт (%s): иду чинить (состояния не читал)" % why)
        else:
            self.emit("sys", "ремонт (%s): плановая починка" % why)
        self.emit("sys", "ремонт (%s): «путь ремонт»" % why)

        def go():
            try:
                self.repair_wait = time.time()            # ждём «Вы достигли пункта назначения.»
                self.repair_arrived = self.repair_sent = 0
                self.send_raw("путь ремонт")
                shop = re.compile(r"кузн|ремонт|почин|оружей|кузнец", re.I)
                t0 = time.time()
                while time.time() - t0 < 45 and self.state == "game":
                    if getattr(self, "repair_arrived", 0) or shop.search((self.cur or {}).get("name", "")):
                        break
                    time.sleep(1)
                if not getattr(self, "repair_sent", 0):   # строка «дошли» не пришла — кричим отсюда
                    self.repair_sent = time.time()
                    self.send_raw("гг !чин все")
                    self.emit("sys", "ремонт: «гг !чин все» (клетка «%s»)" % (self.cur or {}).get("name", "?"))
                if not self.partner_in_group():           # напарника нет в группе — чиним себя сами
                    self.send_raw("чинить все")
                    self.emit("sys", "ремонт: напарника нет в группе — чиню себя сам")
                time.sleep(1.5)
            finally:
                self.repair_wait = 0
                self.repair_busy = False

        threading.Thread(target=go, daemon=True).start()
        return True

    def bot_say(self, s):
        self.emit("sys", "БОТ: " + s)

    def bot_steps(self, zone):
        info = BOT_ROUTES.get(zone)
        if not info:
            return None
        p = os.path.join(BOT_DIR, info["file"])
        try:
            data = open(p, "rb").read()
        except OSError:
            return None
        try:
            t = data.decode("utf-8")
        except UnicodeDecodeError:
            t = data.decode("cp1251", "replace")
        return [x.strip() for x in t.splitlines() if x.strip()]

    def bot_start(self, arg=""):
        st = self.bot_state()
        zone = (arg or "").strip().lower().replace("амон сул", "амон") or st.get("zone") or "амон"
        if zone not in BOT_ROUTES:
            self.bot_say("не знаю зону «%s» (есть: %s)" % (zone, ", ".join(BOT_ROUTES)))
            return
        if (arg or "").strip() or st.get("zone") != zone:   # «старт <зона>» — всегда с начала
            st["i"] = 0
        steps = self.bot_steps(zone)
        if not steps:
            self.bot_say("не нашёл маршрут " + BOT_ROUTES[zone]["file"])
            return
        st.update(zone=zone, run=True, state="running")
        self.shard_done = getattr(self, "shard_done", set()) | self.shards_from_log()   # уже взятые клетки — не стоим на них
        self.run_start_t = time.time()
        self.bot["steps"] = steps
        self.bot_save()
        self.bot_say("старт «%s» с шага %d из %d" % (zone, st.get("i", 0) + 1, len(steps)))
        if not (getattr(self, "bot_thread", None) and self.bot_thread.is_alive()):
            self.bot_thread = threading.Thread(target=self.bot_loop, daemon=True)
            self.bot_thread.start()

    def bot_stop(self):
        st = self.bot_state()
        st["run"] = False
        st["state"] = "paused"
        self.bot_save()
        self.bot_say("стоп на шаге %d — запомнил, «старт» продолжит отсюда" % (st.get("i", 0) + 1))

    def bot_loop(self):
        st = self.bot_state()
        try:
            steps = self.bot.get("steps") or self.bot_steps(st.get("zone", ""))
            if not steps:
                self.bot_say("маршрут не загружен")
                return
            self.bot["steps"] = steps
            v = (self.cur or {}).get("vnum", "")
            if st.get("i", 0) == 0:
                area0 = (self.cur or {}).get("area", "")
                if area0 in ZONE_AREAS and self.obl_recent(st.get("zone", "")):
                    i0 = self.bot_start_index(steps, v)     # зона не доделана, а область ещё висит — идём по текущей
                    if i0:
                        st["i"] = i0
                        self.bot_save()
                        self.bot_say("область ещё висит — продолжаю в ней с шага %d" % (i0 + 1))
                if st.get("i", 0) == 0:
                    if not self.bot_prelude(st):
                        return
                    info = BOT_ROUTES[st["zone"]]
                    st["i"] = info.get("step", self.bot_start_index(steps, info["start"]))
                    self.bot_save()
            while st.get("run") and st["i"] < len(steps):
                self.bot_do(steps[st["i"]], st)
                if not st.get("run"):
                    break
                if st.get("jump") is not None:            # маршрут прыгает через #scr seekstep = N
                    st["i"] = int(st.pop("jump"))
                else:
                    st["i"] += 1
                self.bot_save()
            if st["i"] >= len(steps) and st.get("run"):
                st.update(run=False, state="done")
                st["zones"] = int(st.get("zones") or 0) + 1
                self.bot_save()
                if st["zones"] % 3 == 0:                  # плановая починка после 3 зон — без проверки
                    why, force = "3 зоны", True
                else:
                    bad = self.equip_bad()                # состояния вещей — из «экип», без осмотров
                    why, force = ("по необходимости", False) if bad else ("", False)
                    if bad:
                        self.emit("sys", "вещи требуют починки: " + ", ".join(n for _, n, _ in bad[:5]))
                self.bot_say("маршрут пройден (зон без починки: %d)%s" % (st["zones"], " — чинить" if why else ""))
                if why:
                    area = (self.cur or {}).get("area", "")
                    if re.search(r"город|ривенделл|элендор|геолант|огис|фелонад|стэдвик", area, re.I):
                        self.repair_run(why, force=force)
                    else:
                        self.emit("sys", "%s — пора чинить: «путь ремонт; чинить все» (сейчас «%s»)" % (why, area or "?"))
        except Exception as e:
            st["run"] = False
            st["state"] = "error"
            self.bot_save()
            self.bot_say("сбой: %r" % (e,))

    def bot_start_index(self, steps, vnum):
        for i, s in enumerate(steps):
            if ("==%s}" % vnum) in s.replace(" ", ""):
                return i
        return 0

    def obl_active(self, zone_name):
        """«обл»: активный экземпляр зоны (пока висит, новый не создать). Возвращает строку таблицы или ''."""
        if not zone_name:
            return ""
        for ln in self.chek_cmd("обл", quiet=1.0):
            low = ln.lower()
            if "активен" in low and zone_name.lower() in low:
                return ln.strip()
        return ""

    AREA_CREATED = re.compile(
        r"^(?:.+? создал[аи]?|Вы создали|Создан) экземпляр зоны\s+['«]([^'»]+)['»](?:\s+\(сложность [^)]*\))?(?:\s+\(режим группы без ботов\))?\.?$",
        re.I,
    )
    AREA_XP_GAIN = re.compile(r"^Вы получили ([0-9]+(?:[ \u00a0\u202f][0-9]{3})*) единиц[уы]? опыта\.$", re.I)
    AREA_XP_REQUEST = re.compile(r'^.+? группе: "(?P<live>!)?эксп(?:\s+(?P<zone>[^"]+))?"\s*$', re.I)
    AREA_XP_FINISH = re.compile(r'^.+? группе: "!?зона закончена[.!]?"\s*$', re.I)
    AREA_XP_RECALL = re.compile(
        r"^(?:Вы (?:посмотрели на себя и )?произнесли магические слова 'слово возврата'"
        r"|.+? произн[её]с[а-яё]* магические слова 'массовое слово возврата')", re.I
    )
    AREA_XP_ZONE_NAMES = {"пятка": "пятипалая гора", "пятку": "пятипалая гора"}

    def area_xp_data(self):
        if not hasattr(self, "area_xp_book"):
            self.area_xp_book = {"active": None, "runs": []}
            try:
                with open(os.path.join(HERE, f"опыт_области_{NAME}.json"), encoding="utf-8") as f:
                    saved = json.load(f)
                if isinstance(saved, dict) and isinstance(saved.get("runs"), list):
                    self.area_xp_book = saved
                elif isinstance(saved, dict) and isinstance(saved.get("xp"), int):
                    # Старый формат хранил только один замер и не записывал время.
                    if saved.get("finished"):
                        self.area_xp_book["runs"].append(saved)
                    else:
                        self.area_xp_book["active"] = saved
            except (OSError, ValueError):
                pass
        return self.area_xp_book

    def save_area_xp(self):
        path = os.path.join(HERE, f"опыт_области_{NAME}.json")
        try:
            with open(path + ".tmp", "w", encoding="utf-8") as f:
                json.dump(self.area_xp_data(), f, ensure_ascii=False, indent=2)
            os.replace(path + ".tmp", path)
        except OSError as exc:
            self.emit("sys", f"Опыт ({NAME}): не удалось сохранить замер: {exc}")

    @staticmethod
    def area_xp_stamp():
        return datetime.now().astimezone().isoformat(timespec="seconds")

    def report_area_xp(self, record, empty_message):
        if NAME.lower() != "тадия":
            return
        if record is None:
            self.emit("sys", empty_message)
            return
        total = f'{record["xp"]:,}'.replace(",", " ")
        message = f'гг ЭКСП={total} | {record["zone"]}'
        started, ended = record.get("started_at"), record.get("ended_at")
        if started and ended:
            begin, finish = datetime.fromisoformat(started), datetime.fromisoformat(ended)
            times = begin.strftime("%d.%m %H:%M:%S") + "–" + finish.strftime(
                "%H:%M:%S" if begin.date() == finish.date() else "%d.%m %H:%M:%S"
            )
            message += " | " + times
        duration = record.get("elapsed_seconds")
        if duration is not None:
            minutes, seconds = divmod(duration, 60)
            message += f" | {minutes}:{seconds:02d}"
        rate = record.get("xp_per_minute")
        if rate is not None:
            message += " | " + f"{rate:,}".replace(",", " ") + "/мин"
        if not ended and not record.get("finished"):
            message += " | текущий замер"
        self.send_raw(message)

    def finish_area_xp(self, reason, ended=None, announce=True):
        book = self.area_xp_data()
        active = book.get("active")
        if active is None:
            return
        ended = ended or self.area_xp_stamp()
        started = active.get("started_at")
        elapsed = None if not started else max(
            0, int((datetime.fromisoformat(ended) - datetime.fromisoformat(started)).total_seconds())
        )
        entry = {
            "zone": active["zone"], "date": (started or ended)[:10], "started_at": started, "ended_at": ended,
            "elapsed_seconds": elapsed, "xp": active["xp"],
            "xp_per_minute": round(active["xp"] * 60 / elapsed) if elapsed else None, "reason": reason,
        }
        book["runs"].append(entry)
        book["active"] = None
        self.area_xp_recall = None
        self.save_area_xp()
        if announce:
            self.report_area_xp(entry, "")

    def area_xp_relocated(self, area):
        pending = getattr(self, "area_xp_recall", None)
        if pending is None:
            return
        previous, expires = pending
        if time.monotonic() > expires:
            self.area_xp_recall = None
        elif area and norm_line(area) != previous:
            self.finish_area_xp("рекол")

    def track_area_xp(self, line):
        created = self.AREA_CREATED.fullmatch(line)
        gained = self.AREA_XP_GAIN.fullmatch(line)
        report = self.AREA_XP_REQUEST.fullmatch(line)
        command = self.AREA_XP_FINISH.fullmatch(line)
        scroll = line.startswith("Руны охранного свитка вспыхнули")
        recall = self.AREA_XP_RECALL.match(line)
        if not NAME or not (created or gained or report or command or scroll or recall):
            return
        book = self.area_xp_data()
        if report:
            zone = norm_line(report["zone"] or "")
            zone = self.AREA_XP_ZONE_NAMES.get(zone, zone)
            latest = next((run for run in reversed(book["runs"])
                           if not zone or norm_line(run["zone"]) == zone), None)
            if report["live"] and not zone and book["active"]:
                latest = book["active"]
            self.report_area_xp(latest, "Опыт: для этой команды пока нет завершённого замера.")
        elif created:
            started = self.area_xp_stamp()
            self.finish_area_xp("создание следующей области", ended=started, announce=False)
            book["active"] = {"zone": created[1], "started_at": started, "xp": 0}
            self.save_area_xp()
            self.emit("sys", f'Опыт ({NAME}): начат замер для области «{created[1]}».')
        elif command or scroll:
            self.finish_area_xp("команда группы" if command else "охранный свиток")
        elif gained and book["active"]:
            book["active"]["xp"] += int(re.sub(r"\s", "", gained[1]))
            self.save_area_xp()
        elif recall and book["active"]:
            current = norm_line((self.cur or {}).get("area", ""))
            if current and current == norm_line(book["active"]["zone"]):
                self.area_xp_recall = (current, time.monotonic() + 8)

    def obl_file(self, zone):
        return os.path.join(HERE, "область_%s.txt" % (zone or "зона"))

    def obl_recent(self, zone):
        """Когда создавали область: кд 60 минут + минута. Пока она висит — новую не создать."""
        try:
            with open(self.obl_file(zone), encoding="utf-8") as f:
                t = float(f.read().strip())
        except (OSError, ValueError):
            return 0
        return t if time.time() - t < 61 * 60 else 0

    def obl_save(self, zone):
        self.shard_done = set()                          # новая область — осколки в ней ещё не взяты
        self.shards_given = False
        try:
            with open(self.obl_file(zone), "w", encoding="utf-8") as f:
                f.write("%d" % time.time())
        except OSError:
            pass
        self.bot_say("запомнил: область создана в %s, следующая не раньше %s"
                     % (time.strftime("%H:%M"), time.strftime("%H:%M", time.localtime(time.time() + 61 * 60))))

    def bot_prelude(self, st):
        """Довести до входа в зону: аватара -> Ривенделл -> спидволк. Без этого маршрут начинается в Артуанели."""
        start = BOT_ROUTES[st["zone"]]["start"]
        v = (self.cur or {}).get("vnum", "")
        if NAME.lower() == "тадия" and not str(v).startswith(("5", "9")) and not getattr(self, "regen_pre", False):
            self.regen_pre = True                        # перед запуском, на складе: первый каст регенерации
            self.send_raw("к реген тадия")
            self.emit("sys", "регенерация: первый каст на Тадию (склад)")
        name = ((self.cur or {}).get("name") or "")
        area = ((self.cur or {}).get("area") or "")
        if (v != start and v != "500001" and not str(v).startswith("9")
                and area not in ("Гален", "Город Геолант")):
            self.bot_say("возврат словом возврата из «%s»" % area)   # из зоны/города — в Гален
            self.send_cmd("колд сл.возв")
            time.sleep(5.0)
            v = (self.cur or {}).get("vnum", "")
            name = ((self.cur or {}).get("name") or "")
            area = ((self.cur or {}).get("area") or "")
        if not getattr(self, "staff_on", False):
            self.staff_on = True                         # перед зоной следим за магическим посохом (заряжай)
        self.keep_group(st, limit=25)                     # словом возврата улетела только я — напарника зовём
        if v != start and v != "500001" and "Портал в Ривенделл" not in name and v != "90053":
            if not str(v).startswith("9"):              # уже в аватаре — спидволк не нужен
                p = find_path(v, "450842")              # спидволк до «Портал в пустоту» (аватара)
                if p:
                    self.bot_say("спидволк до аватары: %s" % "".join(p))
                    self.send_raw(";".join(DIRW.get(d, d) for d in p))   # вне зоны — одной пачкой, а не по клетке
                    end = time.time() + 10
                    while time.time() < end and (self.cur or {}).get("vnum") != "450842":
                        time.sleep(0.5)
                    self.bot_say("вхожу в портал аватары")
                    self.send_cmd("войти")
                    end = time.time() + 8
                    while time.time() < end and not str((self.cur or {}).get("vnum", "")).startswith("9"):
                        time.sleep(0.5)
                else:
                    self.bot_say("к аватаре: путь ава")
                    self.send_cmd("путь ава")
                    end = time.time() + 15
                    while time.time() < end and not str((self.cur or {}).get("vnum", "")).startswith("9") \
                            and (self.cur or {}).get("vnum") != "500001":
                        time.sleep(0.5)
            self.bot_say("куп 2 → ждать 2 → 2")
            self.send_cmd("куп 2")
            time.sleep(2.0)
            self.send_cmd("2")
            time.sleep(1.0)
            self.bot_say("путь ривен (болванка вместо пачки — дай пачку, впишу)")
            self.send_cmd("путь ривен")
            end = time.time() + 25
            while time.time() < end and "Портал в Ривенделл" not in ((self.cur or {}).get("name") or "") \
                    and (self.cur or {}).get("vnum") not in ("90053", "500001"):
                time.sleep(0.5)
        if (self.cur or {}).get("vnum") != "500001":
            self.bot_say("в портал: войти портал")
            self.bot_send("войти портал")
            end = time.time() + 6
            while time.time() < end and (self.cur or {}).get("vnum") != "500001":
                time.sleep(0.5)
            if (self.cur or {}).get("vnum") != "500001":
                self.bot_send("войти")
                time.sleep(2.0)
        if (self.cur or {}).get("vnum") == "500001":
            walk = expand_walk(BOT_WALK.get(st["zone"], ""))
            self.send_raw(";".join(walk))                # спидволк от портала аватары до входа в зону — одной пачкой
            end = time.time() + 25
            while time.time() < end and (self.cur or {}).get("vnum") != start and st.get("run"):
                time.sleep(0.5)
        if (self.cur or {}).get("vnum") != start:
            self.bot_say("не доехал до %s, стою в %s — правь и «старт»" % (start, (self.cur or {}).get("vnum")))
            st["run"] = False
            self.bot_save()
            return False
        create = BOT_ROUTES[st["zone"]].get("create")
        active = self.obl_active(BOT_ROUTES[st["zone"]].get("zone_name", "")) if create else ""
        if create and active:
            self.bot_say("экземпляр зоны уже активен (%s) — новый не создаю, доходим текущий" % active[:70])
            create = None
        recent = self.obl_recent(st["zone"])
        if create and recent:
            self.bot_say("область создана в %s — новую не создаю до %s, доходим текущую"
                         % (time.strftime("%H:%M", time.localtime(recent)),
                            time.strftime("%H:%M", time.localtime(recent + 61 * 60))))
            create = None
        if create:                                       # экземпляр зоны: без него маршрут идёт по обычной зоне
            self.created_area = self.partner_in_group()  # создавали в группе — сможем призывать
            if not getattr(self, "rest_zone", False):    # клетка ПЕРЕД зоной — садимся и берём прилив сил
                self.rest_zone = True
                self.bot_say("перед зоной: отд;расс (прилив сил, кд 12 мин)")
                self.do_rest(announce=True, minsec=20)
            pre = BOT_ROUTES[st["zone"]].get("pre")
            if pre:
                self.bot_say("перед созданием: " + pre)
                self.send_cmd(pre)                     # не через bot_send: «реж» в списке пропускаемых
                time.sleep(1.0)
            self.bot_say("создаю область: " + create)
            self.creating = True
            self.send_cmd(create)                     # групповая строка: создаёт тот, у кого фк
            time.sleep(2.0)
        self.bot_say("на месте (%s), дальше маршрут" % start)
        return True

    SHARD_CELLS = ("504029", "504028", "504027", "504002")

    def shards_now(self):
        """Сколько древних осколков в инвентаре (по «инв»): счётчик в памяти теряется при перезапуске окна."""
        n = 0
        for l in self.chek_cmd("инв", quiet=1.0):
            m = re.match(r"^\s*древние осколки(?:\s*\[(\d+)\])?\s*$", l.strip(), re.I)
            if m:
                n += int(m.group(1) or 1)
        return n

    def shards_from_log(self):
        """Клетки, где осколок уже взят в текущей области (по осколки_<имя>.log): после перезапуска окна память пуста."""
        t0 = self.obl_recent(self.bot_state().get("zone", ""))
        out = set()
        if not t0:
            return out
        try:
            for ln in open(os.path.join(HERE, f"осколки_{NAME}.log"), encoding="utf-8"):
                p = ln.split(" ", 3)
                if len(p) < 4 or "взял" not in p[3]:
                    continue
                # shortcut: год берём текущий — область через Новый год посчитается неверно, раз в год не страшно
                t = time.mktime(time.strptime("%s.%s %s" % (p[0], time.strftime("%Y"), p[1]), "%d.%m.%Y %H:%M:%S"))
                if t >= t0 - 5:
                    out.add(p[2])
        except (OSError, ValueError):
            pass
        return out

    def shard_wait(self, cell, st, secs=12):
        """Клетка осколка: добить и обобрать трупы, пока осколок не в руках — иначе уйдём без него."""
        if self.shards_now() >= 4:
            return True
        t0 = time.time()
        said = False
        while st.get("run") and time.time() - t0 < secs:
            if cell in getattr(self, "shard_done", set()):
                return True
            if not said:
                said = True
                self.bot_say("клетка осколка %s — добиваю и обираю" % cell)
            for c in ("взя все все.труп", "взя все"):
                self.send_raw(c)
                time.sleep(0.6)
                if cell in getattr(self, "shard_done", set()):
                    return True
            if not self.hostile_mobs():
                self.send_raw("смотреть")
                time.sleep(1.0)
                self.send_raw("взя все все.труп")
                time.sleep(0.6)
            time.sleep(1.5)
        self.bot_say("осколок в клетке %s не взялся — иду дальше" % cell)
        return cell in getattr(self, "shard_done", set())

    def bot_do(self, step, st):
        import jmcprofile as jp
        v0 = (self.cur or {}).get("vnum", "")
        if v0 in self.SHARD_CELLS and v0 not in getattr(self, "shard_done", set()) \
                and re.search(r"\b(север|юг|восток|запад|вверх|вниз)\b", step):
            if self.shard_wait(v0, st) and getattr(self, "kill_n", 0):
                self.send_raw("взя все все.труп")
                time.sleep(0.3)
                self.send_raw("взя все")
                self.kill_n = 0
        rest_at = BOT_ROUTES.get(st.get("zone", ""), {}).get("rest_at") or ()
        if time.time() >= getattr(self, "bgr_t", 0):     # таблица группы каждые 2.5 с: её видит и окно напарника,
            self.bgr_t = time.time() + 2.5                # поэтому он вовремя снимает слепоту/молчание
            self.send_raw("гр")
        if v0 in rest_at and time.time() >= getattr(self, "rest_done_t", 0) and not getattr(self, "resting", False):
            self.bot_say("перед боссом: отд;расс (прилив сил)")
            self.do_rest(announce=True, minsec=15)
        # портал уже открыт (фигура приняла осколки): осколки не собираем, идём «войти»
        has_portal = any("портал" in (x[0] or "").lower() for x in ((self.room or {}).get("items") or []))
        if has_portal:
            self.shards_given = True
        # осколки проверяем ПЕРЕД тем, как их отдавать (в маршруте это шаг «дать оск фигу»),
        # иначе после сдачи в инвентаре 0 и бот решает, что осколков нет
        if "дать оск" in step.lower() and not getattr(self, "shards_given", False) and self.shards_now() < 4:
            self.shards = self.shards_now()
            self.bot_say("осколков %d из 4 — иду по клеткам осколков" % self.shards)
            for cell in self.SHARD_CELLS:
                if not st.get("run"):
                    break
                if cell in getattr(self, "shard_done", set()):
                    continue                             # осколок отсюда уже взят — туда не ходим
                for _ in range(4):                       # по дороге бой (гоблин-лучник) — добиваем и идём снова
                    if not st.get("run") or self.bot_go_to(cell, st):
                        break
                    self.bot_say("до клетки осколка %s не дошла (бой?) — добиваю и иду снова" % cell)
                    self.clear_room(st)
                    time.sleep(1.0)
                if (self.cur or {}).get("vnum") == cell:
                    self.clear_room(st)
                    self.shard_wait(cell, st, 12)
                self.shards = self.shards_now()
                if self.shards >= 4:
                    break
            if self.shards >= 4 and not self.bot_go_to("504015", st):   # собрали — назад к фигуре, отдаём там
                self.bot_say("осколки собраны, но к фигуре (504015) не дошла — стою")
                st["run"] = False
                st["state"] = "paused"
                self.bot_save()
                return
            if self.shards < 4:
                self.bot_say("осколков %d из 4 — на фигуру рано, стою" % self.shards)
                st["run"] = False
                st["state"] = "paused"
                self.bot_save()
                return
            self.shards_given = False
        if "дать оск" in step.lower():
            self.shards_given = True                      # отдали — больше не пересчитываем на «войти»
        if getattr(self, "kill_n", 0) and re.search(r"\b(север|юг|восток|запад|вверх|вниз)\b", step):
            self.send_raw("взя все все.труп")             # лут перед выходом из клетки
            time.sleep(0.4)
            self.send_raw("взя все")
            self.kill_n = 0
        gave = False
        for part in jp.split_cmds(step):
            vnum = (self.cur or {}).get("vnum", "")
            p = part.strip()
            if not p:
                continue
            if p.startswith(".пауза"):
                try:
                    time.sleep(float(p.split()[1]) / 1000.0)
                except (IndexError, ValueError):
                    pass
                continue
            if p.startswith("#act"):
                # тела #act из маршрута ТОЛСТОГО (ждать/вст/сменить $pWeapon) в клиенте не исполняем:
                # берём оттуда только клетки, пути и .триг (двери, «дать сердце»), бой ведём своим кодом
                continue
            if p.startswith(".триг"):
                rest = p[5:].strip()                     # «.триг откр мраморн.врат» — это команда, а не маркер
                if rest and re.match(r"^(откр|отпер|запер|дать|взя|брос|пну)", rest, re.I):
                    for c in jp.split_cmds(rest):
                        c = c.strip()
                        if c.lower().startswith("откр "):   # заперто: сначала «отпер …», потом «откр …»
                            self.bot_send("отпер " + c[5:])
                        self.bot_send(c)
                continue
            if p.startswith(".") or p.startswith(("#var", "#scr", "#stat", "#group", "#loopback")):
                continue
            if p.startswith("#if"):
                m = re.match(r"#if \{\$MsdpRoomVnum\s*(!=|==)\s*(\d+)\}\s*\{(.*)\}$", p)
                if not m:
                    continue
                op, n, body = m.group(1), m.group(2), m.group(3)
                if (vnum == n) if op == "==" else (vnum != n):
                    for c in jp.split_cmds(body):
                        c = c.strip()
                        if not c:
                            continue
                        vnum = (self.cur or {}).get("vnum", "")
                        if c == "ПоискКлетки":
                            self.bot_go_to(n, st)
                            continue
                        if c.startswith("#scr"):
                            m_ss = re.search(r"seekstep\s*=\s*(\d+)", c)
                            if m_ss:
                                st["jump"] = int(m_ss.group(1))
                            continue
                        if vnum == "504015" and c.lower().startswith("войти") and not gave:
                            self.bot_send("дать все.древ.оско фигу")
                            time.sleep(1.5)
                            gave = True
                        self.bot_send(c)
                continue
            if vnum == "504015" and p.lower().startswith("войти") and not gave:
                self.bot_send("дать все.древ.оско фигу")
                time.sleep(1.5)
                gave = True
            self.bot_send(p)
        moved = bool(re.search(r"\b(север|юг|восток|запад|вверх|вниз|войти|подкр)\b", step))
        self.clear_room(st, moved)

    def bot_send(self, c):
        low = c.strip().lower()
        if low == "перебраться":                        # через трещину идут группой: сначала «гг !перебраться»
            self.send_cmd("гг !перебраться")
            self.send_cmd("перебраться")
            return
        skip = {"реж", "аф", "сис", "сня", "куп", "пну", "пнуть", "mkill", "мkill", "look",
                "заряжай", "ботодеться", "бгр", "стат", "#stat"}
        if low.split(" ")[0] in skip:                   # из маршрута нужен только путь и квестовые действия
            return
        if low.startswith("ждать"):                     # «ждать 40» из маршрута — пауза (в десятых секунды)
            try:
                time.sleep(min(5.0, float(low.split()[1]) / 10.0))
            except (IndexError, ValueError):
                pass
            return
        if low.startswith("подкр "):                    # «подкр север» — это подкрасться+идти; идём просто на север
            c = c.strip()[6:].strip()
            low = c.lower()
        if WALK_RE.match(low):                          # «2ws3w» — спидволк: одной пачкой через «;»
            dirs = [DIRW.get(d, d) for d in expand_walk(low)]
            self.send_raw(";".join(dirs))
            return
        if low == "бгр":
            c = "пгр боле здоро ряд пози холд молч слеп яд ук.ду"
        elif low == "заряжай":
            c = "клич копье древней династии"
        self.send_cmd(c)

    def bot_go_to(self, n, st):
        if (self.cur or {}).get("vnum") == n:
            return True
        path = find_path((self.cur or {}).get("vnum", ""), n)
        if not path and (self.cur or {}).get("area", "") not in ZONE_AREAS:
            # выбросило из зоны (реж трус / рекол / смерть): лечим хиты, возвращаемся к входу, идём дальше
            self.bot_say("не в зоне (%s) — возвращаюсь к входу и продолжу" % (self.cur or {}).get("name"))
            t_hp = time.time()
            while (self.st or {}).get("hp", 0) < (self.st or {}).get("hpm", 1) * 0.7 \
                    and time.time() - t_hp < 45 and st.get("run"):
                time.sleep(2.0)                            # хиты лечит перевязка (Зорон), не отдых
            if self.bot_prelude(st):
                path = find_path((self.cur or {}).get("vnum", ""), n)
        if not path:
            self.bot_say("нет пути %s → %s, стоп" % ((self.cur or {}).get("vnum"), n))
            st["run"] = False
            st["state"] = "stopped"
            self.bot_save()
            return False
        dirs = [DIRW.get(d, d) for d in path]
        if (self.cur or {}).get("area", "") in ZONE_AREAS:   # в зоне спидволк не работает (агро) — идём по клетке
            for d in dirs:
                self.send_raw(d)
                time.sleep(0.45)
        else:
            self.send_raw(";".join(dirs))                    # вне зоны — пачкой
        end = time.time() + 10
        while time.time() < end and (self.cur or {}).get("vnum") != n and st.get("run"):
            time.sleep(0.1)
        return (self.cur or {}).get("vnum") == n

    @staticmethod
    def bot_walk(dirs):
        m = {"N": "n", "S": "s", "E": "e", "W": "w", "U": "u", "D": "d"}
        out, prev, cnt = [], "", 0
        for d in dirs:
            ch = m.get(d)
            if not ch:
                continue
            if ch == prev:
                cnt += 1
            else:
                if prev:
                    out.append((str(cnt) if cnt > 1 else "") + prev)
                prev, cnt = ch, 1
        if prev:
            out.append((str(cnt) if cnt > 1 else "") + prev)
        return "".join(out)

    def rescue_set(self, r):
        """Включить/выключить автореск; список номеров запоминается в реск_<имя>.txt и поднимается после перезапуска клиента."""
        self.rescue = r
        try:
            with open(os.path.join(HERE, f"реск_{NAME}.txt"), "w", encoding="utf-8") as f:
                f.write(r)
        except OSError:
            pass
        self.chek_say("автореск: " + (f"спас {r}" if r else "выключен"))

    def rescue_round(self):
        """Раунд автореска: спас <номера>; нет ни одной строки про спасение -> рескать некого -> пом."""
        # Игра выполняет команды по очереди, и «молиться» во время проверки встаёт в хвост очереди. Поэтому в игре всегда
        # не больше одной нашей команды: следующую шлём только когда пришёл ответ на предыдущую (при задержке — пропускаем раунд).
        done = re.compile(r"Но никто не сражается|^(Вы|%s)\b.*спас|Вы не можете|Вы не видите здесь|Вы уже" % NAME, re.I)
        done_any = re.compile(r"^Вы |Кому именно|Но никто|не можете", re.I)
        def cmd(c, pat=done, wait=4.0):
            q = self.res_q = queue.Queue()
            self.send_raw(c)
            end, got = time.time() + wait, None
            while time.time() < end and got is None:
                try:
                    l = q.get(timeout=0.2)
                    got = l if pat.search(l) else None
                except queue.Empty:
                    pass
            self.res_q = None
            return got

        cmd("спас " + self.rescue)

    def rescue_tick(self, fight):
        """Автореск только в бою, в начале раунда: первое боевое приглашение, пришедшее через >= 0.8 раунда после
        прошлого «спас» (приглашения от ответов на наши же команды внутри раунда пропускаем). Вне боя не шлём ничего."""
        if not (getattr(self, "rescue", "") and fight) or getattr(self, "res_busy", False) \
                or time.time() - getattr(self, "res_t", 0) < ROUND * 0.8:
            return
        self.res_t, self.res_busy = time.time(), True
        def run():
            try:
                self.rescue_round()
            finally:
                self.res_busy = False
        threading.Thread(target=run, daemon=True).start()

    CHEK_BAD = re.compile(r"^(НЕТ|ЛИШНЕЕ|НОВОЕ|НАДЕТО|сбой|-сет не выполнен|нет запомненной)|^\S+: (НЕТ|ЛИШНЕЕ|НАДЕТО|нет сохранённой)|МАЛО|не прочитан")

    def chek_say(self, s):
        if self.CHEK_BAD.search(s):
            self.chek_bad = getattr(self, "chek_bad", 0) + 1
        self.emit("sys", "ЧЕК: " + s)

    def chek_cmd(self, cmd, until=None, quiet=0.8):
        """Послать команду и собрать строки ответа до until(строка) или до паузы quiet секунд."""
        q = self.chek_q = queue.Queue()
        self.send_raw(cmd)
        out = []
        while True:
            try:
                ln = q.get(timeout=quiet)
            except queue.Empty:
                break
            out.append(ln)
            if until and until(ln):
                break
        self.chek_q = None
        return out

    def chek_read_eq(self):
        rx = re.compile(r"^\s*<([^>]+)>\s+(.+?)(?:\s*\[[^\]]*\])?(?:\s*\.\.\..*)?\s*$")
        lines = self.chek_cmd("экип")
        self.equip_cond = equip_items(lines)             # слот/вещь/состояние — из «экип», состояние в [..]
        self.equip_t = time.time()
        return ["<" + m.group(1).strip() + "> " + m.group(2).strip() for m in map(rx.match, lines) if m]

    def equip_state(self):
        """Надетое с состоянием: [(слот, вещь, состояние)] — из «экип» (состояние в скобках)."""
        if getattr(self, "chek_q", None):
            return []
        return equip_items(self.chek_cmd("экип"))

    def equip_bad(self):
        """Вещи, которые пора чинить: состояние «плохое», «очень плохое» или «сломано»."""
        rows = getattr(self, "equip_cond", None)
        if not rows or time.time() - getattr(self, "equip_t", 0) > 30:
            rows = self.equip_state()
        return [(s, n, c) for s, n, c in rows if "плохое" in c.lower() or "слом" in c.lower()]

    def state_report(self):
        """Состояние экипировки в окно «Проверки» (из «экип», без осмотров)."""
        def go():
            rows = self.equip_state()
            bad = [(s, n, c) for s, n, c in rows if "плохое" in c.lower() or "слом" in c.lower()]
            self.chek_say("экипировка: вещей %d, чинить %d" % (len(rows), len(bad)))
            for s, n, c in bad:
                self.chek_say("ЧИНИТЬ: <%s> %s — %s" % (s, n, c))
            if rows and not bad:
                self.chek_say("состояние: всё в порядке, чинить нечего")
        threading.Thread(target=go, daemon=True).start()

    def chek_diff(self, saved, rows):
        # парные вещи (запястья, пальцы, руки) надеваются на любую сторону: «левой/правой» в слоте при сверке не считаем
        # «#» — пометка поломки (чинится в ремонте), а не часть вещи: «ботфорты стража #» = «ботфорты стража»
        norm = lambda r: re.sub(r"\s+#(?=\s|$)", "", re.sub(r"^<[^>]*>", lambda m: re.sub(r"\b(лев|прав)\w*\s*", "", m.group(0)), r)).strip()
        miss, extra = list(saved), list(rows)
        for r in saved:
            hit = next((x for x in extra if norm(x) == norm(r)), None)
            if hit is not None:
                extra.remove(hit)
                miss.remove(r)
        return miss, extra

    def chek_saved(self):
        try:
            with open(os.path.join(HERE, f"экип_{NAME}.txt"), encoding="utf-8", errors="replace") as f:
                return [x.strip() for x in f if x.strip()]
        except OSError:
            return None

    def chek_stuff(self):
        rows = self.chek_read_eq()
        if not rows:
            return self.chek_say("экипировка не прочитана (ничего не надето?) — запомненное не трогаю")
        for s, n, c in self.equip_bad():
            self.chek_say("ЧИНИТЬ: <%s> %s — %s" % (s, n, c))   # состояние из «экип»: плохое/очень плохое/сломано
        want = self.CHEK_EXPECT.get(NAME.lower())
        if want and len(rows) < want:
            self.chek_say(f"НАДЕТО {len(rows)} ИЗ {want}")
        saved = self.chek_saved()
        if saved is not None:
            miss, extra = self.chek_diff(saved, rows)
            for r in miss:
                self.chek_say("НЕТ: " + r)
            for r in extra:
                self.chek_say("НОВОЕ: " + r)
            if not miss and not extra:
                self.chek_say(f"экипировка совпала с запомненной ({len(rows)})")
        with open(os.path.join(HERE, f"экип_{NAME}.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(rows) + "\n")
        self.chek_say(f"экипировка запомнена: {len(rows)} вещей (экип_{NAME}.txt)")
        self.chek_slot18(rows)

    def chek_slot18(self, rows):
        """Переменная Слот18 — слово-название вещи из 18-й строки экипа (для «сня $Слот18»)."""
        if len(rows) < 18 or not self.profile:
            return
        name = re.sub(r"^<[^>]*>\s*", "", rows[17])
        words = re.findall(r"[А-Яа-яЁёA-Za-z0-9-]+", name)
        if words:
            self.profile.vars["Слот18"] = ".".join(words).lower()          # название целиком, слова через точки
            self.chek_say(f"Слот18 = {self.profile.vars['Слот18']}")

    def chek_kolby(self):
        """Количество расходников — по инвентарю (`инв`: «название [N]»), без осмотра зарядов."""
        have, on = {}, False
        for l in self.chek_cmd("инв", quiet=1.2):
            if "Вы несете" in l:
                on = True
            elif on and (m := re.match(r"^\s+(.+?)(?:\s*\[(\d+)\])?\s*$", l)):
                words = re.findall(r"[а-яё]+", m.group(1).lower())
                for key, _, _ in self.CHEK_ITEMS:
                    if any(w.startswith(key) for w in words):
                        have[key] = have.get(key, 0) + int(m.group(2) or 1)
        if not on:
            self.chek_say("инвентарь не прочитан (команда «инв»)")
            return {}
        for key, need, word in self.CHEK_ITEMS:
            total = have.get(key, 0)
            self.chek_say(f"{key}: {total} (нужно {need})" + (f"   МАЛО {word}" if total < need else ""))
        return have

    def chek_unset(self):
        dept = self.profile.vars.get("СетОтдел")
        if not dept:
            return self.chek_say("не задан отдел сета: #variable {СетОтдел} {барб2}")
        saved = self.chek_saved()
        n = len(saved or ()) or self.CHEK_EXPECT.get(NAME.lower(), 0)
        sdai = self.profile.expand("сдай") if "сдай" in self.profile.aliases else []
        for command in sdai:
            self.send_raw(command)
        self.send_raw("сня все")
        if n:
            self.send_raw(f"кс :{dept} все{n}")
        self.profile.vars["Сет"] = "0"
        self.chek_say(f"-сет: снял, {n} вещей в :{dept}" if n else "-сет: отправил «сня все»")

    def at_storage(self):
        """Проверки группы — только на клетке со складом («Склад»): «груп сортв» в зоне их не запускает."""
        c = self.cur or {}
        name, zone = c.get("name", "").strip().lower(), c.get("area", "").lower()
        # «Склад» есть в Эрдере, Галене, Ривенделле, Элендоре, Геоланте…; в Артуанели, лагере гоблинов и Шиаре названия клеток
        # складов не видели — берём любую клетку со словом «склад» в этих зонах
        return name == "склад" or ("склад" in name and any(z in zone for z in ("артуанел", "гоблин", "шиар")))

    def chek_group_names(self):
        """Группа по таблице «гр»: имена игроков без меня (питомцы — со строчной буквы — не осматриваем)."""
        self.group = None
        self.send_raw("гр")
        time.sleep(1.5)
        names = [re.sub(r"^\d+\s+", "", m["name"]).strip() for m in (self.group or {}).get("members", [])]
        return [n for n in names if n[:1].isupper() and not NAME.lower().startswith(n.lower()[:4])]

    def chek_look(self, nm):
        return [m.group(0).strip() for m in (re.match(r"^\s*<[^>]+>.*$", l) for l in self.chek_cmd(f"осм {nm}")) if m]

    def chek_group_ref(self, nm):
        try:
            # errors="replace": файл могли писать два окна сразу (Тадия и Зорон) — битый байт не должен ронять проверку
            with open(os.path.join(HERE, f"экип_гр_{nm.lower()}.txt"), encoding="utf-8", errors="replace") as f:
                return [x.strip() for x in f if x.strip()]
        except OSError:
            return None

    def chek_group(self, wait=0):
        """Проверка стафа группы (как «!чекстаф» у других лидеров): осмотреть каждого, сказать в группу, каких слотов не хватает,
        запомнить надетое (экип_гр_<имя>.txt). wait — подождать, пока оденутся («гг !+сет»)."""
        from collections import Counter
        if not self.at_storage():
            c = self.cur or {}
            return self.chek_say(f"проверка стафа группы — только на складе, пропущена (клетка «{c.get('name', '?')}», зона «{c.get('area', '?')}»)")
        time.sleep(wait)
        names = self.chek_group_names()
        if not names:
            return self.chek_say("в группе никого, кроме меня" if self.group else "группа не прочитана (команда «гр»)")
        self.send_raw("гг Запускаю проверку стафа")
        slots = lambda rows: Counter(re.match(r"<([^>]+)>", r).group(1) for r in rows)
        own = self.chek_saved() or []
        for nm in names:
            rows = self.chek_look(nm)
            ref = self.chek_group_ref(nm)
            want = self.CHEK_EXPECT.get(nm.lower())
            base = ref or (own if want and len(own) == want else None)     # образец: прошлый осмотр, иначе мой комплект при том же числе вещей
            miss = (slots(base) - slots(rows)) if base else Counter()
            if not rows:
                self.chek_say(f"{nm}: ничего не видно")
                continue
            for sl, c in miss.items():                  # по строке на слот, как у остальных лидеров: «Съезо: <используется как обувь>»
                for _ in range(c):
                    self.send_raw(f"гг {nm}: <{sl}>")
                    self.chek_say(f"{nm}: НЕТ <{sl}>")
            if not miss and want and len(rows) < want:
                self.send_raw(f"гг {nm}: надето {len(rows)} из {want}")
                self.chek_say(f"{nm}: НАДЕТО {len(rows)} ИЗ {want}")
            elif not miss:
                self.chek_say(f"{nm}: надето {len(rows)}, всё на месте")
            if not miss or ref is None:                 # образец обновляем только полным комплектом
                p = os.path.join(HERE, f"экип_гр_{nm.lower()}.txt")
                tmp = p + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    f.write("\n".join(rows) + "\n")
                os.replace(tmp, p)                      # атомарно: два окна (Тадия и Зорон) не перемешают байты
        self.send_raw("гг Проверка стафа закончена")

    def chek_worker(self):
        while True:
            what = self.chek_jobs.get()
            try:
                self.chek(what)
            except Exception as e:
                self.chek_say(f"сбой: {type(e).__name__}: {e}")      # без repr: байты в окно не сыплем

    def chek(self, what):
        if what in ("сетгр", "стафгр") and not CHEK_GROUP:
            return
        self.chek_bad = 0
        try:
            if what == "проверка":
                time.sleep(3)                          # после одевания дать вещам надеться
            if what in ("чс", "проверка"):
                self.chek_stuff()
            if what in ("чколб", "проверка"):
                self.chek_kolby()
            if what == "-сет":
                self.chek_unset()
            if what in ("сетгр", "стафгр"):
                self.chek_group(8 if what == "сетгр" else 0)
            self.chek_say(f"ИТОГ: проблем {self.chek_bad}" if self.chek_bad else "ИТОГ: всё в порядке")
        finally:
            self.chek_q = None

    def sync_vars(self):
        v = self.profile.vars
        if self.st.get("level"):
            v["MyLVL"] = str(self.st["level"])
        if self.cur:
            v["MsdpRoomVnum"], v["MsdpRoomName"], v["MsdpRoomArea"] = self.cur["vnum"], self.cur["name"], self.cur["area"]
        if self.st.get("hp") is not None:
            v["MsdpHealth"], v["MsdpHealthMax"] = str(self.st["hp"]), str(self.st.get("hpm", ""))

    def run_triggers(self, plain):
        if self.AREA_XP_REQUEST.fullmatch(plain.strip()) or self.AREA_XP_FINISH.fullmatch(plain.strip()):
            return                                       # команды счётчика обрабатываются отдельно от ФК
        if not self.profile or not self.profile.enabled or self.state != "game":
            return
        if re.search(r"парол|Enter Charset", plain, re.I):      # вход делает сервер сам; пароль — только человек
            return
        self.sync_vars()
        cmds, fired = self.profile.triggers(plain)
        if not cmds:
            return
        now = time.time()
        # команда лидера в чате («Съезо сказал вам: "!очистить"») петлю не даёт — в лавину не считаем
        chat = re.search(r'сказал\S* (?:вам|группе): "!', plain)
        self.trig_times = [t for t in getattr(self, "trig_times", []) if now - t < 10] + ([] if chat else [now] * len(cmds))
        if len(self.trig_times) > 40:
            self.profile.enabled = False
            try:    # что именно вызвало лавину — в файл, чтобы разобрать
                with open(os.path.join(HERE, f"обрывы_{NAME}.log"), "a", encoding="utf-8") as f:
                    f.write(f"{time.strftime('%d.%m %H:%M:%S')} триггеры выключены (>40 команд за 10 с): {plain[:80]!r} -> {cmds[:5]}\n")
            except Exception:
                pass
            self.emit("trigs", False)
            self.emit("alert", "Триггеры выключены: больше 40 команд за 10 с (зацикливание?)")
            return
        self.emit("sys", "⚡ " + "; ".join(cmds)[:200])
        partner = {"тадия": "зорон", "зорон": "тадия"}.get((NAME or "").lower())
        flask_request = partner and re.fullmatch(
            rf'{partner} сказал\S* вам: "!осуш фляг\.раз"', plain.strip(), re.I
        )
        for c in cmds:
            if flask_request and c.strip().lower() == "осуш фляг.раз":
                self.start_self_debuff("Забв")
            else:
                self.send_cmd(c)

    def log_trace(self):
        import traceback
        try:
            with open(os.path.join(HERE, f"ошибки_{NAME}.log"), "a", encoding="utf-8") as f:
                f.write(time.strftime("%d.%m %H:%M:%S") + chr(10) + traceback.format_exc() + chr(10))
        except Exception:
            pass

    def safe_text(self, s):
        try:
            self.text(s)
        except Exception:
            self.log_trace()

    def reader(self):
        mode, verb, sb = 0, 0, bytearray()
        try:
            while True:
                d = self.sock.recv(8192)
                if not d:
                    break
                out = bytearray()
                for b in d:
                    if mode == 0:
                        if b == IAC:
                            mode = 1
                        else:
                            out.append(b)
                    elif mode == 1:
                        if b == IAC:
                            out.append(255); mode = 0
                        elif b in (DO, DONT, WILL, WONT):
                            verb = b; mode = 2
                        elif b == SB:
                            sb = bytearray(); mode = 3
                        else:
                            mode = 0
                    elif mode == 2:
                        self.negotiate(verb, b); mode = 0
                    elif mode == 3:
                        if b == IAC:
                            mode = 4
                        else:
                            sb.append(b)
                    elif mode == 4:
                        if b == SE:
                            if out:
                                self.safe_text(bytes(out).decode(ENC, "replace")); out = bytearray()
                            if sb and sb[0] == MSDP:
                                try:
                                    self.on_msdp(bytes(sb[1:]))
                                except Exception as e:
                                    print("msdp:", e)
                            mode = 0
                        else:
                            if b == IAC:
                                sb.append(255)
                            mode = 3
                if out:
                    self.safe_text(bytes(out).decode(ENC, "replace"))
        except OSError as e:
            why = f"сбой сокета: {e!r}"
        else:
            why = "сервер игры закрыл соединение (EOF)"
        try:    # причина обрыва — в отдельный файл, чтобы потом разбирать
            with open(os.path.join(HERE, f"обрывы_{NAME}.log"), "a", encoding="utf-8") as f:
                f.write(f"{time.strftime('%d.%m %H:%M:%S')} {why}; жила {int(time.time() - getattr(self, 't_conn', time.time()))} с, state={self.state}\n")
        except Exception:
            pass
        was_game = self.state == "game"
        self.connected = False
        self.state = "off"
        with self.debuff_lock:
            self.debuff_active.clear()
            self.debuff_cleared.clear()
            self.debuff_confirmed.clear()
            self.self_morph_duration = None
        self.emit("sys", "Соединение закрыто.")
        self.emit("status", "off")
        if not getattr(self, "user_closed", False) and was_game:     # обрыв связи -> переподключиться самому (до пароля)
            self.emit("alert", f"{NAME}: связь оборвалась, переподключаюсь через 1 с")
            threading.Timer(1, self.connect).start()

    def negotiate(self, verb, opt):
        if opt == MSDP and verb == WILL:
            if not self.msdp_on:
                self.request_msdp()
            return
        reply = DONT if verb == WILL else WONT if verb == DO else None
        if reply is not None:
            self.raw(bytes([IAC, reply, opt]))


MUD = Mud()


# ======================= HTTP =======================
WINDOW_SETTINGS_LOCK = threading.Lock()
WINDOW_SETTINGS_KEYS = {"layout", "nav_labels", "grauto", "hidemap", "chgame", "window", "setup"}


def window_settings_path(name=None):
    return os.path.join(HERE, f"окна_{NAME if name is None else name}.json")


def window_settings():
    if not NAME:
        return {}
    try:
        with open(window_settings_path(), encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _send(self, code, body, ctype="text/plain; charset=utf-8"):
        b = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        if self.path.startswith("/api/state"):          # окно второго персонажа читает точные хп
            self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(b)

    def _json(self, obj):
        self._send(200, json.dumps(obj, ensure_ascii=False), "application/json; charset=utf-8")

    def do_GET(self):
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path in ("/", "/index.html"):
                with open(os.path.join(HERE, "index.html"), "rb") as f:
                    page = f.read()
                settings = json.dumps({"profile": NAME, "values": window_settings()}, ensure_ascii=True)
                settings = settings.replace("<", r"\u003c")
                page = page.replace(b"/* WINDOW_SETTINGS */ null", settings.encode("ascii"), 1)
                self._send(200, page, "text/html; charset=utf-8")
            elif u.path == "/events":
                self.events()
            elif u.path == "/log":
                n = int(q.get("from", 0))
                self._json({"next": len(MUD.lines), "lines": MUD.lines[n:], "partial": MUD.partial, "state": MUD.state})
            elif u.path == "/api/state":
                self._json(MUD.snapshot())
            elif u.path == "/api/hiz":                      # сообщение Хизмедара: гонг, не чаще раза в минуту
                if time.time() - MUD.hiz_t > 60:
                    MUD.hiz_t = time.time()
                    play(SOUND_HIZ)
                self._send(200, "ok")
            elif u.path == "/api/update":
                self._json(check_client_update())
            elif u.path == "/api/info":
                self._json({"installId": INSTALL_ID, "name": NAME, "port": WEB_PORT, "autolook": MUD.autolook, "hidemap": MUD.hide_map, "app": APP_NAME, "version": VERSION, "windows": len(MUD.subs),
                            "connected": MUD.connected, "state": MUD.state, "accountReady": bool(USER and PW),
                            "necro": MUD.is_necro(),
                            "paladinName": (MUD.profile.vars.get("ПаладинИмя") if MUD.profile else None)})
            elif u.path == "/api/profiles":
                self._json({"current": NAME, "list": profiles_list()})
            elif u.path == "/api/gags":
                self._json(gag_list())
            elif u.path == "/api/profile":
                self._json(MUD.profile.summary() if MUD.profile else {})
            elif u.path == "/api/alias-buttons":
                self._json({"profile": NAME, **load_alias_buttons(NAME)})
            elif u.path == "/api/frag":
                self._json(frag_settings(MUD.profile) if MUD.profile else {"profile": NAME or None})
            elif u.path == "/api/kit":
                self._json(kit_public(MUD.profile) if MUD.profile else {"profile": NAME or None})
            elif u.path == "/api/necro":
                self._json(MUD.necro_public() if (MUD.profile and MUD.is_necro())
                           else {"ok": False, "necro": False, "error": "Этот профиль не некромант."})
            elif u.path == "/api/triggers":
                if MUD.profile and "on" in q:      # без on — только прочитать (раньше выключало триггеры)
                    MUD.profile.enabled = q.get("on") == "1"
                    MUD.emit("trigs", MUD.profile.enabled)
                self._json({"enabled": bool(MUD.profile and MUD.profile.enabled)})
            elif u.path == "/api/quit":                    # закрыть сервер, у которого нет окна (вызывает другое окно при выборе профиля)
                if MUD.subs:
                    self._json({"ok": False})
                else:
                    self._json({"ok": True})
                    MUD.disconnect()
                    threading.Timer(0.5, lambda: os._exit(0)).start()
            elif u.path == "/api/hidemap":
                if "on" in q:                              # без параметра — только прочитать, не меняя
                    was = MUD.hide_map
                    MUD.hide_map = q.get("on") == "1"
                    if was != MUD.hide_map:
                        MUD.emit("sys", "карта «реж карт»: " + ("не в игре (в миникарте)" if MUD.hide_map else "показывается в окне игры"))
                self._json({"hidemap": MUD.hide_map})
            elif u.path == "/api/autolook":
                MUD.autolook = q.get("on") == "1"
                MUD.emit("autolook", MUD.autolook)
                self._json({"autolook": MUD.autolook})
            elif u.path == "/api/zones":
                cnt = defaultdict(int)
                for r in load_world().values():
                    cnt[r[0]] += 1
                c = db()
                mobs = {r[0]: r[1] for r in c.execute("select zone,count(*) from mob_cards group by zone")}
                c.close()
                self._json([{"zone": z, "rooms": n, "mobs": mobs.get(z, 0)} for z, n in sorted(cnt.items(), key=lambda x: str(x[0]))])
            elif u.path == "/api/zone":
                self._json(layout(q["name"]))
            elif u.path == "/api/mobs":
                c = db()
                rows = c.execute("""select m.name,m.level,m.prof,m.hp,m.skills,
                    (select round(avg(exp)) from mob_kills k where k.zone=m.zone and k.name=m.name) as exp,
                    (select count(*) from mob_kills k where k.zone=m.zone and k.name=m.name) as kills
                    from mob_cards m where m.zone=? order by m.level,m.name""", (q["zone"],)).fetchall()
                c.close()
                self._json([dict(r) for r in rows])
            elif u.path == "/api/walks":
                c = db()
                rows = [dict(r) for r in c.execute("select name,path,end_vnum,note from speedwalks order by name")
                        if not r["name"].lstrip("﻿").startswith("#")]
                c.close()
                self._json(rows)
            elif u.path in ("/api/path", "/api/route"):
                route = plan_route(q.get("a", ""), q.get("b", ""))
                if route is None:
                    self._json({"route": None, "path": None, "words": None, "steps": 0})
                else:
                    pure = all(s.get("kind") == "move" for s in route)
                    path = [s.get("dir") for s in route] if pure else [s.get("dir") or s.get("cmd") for s in route]
                    words = [s.get("cmd") for s in route]
                    self._json({"route": route, "path": path, "words": words, "steps": len(route)})
            elif u.path == "/api/run":
                self._json(MUD.map_run_status())
            else:
                self._send(404, "нет")
        except Exception as e:
            self._send(500, f"ошибка: {e!r}")

    def events(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        q = queue.Queue()
        MUD.subs.append(q)
        try:
            self.wfile.write(b"data: " + json.dumps({"t": "init", "d": MUD.snapshot()}, ensure_ascii=False).encode("utf-8") + b"\n\n")
            self.wfile.flush()
            while True:
                try:
                    msg = q.get(timeout=15)
                    self.wfile.write(b"data: " + msg.encode("utf-8") + b"\n\n")
                except queue.Empty:
                    self.wfile.write(b": ping\n\n")
                self.wfile.flush()
        except OSError:
            pass
        finally:
            MUD.subs.remove(q)

    def do_POST(self):
        ln = int(self.headers.get("Content-Length", 0))
        raw = self.rfile.read(ln)
        body = raw.decode("utf-8", errors="replace")
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        self.path = u.path
        try:
            if self.path == "/grshow":
                MUD.grp_show = time.time() + 2.5; self._send(200, "ok")
            elif self.path == "/send":
                MUD.send_user(body); self._send(200, "ok")
            elif self.path == "/password":
                MUD.send_password(body, save=q.get("save") == "1"); self._send(200, "ok")
            elif self.path == "/api/window-settings":
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                if not NAME or self.headers.get("Origin") not in origins or ln > 16000:
                    self._send(403, "Только из открытого профиля")
                    return
                data = json.loads(body)
                if data.get("profile") != NAME:
                    self._send(409, "Профиль сменился")
                    return
                changes = {key: value for key, value in data["values"].items()
                           if key in WINDOW_SETTINGS_KEYS and isinstance(value, str)}
                with WINDOW_SETTINGS_LOCK:
                    settings = window_settings()
                    settings.update(changes)
                    dest = window_settings_path()
                    with open(dest + ".tmp", "w", encoding="utf-8") as f:
                        json.dump(settings, f, ensure_ascii=False, indent=2)
                    os.replace(dest + ".tmp", dest)
                self._json({"ok": True})
            elif self.path in ("/api/alias-buttons", "/api/alias-buttons/run"):
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                if (self.headers.get_content_type() != "application/json"
                        or self.headers.get("Origin") not in origins):
                    self._send(403, "Только из открытого клиента")
                else:
                    self._json(update_alias_buttons(json.loads(body), run=self.path.endswith("/run")))
            elif self.path in ("/api/frag", "/api/frag/preview", "/api/kit", "/api/kit/preview"):
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                origin = self.headers.get("Origin")
                if self.headers.get_content_type() != "application/json" or (origin and origin not in origins):
                    self._send(403, "Только из открытого клиента")
                else:
                    data = json.loads(body)
                    if self.path == "/api/frag":
                        self._json(configure_frag(data))
                    elif self.path == "/api/frag/preview":
                        self._json(preview_frag(data))
                    elif self.path == "/api/kit":
                        self._json(configure_kit(data))
                    else:
                        self._json(preview_kit(data))
            elif self.path in ("/api/necro", "/api/necro/say"):
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                origin = self.headers.get("Origin")
                if self.headers.get_content_type() != "application/json" or (origin and origin not in origins):
                    self._send(403, "Только из открытого клиента")
                elif not MUD.profile or not MUD.is_necro():
                    self._json({"ok": False, "necro": False, "error": "Этот профиль не некромант."})
                elif self.path == "/api/necro/say":
                    if not MUD.connected or MUD.state != "game":
                        self._json({"ok": False, "error": "Нет подключения к игре."})
                    else:
                        MUD.necro_say_info()
                        self._json({"ok": True})
                else:
                    try:
                        data = json.loads(body or "{}")
                    except ValueError:
                        data = {}
                    rotation = data.get("rotation") if isinstance(data, dict) else None
                    announce = data.get("announce") if isinstance(data, dict) else None
                    if (rotation is not None or announce is not None) and not MUD.necro_configure(
                            rotation=rotation, announce=announce):
                        self._json({"ok": False, "error": "Неверная ротация или не удалось сохранить."})
                    else:
                        self._json(MUD.necro_public())
            elif self.path == "/api/setup/send":
                if not MUD.connected or MUD.state != "game":
                    self._json({"ok": False, "error": "Нет подключения к игре."})
                else:
                    lines = [ln for ln in body.split("\n") if ln.strip()]
                    if len(lines) > 80:
                        self._json({"ok": False, "error": "Слишком много команд."})
                    else:
                        for line in lines:
                            MUD.emit("echo", line)
                            MUD.send_raw(line)
                        self._json({"ok": True, "sent": len(lines)})
            elif self.path == "/api/setup/columns/request":
                if not MUD.connected or MUD.state != "game":
                    self._json({"ok": False, "error": "Нет подключения к игре."})
                elif MUD.column_catalog is not None and q.get("force") != "1":
                    self._json({"ok": True, "columns": MUD.column_catalog})
                else:
                    MUD.cols_quiet = True
                    MUD.fl_cols = False
                    MUD.cols_active = False
                    MUD.cols_capture = None
                    MUD.send_raw("столбцы список")
                    threading.Timer(2.0, MUD.columns_idle_finish).start()
                    threading.Timer(15.0, MUD.columns_timeout).start()
                    self._json({"ok": True, "pending": True})
            elif self.path == "/api/account":
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                if (self.headers.get_content_type() != "application/json"
                        or self.headers.get("Origin") not in origins):
                    self._send(403, "Только из открытого клиента")
                else:
                    self._json(configure_account(json.loads(body)))
            elif self.path == "/api/newprofile":
                self._json(create_profile(q.get("name", ""), q.get("mode", "clean"), raw))
            elif self.path == "/connect":
                MUD.connect(); self._send(200, "ok")
            elif self.path == "/disconnect":
                MUD.disconnect(); self._send(200, "ok")
            elif self.path == "/api/update":
                origins = {f"http://{host}:{WEB_PORT}" for host in ("localhost", "127.0.0.1")}
                if (self.headers.get_content_type() != "application/json"
                        or self.headers.get("Origin") not in origins):
                    self._send(403, "Только из открытого клиента")
                else:
                    updated = install_client_update(json.loads(body).get("version"))
                    if updated["ok"]:
                        try:
                            restart_self(reconnect=MUD.connected)
                        except OSError:
                            UPDATE_LOCK.release()
                            updated["restartRequired"] = True
                    self._json(updated)
            elif self.path == "/api/restart":
                self._json({"ok": True})
                restart_self()
            elif self.path == "/api/pick":
                self._json(pick_profile(json.loads(body).get("name", "")))
            elif self.path in ("/api/run", "/api/stop"):
                try:
                    data = json.loads(body) if body.strip() else {}
                except Exception:
                    data = {}
                if self.path == "/api/stop" or data.get("stop"):
                    self._json(MUD.stop_map_run(data.get("reason") or "остановлен вручную"))
                else:
                    dest = data.get("dest") or data.get("to") or data.get("vnum") or q.get("dest", "")
                    self._json(MUD.start_map_run(dest))
            elif self.path == "/api/flag":
                d = json.loads(body)
                c = db()
                c.execute("CREATE TABLE IF NOT EXISTS room_flags (vnum TEXT, flag TEXT, PRIMARY KEY (vnum, flag))")
                if d.get("on", True):
                    c.execute("INSERT OR IGNORE INTO room_flags VALUES (?,?)", (str(d["vnum"]), d.get("flag", "hidden")))
                else:
                    c.execute("DELETE FROM room_flags WHERE vnum=? AND flag=?", (str(d["vnum"]), d.get("flag", "hidden")))
                c.commit(); c.close()
                self._json({"ok": True})
            elif self.path == "/api/profile":
                d = json.loads(body)
                MUD.profile.save_line(d.get("i"), d.get("line", ""))
                self._json(MUD.profile.summary())
            elif self.path == "/api/room_note":
                self._json(room_note(json.loads(body)))
            else:
                self._send(404, "нет")
        except Exception as e:
            self._send(500, f"ошибка: {e!r}")


def room_note(d):
    """Заметка к клетке/группе клеток: {"vnum"|"vnums", "text"} — добавить; {"del": id} — удалить."""
    c = db()
    ensure_notes(c)
    vn = [str(v) for v in (d.get("vnums") or ([d["vnum"]] if d.get("vnum") else []))]
    if d.get("del"):
        row = c.execute("select vnum,grp from room_notes where id=?", (int(d["del"]),)).fetchone()
        if row:
            vn = vn or [row["vnum"]]
            if row["grp"]:
                c.execute("DELETE FROM room_notes WHERE grp=?", (row["grp"],))
            else:
                c.execute("DELETE FROM room_notes WHERE id=?", (int(d["del"]),))
    elif d.get("text", "").strip() and vn:
        t = d["text"].strip()
        grp = ("g" + time.strftime("%y%m%d%H%M%S") + str(abs(hash(t)) % 1000)) if len(vn) > 1 else None
        ts = time.strftime("%d.%m.%Y %H:%M")
        for v in vn:
            c.execute("INSERT INTO room_notes (vnum,text,ts,grp) VALUES (?,?,?,?)", (v, t, ts, grp))
    c.commit()
    w = load_world()
    z = w.get(vn[0], [None])[0] if vn else None
    vset = {v for v, r in w.items() if r[0] == z} if z else set()
    out = notes_map(c, vset)
    c.close()
    return out


def check_client_update():
    from обновить import latest_update
    try:
        status = latest_update(VERSION)
        return {"ok": True, **{key: value for key, value in status.items() if key != "digest"}}
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {"ok": False, "error": f"Не удалось проверить обновления: {exc}"}


def require_other_clients_closed():
    import urllib.request
    for port in range(8765, 8775):
        if port == WEB_PORT:
            continue
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/info", timeout=0.4) as response:
                info = json.load(response)
        except (OSError, ValueError):
            continue
        if info.get("app") == APP_NAME and info.get("installId") in (None, INSTALL_ID):
            raise ValueError("Закройте другие окна этого клиента, дождитесь их завершения и повторите обновление.")


def install_client_update(expected):
    from pathlib import Path
    from zipfile import BadZipFile
    from обновить import apply_release, latest_update
    if not UPDATE_LOCK.acquire(blocking=False):
        return {"ok": False, "error": "Обновление уже выполняется."}
    try:
        require_other_clients_closed()
        release = latest_update(VERSION)
        if not release["available"] or release["version"] != expected:
            raise ValueError("Предложенная версия изменилась. Проверьте обновления ещё раз.")
        version = apply_release(Path(HERE), release, require_other_clients_closed)
        return {"ok": True, "version": version}
    except (OSError, ValueError, KeyError, TypeError, BadZipFile) as exc:
        UPDATE_LOCK.release()
        return {"ok": False, "error": f"Обновление не применено: {exc}"}


def restart_self(reconnect=True):
    """Кнопка «Перезапуск»: отключиться от игры, запустить такой же сервер (тот же порт и профиль, сам зайдёт в игру), выйти.
    Окно (страница) то же: оно перезагрузится, когда новый сервер ответит."""
    import subprocess, sys
    args = [a for a in sys.argv[1:]]
    for k in ("--name",):                                    # профиль — тот, что сейчас открыт
        if k in args:
            i = args.index(k); del args[i:i + 2]
    args = [a for a in args if a not in ("--connect", "--restart")] + ["--restart"] + (["--name", NAME] if NAME else []) + (["--connect"] if NAME and reconnect else [])
    kwargs = _hidden_popen_kwargs(detached=True)
    subprocess.Popen([sys.executable, "-X", "utf8", os.path.join(HERE, "server.py")] + args, cwd=HERE,
                     close_fds=True, **kwargs)
    MUD.disconnect()
    threading.Timer(1.0, lambda: os._exit(0)).start()


def auto_exit():
    """Режим отдельного окна: окна нет 30 с подряд -> отключиться от игры и выйти."""
    idle = 0
    while True:
        time.sleep(5)
        idle = idle + 5 if not MUD.subs else 0
        if idle >= 30:
            MUD.disconnect()
            time.sleep(1)
            os._exit(0)


USER_SAVED = {}
SET_KEEP = re.compile(r"^#(alias|action|variable|group|hot|substitute) ")
SET_SECRET = re.compile(r"парол|password|passw|\bpass\b|#con\b", re.I)


def profile_path(name):
    return os.path.join(HERE, f"профиль_{name}.txt")


def alias_buttons_path(name):
    return os.path.join(HERE, f"кнопки_{name}.json")


def load_alias_buttons(name):
    if name:
        try:
            with open(alias_buttons_path(name), encoding="utf-8") as f:
                saved = json.load(f)
            if isinstance(saved, list):  # первая версия хранила только список кнопок
                return {"locked": False, "buttons": validate_alias_buttons(saved)}
            if isinstance(saved, dict):
                return {"locked": saved.get("locked") is True, "buttons": validate_alias_buttons(saved.get("buttons"))}
        except (OSError, ValueError):
            pass
    return {"locked": False, "buttons": []}


def validate_alias_buttons(buttons):
    if not isinstance(buttons, list) or len(buttons) > 64:
        raise ValueError("В одном профиле можно сохранить до 64 кнопок.")
    seen = set()
    validated = []
    for item in buttons:
        if not isinstance(item, dict):
            raise ValueError("Неверная настройка кнопки.")
        alias, label = item.get("alias"), item.get("label")
        if not isinstance(alias, str) or not re.fullmatch(r"[^\s;{}]{1,80}", alias):
            raise ValueError("Выберите алиас для кнопки.")
        if not isinstance(label, str) or not label.strip() or len(label) > 60:
            raise ValueError("Название кнопки должно содержать от 1 до 60 символов.")
        if alias in seen:
            raise ValueError("У этого алиаса уже есть кнопка.")
        seen.add(alias)
        values = {}
        for key, low, high in (("x", 0, 1), ("y", 0, 1), ("scale", .7, 2)):
            value = item.get(key)
            if type(value) not in (int, float) or not low <= value <= high:
                raise ValueError("Неверный размер или положение кнопки.")
            values[key] = value
        validated.append({"alias": alias, "label": label.strip(), **values})
    return validated


def update_alias_buttons(data, run=False):
    name, mud = NAME, MUD
    if not isinstance(data, dict) or not name or data.get("profile") != name or not mud.profile:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    if run:
        alias = data.get("alias")
        if not isinstance(alias, str) or alias not in mud.profile.aliases:
            return {"ok": False, "error": "Этот алиас больше не задан в профиле."}
        if not mud.connected or mud.state != "game":
            return {"ok": False, "error": "Сначала подключитесь к игре."}
        mud.send_user(alias)
        return {"ok": True}
    try:
        buttons = validate_alias_buttons(data.get("buttons"))
        locked = data.get("locked", load_alias_buttons(name)["locked"])
        if not isinstance(locked, bool):
            raise ValueError("Неверное значение фиксации кнопок.")
        layout = {"buttons": buttons, "locked": locked}
        edit = data.get("aliasEdit")
        alias_line = prepare_alias_button_edit(mud.profile, edit, buttons) if edit is not None else None
        import tempfile
        temp = None
        try:
            with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=HERE, delete=False) as f:
                temp = f.name
                json.dump(layout, f, ensure_ascii=False, indent=2)
            if alias_line:
                mud.profile.save_line(*alias_line)
                mud.emit("profile", True)
            os.replace(temp, alias_buttons_path(name))
        finally:
            if temp and os.path.exists(temp):
                os.unlink(temp)
        return {"ok": True, **layout}
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": str(exc)}


def prepare_alias_button_edit(profile, edit, buttons):
    from jmcprofile import args_of

    if not isinstance(edit, dict):
        raise ValueError("Неверная настройка алиаса.")
    original, name, body = edit.get("original"), edit.get("name"), edit.get("body")
    if not isinstance(original, str) or original not in profile.aliases:
        raise ValueError("Выбранный алиас больше не существует.")
    if not isinstance(name, str) or not re.fullmatch(r"[^\s;{}]{1,80}", name):
        raise ValueError("Имя алиаса должно быть одним словом.")
    if not isinstance(body, str) or not body.strip() or len(body) > 4000 or any(c in body for c in ("\r", "\n", "\x00")):
        raise ValueError("Введите тело алиаса одной строкой.")
    if name != original and name in profile.aliases:
        raise ValueError("Алиас с таким именем уже существует. Выберите другое имя.")
    if not any(item["alias"] == name for item in buttons):
        raise ValueError("Выберите кнопку для изменяемого алиаса.")
    old = profile.aliases[original]
    group = old["group"] or "default"
    body = body.strip()
    line = f"#alias {{{name}}} {{{body}}} {{{group}}}"
    if args_of(line) != ["#alias", name, body, group]:
        raise ValueError("Проверьте фигурные скобки в теле алиаса.")
    if name == original and body == old["body"]:
        return None
    return (old["i"] if name == original else -1), line


# ======================= окна «Фраг» и «Комплект» =======================

KIT_INGREDIENT_KEYS = ("роз", "тюль")
KIT_CONSUMABLE_KEYS = ("освоб", "панац", "охр", "камн", "фля", "насыщ", "восст", "восс",
                       "мыш", "прозр", "солн", "леч", "м.осво", "осво", "левит", "колб")
KIT_SET_VERBS = ("кз", "кс", "заб", "сдать", "сд", "сня", "взять", "положить", "од")


def _kit_norm_dept(value, what="Придел"):
    if value is None:
        value = ""
    if not isinstance(value, str):
        raise ValueError("Неверный отдел.")
    dept = value.strip().lstrip(":")
    if len(dept) > 64 or (dept and not re.fullmatch(r"[^\s;{}:]{1,64}", dept)):
        raise ValueError(f"{what}: одно слово без пробелов (буквы, цифры, _ . -).")
    return dept


def _kit_norm_snippet(value, what="Команды"):
    if value is None:
        value = ""
    if not isinstance(value, str):
        raise ValueError("Неверный список команд.")
    if len(value) > 4000 or any(ch in value for ch in ("\r", "\n", "\x00", "{", "}")):
        raise ValueError(f"{what}: одна строка, без фигурных скобок.")
    return ";".join(x.strip() for x in value.split(";") if x.strip())


def _kit_fragment_cmds(text, default_verb):
    """Текст поля -> команды. Если в куске нет глагола, подставляем обычный для направления."""
    cmds = []
    for part in text.split(";"):
        part = part.strip()
        if not part:
            continue
        head = re.sub(r"^#\d+\s+", "", part).split(None, 1)[0].lower()
        if head in KIT_SET_VERBS or part.startswith("#"):
            cmds.append(part)
        else:
            cmds.append(default_verb + " " + part)
    return cmds


def _kit_body_cmds(body):
    """Плоский список простых команд из тела алиаса (ветки #if раскрываются по порядку)."""
    from jmcprofile import args_of, split_cmds
    out = []
    for c in split_cmds(body):
        a = args_of(c)
        if a and a[0].lower() == "#if" and len(a) >= 3:
            out += _kit_body_cmds(a[2])
            if len(a) > 3:
                out += _kit_body_cmds(a[3])
        else:
            out.append(c)
    return out


def _kit_cmd_tag(cmd, equip_dept=""):
    c = cmd.strip()
    if not c:
        return "other"
    base = re.sub(r"^#\d+\s+", "", c).strip()
    if base.startswith("#"):
        return "other"
    low = base.lower()
    if re.fullmatch(r"сдать\s+все", low) or re.fullmatch(r"сд\s+все", low):
        return "final"
    words = low.split()
    if not words:
        return "other"
    verb = words[0]
    if verb == "од" or verb.startswith("од"):
        return "wear"
    if re.fullmatch(r"сня\s+все", low):
        return "wear"
    toks = re.findall(r"[a-zа-яё0-9_.]+", low)
    if any(any(k in t for k in KIT_INGREDIENT_KEYS) for t in toks):
        return "ingredient"
    if any(any(k in t for k in KIT_CONSUMABLE_KEYS) for t in toks):
        return "consumable"
    if ":" in base:
        depts = re.findall(r":([^\s;]+)", low)
        if depts:
            if equip_dept and any(d == equip_dept.lower() for d in depts):
                return "equipment"
            if verb in ("кз", "кс", "заб", "сд", "сдать", "снять", "взять", "положить"):
                return "equipment"
    return "other"


def _kit_dept_of_cmd(cmd):
    m = re.search(r":([^\s;]+)", cmd)
    return m.group(1) if m else ""


def _kit_replace_dept(cmd, new_dept):
    return re.sub(r":[^\s;]+", ":" + new_dept, cmd, count=1)


def _kit_alias(profile, name):
    a = profile.aliases.get(name)
    if not a or a.get("i", -1) < 0:
        return None
    return a


def _kit_alias_info(profile, name, equip_hint=""):
    """Разобрать алиас на отдел комплекта, ингредиенты и свитки/колбы."""
    info = {"name": name, "body": "", "equip": "", "equip_cmds": [], "ingredient": [],
            "consumable": [], "consumable_alias": "", "cmds": []}
    a = _kit_alias(profile, name)
    if not a:
        return info
    body = a.get("body", "")
    info["body"] = body
    cmds = _kit_body_cmds(body)
    info["cmds"] = cmds
    dept = equip_hint or ""
    # отдел комплекта: сначала по подсказке/переменной, иначе по первой команде с отделом
    for c in cmds:
        if _kit_cmd_tag(c, dept) == "equipment":
            d = _kit_dept_of_cmd(c)
            if d:
                dept = dept or d
                info["equip"] = d
                info["equip_cmds"].append(c)
    # ссылка на алиас-расходник («колбы»)
    for c in cmds:
        word = c.strip()
        if word and " " not in word and word in profile.aliases and _kit_cmd_tag(word, dept) == "consumable":
            info["consumable_alias"] = word
            break
    for c in cmds:
        tag = _kit_cmd_tag(c, dept)
        if tag == "ingredient":
            info["ingredient"].append(c)
        elif tag == "consumable":
            if not info["consumable_alias"]:
                info["consumable"].append(c)
    if info["consumable_alias"]:
        ref = profile.aliases.get(info["consumable_alias"])
        if ref:
            info["consumable"] = _kit_body_cmds(ref.get("body", ""))
    return info


def _kit_custom_names(profile):
    names = []
    for name in profile.aliases:
        if re.match(r"^[+-]\s*сет\d+", name, re.I) or re.match(r"^[+-]?\s*колб\d+", name, re.I):
            names.append(name)
    return names


def kit_settings(profile):
    custom = bool(_kit_custom_names(profile))
    equip_var = (profile.vars.get("СетОтдел") or "").strip().lstrip(":")
    plus = _kit_alias_info(profile, "+сет", equip_var)
    minus_alias = _kit_alias(profile, "-сет")
    if minus_alias:
        minus = _kit_alias_info(profile, "-сет", equip_var or plus["equip"])
        minus_mode = "alias"
    else:
        minus_mode = "builtin"
        info = _kit_alias_info(profile, "сдай", equip_var or plus["equip"])
        info["equip"] = equip_var or plus["equip"]
        info["equip_cmds"] = []
        minus = info
    if custom and not plus["body"] and not minus_alias:
        plus_names = [n for n in sorted(profile.aliases) if re.match(r"^\+сет\d+$", n)]
        if plus_names:
            pick = "+сет1" if "+сет1" in profile.aliases else plus_names[0]
            plus = _kit_alias_info(profile, pick, equip_var)
            plus["name"] = "+сет"
            plus["body"] = ""
        minus_names = [n for n in sorted(profile.aliases) if re.match(r"^-\s*сет\d+$", n)]
        if minus_names:
            pick = "-сет1" if "-сет1" in profile.aliases else minus_names[0]
            minus = _kit_alias_info(profile, pick, equip_var)
            minus["name"] = "-сет"
            minus["body"] = ""
            minus_mode = "alias"
    return {
        "profile": NAME,
        "custom": custom,
        "custom_sets": _kit_custom_names(profile),
        "equipment": {"plus": plus["equip"], "minus": minus["equip"]},
        "ingredients": {"plus": "; ".join(plus["ingredient"]), "minus": "; ".join(minus["ingredient"])},
        "consumables": {"plus": "; ".join(plus["consumable"]), "minus": "; ".join(minus["consumable"])},
        "has_plus": bool(_kit_alias(profile, "+сет")),
        "has_minus": bool(minus_alias),
        "minus_mode": minus_mode,
        "_plus": plus,
        "_minus": minus,
    }


def kit_public(profile, preview=None):
    s = kit_settings(profile)
    out = {k: v for k, v in s.items() if not k.startswith("_")}
    if preview is not None:
        out["preview"] = preview
    return out


def _kit_insert_index(seq, tag, equip_dept, prefer_ingredients_after_consumables=False):
    tags = [_kit_cmd_tag(n[1], equip_dept) if n[0] == "cmd" else "if" for n in seq]
    texts = [n[1] if n[0] == "cmd" else "" for n in seq]
    if tag == "equipment":
        i = 0
        while i < len(seq) and (texts[i].startswith("#var") or texts[i].startswith("#variable")):
            i += 1
        return i
    if tag == "ingredient":
        if prefer_ingredients_after_consumables and "consumable" in tags:
            return max(i for i, t in enumerate(tags) if t == "consumable") + 1
        if "consumable" in tags:
            return tags.index("consumable")
        anchors = [i for i, t in enumerate(tags) if t in ("equipment", "wear")]
        if anchors:
            return max(anchors) + 1
        if "final" in tags:
            return tags.index("final")
        return len(seq)
    if tag == "consumable":
        if "final" in tags:
            return tags.index("final")
        return len(seq)
    return len(seq)


def _kit_transform_body(body, equip_dept, replacements, prefer_ingredients_after_consumables=False):
    """Заменить в теле алиаса только изменившиеся разделы, сохранив порядок и обёртки #if."""
    from jmcprofile import args_of, split_cmds
    replacements = {k: list(v) for k, v in replacements.items()}
    used = set()
    containers = []

    def parse_seq(s):
        nodes = []
        for c in split_cmds(s):
            a = args_of(c)
            if a and a[0].lower() == "#if" and len(a) >= 3:
                nodes.append(["if", a[1], parse_seq(a[2]), parse_seq(a[3]) if len(a) > 3 else None])
            else:
                nodes.append(["cmd", c])
        return nodes

    def walk(seq):
        out = []
        tags = []
        for n in seq:
            if n[0] == "if":
                then_new, then_tags = walk(n[2])
                else_new = None
                else_tags = []
                if n[3] is not None:
                    else_new, else_tags = walk(n[3])
                out.append(["if", n[1], then_new, else_new])
                tags += then_tags + else_tags
                continue
            tag = _kit_cmd_tag(n[1], equip_dept)
            tags.append(tag)
            if tag in replacements:
                if tag not in used:
                    for x in replacements[tag]:
                        out.append(["cmd", x])
                    used.add(tag)
                continue
            out.append(n)
        containers.append((out, tags))
        return out, tags

    root = parse_seq(body)
    root, _ = walk(root)
    target_tags = {"equipment", "wear", "ingredient", "consumable", "final"}
    for tag, newcmds in replacements.items():
        if tag in used or not newcmds:
            continue
        container = next((c for c in containers if any(t in target_tags for t in c[1])), None)
        seq = container[0] if container else root
        idx = _kit_insert_index(seq, tag, equip_dept, prefer_ingredients_after_consumables)
        for k, x in enumerate(newcmds):
            seq.insert(idx + k, ["cmd", x])
        used.add(tag)

    def render(seq):
        parts = []
        for n in seq:
            if n[0] == "cmd":
                parts.append(n[1])
            else:
                s = "#if {%s} {%s}" % (n[1], render(n[2]))
                if n[3] is not None:
                    s += " {%s}" % render(n[3])
                parts.append(s)
        return ";".join(parts)

    return render(root)


def _kit_find_line(profile, prefix):
    for i, line in enumerate(profile.lines):
        if line.lstrip().startswith(prefix):
            return i
    return -1


def _kit_alias_line(name, body, group):
    from jmcprofile import args_of
    body = body.strip()
    line = "#alias {%s} {%s} {%s}" % (name, body, group or "claude")
    if args_of(line) != ["#alias", name, body, group or "claude"]:
        raise ValueError("Проверьте фигурные скобки в командах алиаса.")
    return line


def _kit_write_lines(profile, lines):
    import tempfile
    temp = None
    try:
        with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=HERE, delete=False) as f:
            temp = f.name
            f.write("\n".join(lines) + "\n")
        os.replace(temp, profile.path)
        profile.lines = lines
        profile.vars = {}
        profile.parse()
    finally:
        if temp and os.path.exists(temp):
            try:
                os.unlink(temp)
            except OSError:
                pass


def _kit_set_alias(lines, profile, name, body, group=None):
    a = _kit_alias(profile, name)
    if group is None:
        group = (a or {}).get("group") or "claude"
    line = _kit_alias_line(name, body, group)
    if a and 0 <= a["i"] < len(lines):
        lines[a["i"]] = line
    else:
        lines.append(line)


def _kit_set_var(lines, profile, name, value):
    line = "#variable {%s} {%s}" % (name, value)
    idx = _kit_find_line(profile, "#variable {%s}" % name)
    if idx >= 0:
        lines[idx] = line
    else:
        lines.append(line)


def _kit_candidate_data(data):
    if not isinstance(data, dict):
        raise ValueError("Неверные данные настроек.")
    equip = data.get("equipment") if isinstance(data.get("equipment"), dict) else {}
    ingr = data.get("ingredients") if isinstance(data.get("ingredients"), dict) else {}
    cons = data.get("consumables") if isinstance(data.get("consumables"), dict) else {}
    return {
        "equipment": {"plus": _kit_norm_dept(equip.get("plus"), "Отдел комплекта (+сет)"),
                      "minus": _kit_norm_dept(equip.get("minus"), "Отдел комплекта (-сет)")},
        "ingredients": {"plus": _kit_norm_snippet(ingr.get("plus"), "Ингредиенты (+сет)"),
                        "minus": _kit_norm_snippet(ingr.get("minus"), "Ингредиенты (-сет)")},
        "consumables": {"plus": _kit_norm_snippet(cons.get("plus"), "Свитки и колбы (+сет)"),
                        "minus": _kit_norm_snippet(cons.get("minus"), "Свитки и колбы (-сет)")},
    }


def _kit_apply(profile, data, write=True):
    """Применить настройки комплекта к строкам профиля. Игровые команды не отправляются."""
    new = _kit_candidate_data(data)
    cur = kit_settings(profile)
    plus_old = cur["_plus"]
    minus_old = cur["_minus"]
    lines = list(profile.lines)
    custom = cur["custom"]
    changed = False

    # сравнение с текущими значениями (в нормализованном виде)
    def snip_list(s):
        return _kit_fragment_cmds(s, "заб")

    eq_changed = {
        "plus": new["equipment"]["plus"] != cur["equipment"]["plus"],
        "minus": new["equipment"]["minus"] != cur["equipment"]["minus"],
    }
    ing_changed = {
        "plus": snip_list(new["ingredients"]["plus"]) != [x.strip() for x in cur["ingredients"]["plus"].split(";") if x.strip()],
        "minus": snip_list(new["ingredients"]["minus"]) != [x.strip() for x in cur["ingredients"]["minus"].split(";") if x.strip()],
    }
    cons_changed = {
        "plus": snip_list(new["consumables"]["plus"]) != [x.strip() for x in cur["consumables"]["plus"].split(";") if x.strip()],
        "minus": snip_list(new["consumables"]["minus"]) != [x.strip() for x in cur["consumables"]["minus"].split(";") if x.strip()],
    }

    if not any(list(eq_changed.values()) + list(ing_changed.values()) + list(cons_changed.values())):
        # ничего не меняем; при этом не перезаписываем файл
        return cur, new, []

    # ---- +сет ----
    plus_has = bool(_kit_alias(profile, "+сет"))
    plus_alias_used = plus_old["name"] if plus_has else ""
    plus_replacements = {}
    if eq_changed["plus"] and new["equipment"]["plus"]:
        if plus_old["equip_cmds"]:
            plus_replacements["equipment"] = [_kit_replace_dept(c, new["equipment"]["plus"]) for c in plus_old["equip_cmds"]]
        else:
            plus_replacements["equipment"] = [f"кз :{new['equipment']['plus']} все"]
    if ing_changed["plus"]:
        plus_replacements["ingredient"] = _kit_fragment_cmds(new["ingredients"]["plus"], "заб")
    cons_plus_cmds = _kit_fragment_cmds(new["consumables"]["plus"], "заб")
    cons_ref = plus_old.get("consumable_alias") or ""
    if cons_changed["plus"] and not cons_ref:
        plus_replacements["consumable"] = cons_plus_cmds

    if plus_has:
        body = plus_old["body"]
        if plus_replacements:
            body = _kit_transform_body(body, plus_old["equip"] or cur["equipment"]["plus"], plus_replacements,
                                       prefer_ingredients_after_consumables=False)
            _kit_set_alias(lines, profile, "+сет", body)
            changed = True
        if cons_changed["plus"] and cons_ref:
            ref = profile.aliases.get(cons_ref) or {}
            if ref.get("i", -1) >= 0:
                _kit_set_alias(lines, profile, cons_ref, ";".join(cons_plus_cmds), ref.get("group"))
                changed = True
    elif not custom:
        # создать стандартный +сет, если пользователь задал хотя бы что-то для надевания
        plus_values = (new["equipment"]["plus"], new["ingredients"]["plus"], new["consumables"]["plus"])
        if any(plus_values):
            cmds = []
            if new["equipment"]["plus"]:
                cmds += [f"кз :{new['equipment']['plus']} все", "од все"]
            cmds += _kit_fragment_cmds(new["ingredients"]["plus"], "заб")
            cmds += cons_plus_cmds
            body = "#if {$Сет!=1} {#var {Сет} {1};%s}" % ";".join(cmds) if cmds else ""
            _kit_set_alias(lines, profile, "+сет", body, "claude")
            changed = True
    elif custom:
        # нестандартные команды не трогаем; обычный +сет добавляем/обновляем отдельно
        plus_values = (new["equipment"]["plus"], new["ingredients"]["plus"], new["consumables"]["plus"])
        if any(plus_values):
            cmds = []
            if new["equipment"]["plus"]:
                cmds += [f"кз :{new['equipment']['plus']} все", "од все"]
            cmds += _kit_fragment_cmds(new["ingredients"]["plus"], "заб")
            cmds += cons_plus_cmds
            body = "#if {$Сет!=1} {#var {Сет} {1};%s}" % ";".join(cmds) if cmds else ""
            _kit_set_alias(lines, profile, "+сет", body, "claude")
            changed = True

    # ---- -сет ----
    minus_has = bool(_kit_alias(profile, "-сет"))
    if minus_has and not custom:
        minus_replacements = {}
        if eq_changed["minus"] and new["equipment"]["minus"]:
            if minus_old["equip_cmds"]:
                minus_replacements["equipment"] = [_kit_replace_dept(c, new["equipment"]["minus"]) for c in minus_old["equip_cmds"]]
            else:
                minus_replacements["equipment"] = [f"кс :{new['equipment']['minus']} все"]
        if ing_changed["minus"]:
            minus_replacements["ingredient"] = _kit_fragment_cmds(new["ingredients"]["minus"], "сдать")
        if cons_changed["minus"]:
            minus_replacements["consumable"] = _kit_fragment_cmds(new["consumables"]["minus"], "сдать")
        if minus_replacements:
            body = _kit_transform_body(minus_old["body"], minus_old["equip"] or cur["equipment"]["minus"],
                                       minus_replacements, prefer_ingredients_after_consumables=False)
            _kit_set_alias(lines, profile, "-сет", body)
            changed = True
    elif custom:
        # явный -сет, чтобы не менять нестандартный сдай/сет*
        if any((new["equipment"]["minus"], new["ingredients"]["minus"], new["consumables"]["minus"])) or eq_changed["minus"] or ing_changed["minus"] or cons_changed["minus"]:
            cmds = ["сня все"]
            cmds += _kit_fragment_cmds(new["ingredients"]["minus"], "сдать")
            cmds += _kit_fragment_cmds(new["consumables"]["minus"], "сдать")
            if new["consumables"]["minus"] or new["ingredients"]["minus"]:
                cmds.append("сдать все")
            if new["equipment"]["minus"]:
                cmds.append(f"кс :{new['equipment']['minus']} все")
            _kit_set_alias(lines, profile, "-сет", ";".join(cmds), "claude")
            changed = True
    else:
        # штатный механизм клиента: переменная СетОтдел и алиас сдай
        if (eq_changed["minus"] or _kit_find_line(profile, "#variable {СетОтдел}") < 0) and new["equipment"]["minus"]:
            _kit_set_var(lines, profile, "СетОтдел", new["equipment"]["minus"])
            changed = True
        if ing_changed["minus"] or cons_changed["minus"]:
            sdai = _kit_alias(profile, "сдай")
            if sdai:
                repl = {}
                if ing_changed["minus"]:
                    repl["ingredient"] = _kit_fragment_cmds(new["ingredients"]["minus"], "сдать")
                if cons_changed["minus"]:
                    repl["consumable"] = _kit_fragment_cmds(new["consumables"]["minus"], "сдать")
                body = _kit_transform_body(sdai["body"], cur["equipment"]["minus"] or minus_old["equip"],
                                           repl, prefer_ingredients_after_consumables=True)
                _kit_set_alias(lines, profile, "сдай", body, sdai.get("group"))
                changed = True
            else:
                cmds = _kit_fragment_cmds(new["consumables"]["minus"], "сдать") + \
                       _kit_fragment_cmds(new["ingredients"]["minus"], "сдать")
                cmds.append("сдать все")
                _kit_set_alias(lines, profile, "сдай", ";".join(cmds), "claude")
                changed = True

    preview = []
    if write and changed:
        _kit_write_lines(profile, lines)
    if changed:
        # предпросмотр новых команд собираем из уже изменённого профиля (или временных строк)
        preview = _kit_preview_from_lines(profile, lines)
    return kit_settings(profile), new, preview


def _preview_commands_from_lines(profile, lines, *commands):
    """Развернуть команды/алиасы из новых строк профиля без записи и без отправки в игру."""
    try:
        import jmcprofile

        class MemProfile(jmcprofile.Profile):
            def __init__(self, name, prof_lines, prof_vars):
                self.name = name
                self.path = os.path.join(HERE, "__preview_mem__", "профиль.txt")
                self.set_path = None
                self.lines = list(prof_lines)
                self.vars = dict(prof_vars)
                self.enabled = True
                self.parse()

        p = MemProfile("preview", lines, profile.vars)
        out = {}
        for command in commands:
            out[command] = p.expand(command, notes=[])
        return out
    except Exception as exc:
        return {"error": str(exc)}


def _kit_preview_from_lines(profile, lines):
    """Развернуть +сет/-сет из новых строк профиля без записи и без отправки в игру."""
    res = _preview_commands_from_lines(profile, lines, "+сет", "-сет")
    if "error" in res:
        return {"plus": [], "minus": [], "error": res["error"]}
    plus = res.get("+сет", [])
    minus = res.get("-сет", [])
    if plus == ["+сет"]:
        plus = []
    # штатная -сет (без алиаса) в консоли выглядит как сдай + сня все + кс :отдел всеN
    if not _kit_alias(profile, "-сет"):
        sd = []
        if _kit_alias(profile, "сдай"):
            sd_res = _preview_commands_from_lines(profile, lines, "сдай")
            if "error" not in sd_res:
                sd = [x for x in sd_res.get("сдай", []) if x != "сдай"]
        dept = (profile.vars.get("СетОтдел") or "").strip().lstrip(":")
        if res.get("-сет") == ["-сет"]:
            minus = list(sd) + ["сня все"]
            if dept:
                minus.append(f"кс :{dept} все")
    return {"plus": plus, "minus": minus}


def configure_frag(data):
    if not isinstance(data, dict) or not NAME or data.get("profile") != NAME or not MUD.profile:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    raw = data.get("cast")
    if not isinstance(raw, str) or not raw.strip() or len(raw) > 4000 or any(c in raw for c in ("\r", "\n", "\x00")):
        return {"ok": False, "error": "Введите каст для команды фраг."}
    raw = raw.strip()
    cur = frag_settings(MUD.profile)
    old = _kit_alias(MUD.profile, "фраг")
    group = (old or {}).get("group") or "claude"
    if cur.get("complex") and raw == cur.get("cast"):
        body = cur.get("body") or raw
    elif raw.startswith("#") or ";" in raw or "{" in raw or "}" in raw or re.match(
            r"^(?:к|колд|каст|пом|скаст|произнес\w*)\s+", raw, re.I):
        body = raw
    else:
        body = "к " + raw
    try:
        line = _kit_alias_line("фраг", body, group)
    except ValueError as exc:
        return {"ok": False, "error": str(exc)}
    lines = list(MUD.profile.lines)
    if old and 0 <= old.get("i", -1) < len(lines):
        lines[old["i"]] = line
    else:
        lines.append(line)
    try:
        _kit_write_lines(MUD.profile, lines)
    except OSError as exc:
        return {"ok": False, "error": f"Не удалось сохранить профиль: {exc}"}
    MUD.emit("profile", True)
    out = frag_settings(MUD.profile)
    out["ok"] = True
    return out


def frag_settings(profile):
    a = _kit_alias(profile, "фраг")
    res = {"profile": NAME, "exists": bool(a), "body": "", "cast": "", "complex": False, "group": ""}
    if not a:
        return res
    body = a.get("body", "")
    res.update(body=body, group=a.get("group", ""))
    m = re.match(r"^\s*(?:к|колд|каст)\s+(.+?)\s*$", body, re.I)
    if m and ";" not in body and "{" not in body and "#" not in body:
        res["cast"] = m.group(1).strip()
    else:
        res["cast"] = body
        res["complex"] = True
    return res


def preview_frag(data):
    if not isinstance(data, dict) or not NAME or data.get("profile") != NAME or not MUD.profile:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    raw = data.get("cast")
    if not isinstance(raw, str) or not raw.strip():
        return {"ok": False, "error": "Введите каст для команды фраг."}
    raw = raw.strip()
    cur = frag_settings(MUD.profile)
    if cur.get("complex") and raw == cur.get("cast"):
        body = cur.get("body") or raw
    elif raw.startswith("#") or ";" in raw or "{" in raw or "}" in raw or re.match(
            r"^(?:к|колд|каст|пом|скаст|произнес\w*)\s+", raw, re.I):
        body = raw
    else:
        body = "к " + raw
    # предпросмотр без записи в профиль и без команд в игру
    lines = list(MUD.profile.lines)
    old = _kit_alias(MUD.profile, "фраг")
    group = (old or {}).get("group") or "claude"
    try:
        line = _kit_alias_line("фраг", body, group)
    except ValueError as exc:
        return {"ok": False, "error": str(exc)}
    if old and 0 <= old.get("i", -1) < len(lines):
        lines[old["i"]] = line
    else:
        lines.append(line)
    pv = _preview_commands_from_lines(MUD.profile, lines, "фраг")
    return {"ok": True, "body": body, "commands": pv.get("фраг", []), "preview": pv}


def configure_kit(data):
    if not isinstance(data, dict) or not NAME or data.get("profile") != NAME or not MUD.profile:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    try:
        cur, new, preview = _kit_apply(MUD.profile, data, write=True)
    except ValueError as exc:
        return {"ok": False, "error": str(exc)}
    except OSError as exc:
        return {"ok": False, "error": f"Не удалось сохранить профиль: {exc}"}
    MUD.emit("profile", True)
    out = kit_public(MUD.profile, preview=preview)
    out["ok"] = True
    return out


def preview_kit(data):
    if not isinstance(data, dict) or not NAME or data.get("profile") != NAME or not MUD.profile:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    try:
        _cur, _new, preview = _kit_apply(MUD.profile, data, write=False)
    except ValueError as exc:
        return {"ok": False, "error": str(exc)}
    # если ничего не изменилось, всё равно покажем текущие команды
    if not preview:
        preview = _kit_preview_from_lines(MUD.profile, MUD.profile.lines)
    return {"ok": True, "preview": preview}


def account_file(name=None):
    return os.path.join(HERE, f"аккаунт_{name or NAME}.txt")


def load_account(name):
    """Аккаунт профиля: аккаунт_<имя>.txt, строка 1 — имя пользователя, строка 2 — пароль (необязательно; хранится открытым текстом)."""
    try:
        ln = open(account_file(name), encoding="utf-8").read().splitlines()
    except OSError:
        return "", ""
    return (ln[0].strip() if ln else ""), (ln[1].strip() if len(ln) > 1 else "")


def save_account(name, user, pw):
    with open(account_file(name), "w", encoding="utf-8") as f:
        f.write(user + "\n" + (pw + "\n" if pw else ""))


def configure_account(data):
    """Сохранить данные входа выбранного профиля через локальное окно."""
    global USER, PW
    if not isinstance(data, dict) or not NAME or data.get("profile") != NAME:
        return {"ok": False, "error": "Выберите профиль ещё раз."}
    if MUD.connected or getattr(MUD, "connecting", False):
        return {"ok": False, "error": "Сначала отключитесь от игры."}
    user, password = data.get("user"), data.get("password")
    if not all(isinstance(value, str) and value.strip() and len(value) <= 256
               and not any(ch in value for ch in ("\r", "\n", "\x00")) for value in (user, password)):
        return {"ok": False, "error": "Введите логин и пароль."}
    user, password = user.strip(), password.strip()
    if MUD.profile and "ПаладинИмя" in MUD.profile.vars:
        character = data.get("character", MUD.profile.vars["ПаладинИмя"])
        if not isinstance(character, str) or not re.fullmatch(r"[а-яёa-z][а-яёa-z -]{0,31}", character.strip(), re.I):
            return {"ok": False, "error": "Введите игровое имя паладина."}
        character = character.strip()
        if character != MUD.profile.vars["ПаладинИмя"]:
            index = next((i for i, line in enumerate(MUD.profile.lines)
                          if line.lstrip().startswith("#variable {ПаладинИмя} ")), -1)
            MUD.profile.save_line(index, "#variable {ПаладинИмя} {" + character + "}")
            MUD.profile.vars["ПаладинИмя"] = character
    save_account(NAME, user, password)
    USER, PW = user, password
    USER_SAVED["v"] = USER
    MUD.pw_bad = False
    return {"ok": True}


def remember_account(name):
    """Имя аккаунта (не пароль) — чтобы в следующий раз ввести его самому."""
    global USER
    USER_SAVED["v"] = name
    if not USER:
        USER = name
        try:
            save_account(NAME, name, PW)
        except OSError:
            pass


def remember_password(pw):
    """Пароль, введённый человеком, по его галочке «запомнить» — в аккаунт_<имя>.txt."""
    global PW
    PW = pw
    try:
        save_account(NAME, USER, pw)
    except OSError:
        pass


def parse_set(text):
    """Файл .set JMC -> (строки профиля клиента, имя пользователя, пароль).
    Из .set берутся #alias/#action/#variable/#group/#hot/#substitute; триггеры входа («Введите имя…», «Пароль:»)
    уходят в аккаунт_<имя>.txt, а не в профиль."""
    keep, user, pw = [], "", ""
    for ln in text.splitlines():
        if not SET_KEEP.match(ln):
            continue
        m = re.match(r"^#action (?:TEXT )?\{(Введите имя своего пользователя|Пароль:)[^}]*\} \{([^}]*)\}", ln)
        if m:
            if m.group(1).startswith("Введите"):
                user = m.group(2).strip()
            else:
                pw = m.group(2).strip()
            continue
        if SET_SECRET.search(ln) and not ln.startswith("#substitute"):
            continue
        keep.append(ln)
    return keep, user, pw


def create_profile(name, mode, set_bytes=b""):
    """Новый профиль: mode 'clean' — пустой, 'set' — из файла .set JMC (cp1251)."""
    name = (name or "").strip()
    if not re.fullmatch(r"[\w\- ]{1,32}", name):
        return {"ok": False, "error": "имя: буквы, цифры, пробел, - и _ (до 32 знаков)"}
    if os.path.exists(profile_path(name)):
        return {"ok": False, "error": f"профиль {name} уже есть"}
    try:                      # чистый профиль не наследует чужую/старую раскладку окна
        os.remove(window_settings_path(name))
    except OSError:
        pass
    keep, user, pw = [], "", ""
    if mode == "set":
        keep, user, pw = parse_set(set_bytes.decode("cp1251", errors="replace"))
        if not keep:
            return {"ok": False, "error": "в файле нет алиасов и триггеров — это точно .set из JMC?"}
    with open(profile_path(name), "w", encoding="utf-8") as f:
        f.write(f"# Профиль клиента {name}: {'импорт из .set' if mode == 'set' else 'чистый'} {time.strftime('%d.%m.%Y %H:%M')}\n")
        if keep:
            f.write("\n".join(keep) + "\n")
    if user or pw:
        save_account(name, user, pw)
    return {"ok": True, "name": name, "lines": len(keep), "account": bool(user), "password": bool(pw)}


def other_windows():
    """Другие запущенные окна приложения: {имя профиля: порт} (порты 8765..8774)."""
    import urllib.request
    out = {}
    for p in range(8765, 8775):
        if p == WEB_PORT:
            continue
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{p}/api/info", timeout=0.4) as r:
                info = json.loads(r.read().decode("utf-8"))
            if info.get("name"):
                out[info["name"]] = (p, info.get("windows", 1))
        except Exception:
            pass
    return out


def profiles_list():
    """Доступные профили: профиль_<имя>.txt в папке клиента. busy — занят другим окном приложения."""
    names = [os.path.basename(f)[len("профиль_"):-len(".txt")] for f in sorted(glob.glob(os.path.join(HERE, "профиль_*.txt")))]
    busy = {n for n, (_p, w) in other_windows().items() if w > 0}       # сервер без окна (окно только что закрыли) — профиль свободен
    return [{"name": n, "busy": n in busy, "current": n == NAME} for n in names if n]


def pick_profile(name):
    """Выбрать профиль (персонажа) для этого окна: профиль клиента, аккаунт, лог. Только пока нет связи с игрой."""
    global NAME, USER, PW, LOG, MUD
    import jmcprofile as prof
    name = (name or "").strip()
    if not name or name not in [p["name"] for p in profiles_list()]:
        return {"ok": False, "error": "нет такого профиля"}
    others = other_windows()
    if name != NAME and name in others:
        port, wins = others[name]
        if wins > 0:
            return {"ok": False, "error": f"профиль {name} уже открыт в другом окне"}
        try:                                                 # старый сервер без окна ещё не закрылся сам — закрыть его (он отключится от игры)
            import urllib.request
            urllib.request.urlopen(f"http://127.0.0.1:{port}/api/quit", timeout=2).read()
        except Exception:
            pass
        time.sleep(1)
    if MUD.connected and name != NAME:
        return {"ok": False, "error": "сначала отключитесь от игры"}
    if name == NAME:
        return {"ok": True, "name": NAME}
    NAME = name
    USER, PW = load_account(NAME)
    USER_SAVED["v"] = USER
    LOG = os.path.join(HERE, f"game_{NAME}.log")
    new = Mud()                                           # чистое состояние; подписчики окна (SSE) те же
    new.subs = MUD.subs
    new.autolook = MUD.autolook
    new.profile = prof.Profile(NAME, profile_path(NAME), None)
    new.profile.enabled = MUD.profile.enabled if MUD.profile else TRIGGERS_DEFAULT
    new.necro_setup()
    MUD = new
    return {"ok": True, "name": NAME}


TRIGGERS_DEFAULT = False

def arg(name, default):
    import sys
    a = sys.argv
    return a[a.index(name) + 1] if name in a and a.index(name) + 1 < len(a) else default


if __name__ == "__main__":
    if "--popup" in sys.argv:                             # служебный режим: окно проверки (запускает сам клиент)
        i = sys.argv.index("--popup")
        popup_main(sys.argv[i + 1], sys.argv[i + 2], sys.argv[i + 3], sys.argv[i + 4] if len(sys.argv) > i + 4 else "0")
        sys.exit()
    if "--sounds" in sys.argv:                            # послушать все звуки по очереди
        for n in SOUNDS:
            print(n, flush=True)
            play(n)
            time.sleep(2.5)
        sys.exit()
    # python server.py [--port 8765] [--name Айлина] [--autolook] [--triggers] [--auto-exit]
    #   без --name профиль выбирается в окне (как в JMC)
    WEB_PORT = int(arg("--port", WEB_PORT))
    PORT = int(arg("--game-port", PORT))                  # порт игры (по умолчанию 5555; есть ещё 5190, 4000, 9000, 4662)
    if "--restart" in sys.argv:                           # ждём, пока старый сервер освободит порт (иначе он считает профиль занятым)
        import socket as _s
        for _ in range(60):
            with _s.socket() as c:
                if c.connect_ex(("127.0.0.1", WEB_PORT)) != 0:
                    break
            time.sleep(0.5)
    MUD.autolook = "--autolook" in sys.argv
    TRIGGERS_DEFAULT = "--triggers" in sys.argv
    if arg("--name", ""):
        r = pick_profile(arg("--name", ""))
        if not r["ok"]:
            print(r["error"])
            sys.exit(1)
        MUD.profile.enabled = TRIGGERS_DEFAULT
    try:
        import jmcprofile as _public_data
        _pub = _public_data.ensure_public_data(HERE)
        if not _pub.get("ok"):
            print("Публичные данные: " + str(_pub.get("error") or _pub.get("reason")), file=sys.stderr)
    except Exception as _e:                                # клиент должен запуститься даже при сбое обновления данных
        print("Публичные данные: " + str(_e), file=sys.stderr)
    print(f"{APP_NAME} {VERSION} ({NAME or 'профиль не выбран'}): http://localhost:{WEB_PORT}")
    threading.Thread(target=load_world, daemon=True).start()
    if "--auto-exit" in sys.argv:
        threading.Thread(target=auto_exit, daemon=True).start()
    for _ in range(60):                                   # после перезапуска старый сервер ещё может держать порт
        try:
            srv = ThreadingHTTPServer(("127.0.0.1", WEB_PORT), H)
            break
        except OSError:
            time.sleep(0.5)
    else:
        sys.exit("порт занят")
    if "--connect" in sys.argv and NAME:
        threading.Timer(1.5, MUD.connect).start()
    srv.serve_forever()
