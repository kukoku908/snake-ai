#!/usr/bin/env python3
"""
SNAKE: FIELD EDITION
A complete, dependency-free arcade game for Python 3.8+ and tkinter.

CONTROLS
    Arrow keys / WASD   Move or navigate
    Enter / Space       Select, pause, or continue
    Left / Right        Change a setting
    R                   Restart the current run
    M / Escape          Return to the menu
    O                   Open options from the menu
    K                   Open the skin gallery from the menu
    Mouse               Select menu items and press buttons

GAME RULES
    Food grows the snake and awards the current combo multiplier.
    Eat again within 2.5 seconds to increase the multiplier, up to x5.
    Every five foods raises the level and may add reachable obstacles.
    STAR awards five points. SLOW buys time. GHOST allows phasing.
    Solid walls end a run. Wrap-around walls connect opposite edges.

DESIGN NOTES
    The interface deliberately avoids generic gradient heroes, glass panels,
    decorative badges, emoji headings, low-contrast text, icon clutter, hover
    fades, and inconsistent spacing. Solid colors, a strict 8 px spacing grid,
    native typography, and immediate interaction states keep it crisp.

TECHNICAL NOTES
    Gameplay is separated from rendering and can be tested without a display.
    The simulation uses time-based movement with interpolated rendering.
    Saves are validated, written atomically, and stored beside this script.
    Audio is synthesized with the standard library. No assets are required.
    macOS uses afplay, Windows uses winsound, and Linux tries paplay or aplay.
"""

import colorsys
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
import tkinter as tk
import tkinter.font as tkfont
import wave
from array import array
from functools import lru_cache

try:
    import winsound
except ImportError:
    winsound = None


# ---------------------------------------------------------------------------
# Layout and visual system
# ---------------------------------------------------------------------------

CELL = 30
COLS, ROWS = 28, 20
TOP = 72
BOTTOM = 42
W = COLS * CELL
H = TOP + ROWS * CELL + BOTTOM

# All interface measurements are multiples of this unit.
SPACE = 8

BG = "#121410"
PANEL = "#1b1e19"
PANEL_ACTIVE = "#e8eadf"
GRID = "#252a22"
GRID_HIGH = "#373e32"
LINE = "#3b4136"
LINE_HIGH = "#69735d"
TEXT = "#f0f1e8"
TEXT_DARK = "#171a14"
MUTED = "#a2aa96"
MUTED_HIGH = "#c5cbbd"
DANGER = "#ff7058"
GOLD = "#f0c75e"

# name, head, body, tail/accent, food
THEMES = (
    ("ORCHARD", "#f2f4df", "#b8d879", "#688d45", "#ff7058"),
    ("SIGNAL", "#fff4d7", "#efbd59", "#9a682d", "#67cfe1"),
    ("GLACIER", "#eef9f6", "#72cbbb", "#397d78", "#ff9470"),
    ("EMBER", "#fff0dd", "#e98b62", "#964b3c", "#b8d879"),
)

DIFFS = {
    "Easy": (185.0, 100.0),
    "Normal": (140.0, 62.0),
    "Hard": (100.0, 43.0),
}
WALLS = ("Solid", "Wrap-around")

POWER = {
    "star": (GOLD, "*", 0.0),
    "slow": ("#78d8ed", "S", 6.0),
    "ghost": ("#d5b4ef", "G", 5.0),
}

DIRECTIONS = {
    "Up": (0, -1), "w": (0, -1),
    "Down": (0, 1), "s": (0, 1),
    "Left": (-1, 0), "a": (-1, 0),
    "Right": (1, 0), "d": (1, 0),
}

# Snake skins. "style" picks the pattern renderer in SnakeApp.draw_skin.
# head / body / dark / light / band / glow are colors, head_mark is the stripe on the head,
# eye is (eye color, pupil color) for dark heads.
SKINS = (
    {"name": "CLASSIC", "style": "theme"},
    {"name": "PYTHON", "style": "blotch", "head": "#9fbe5e", "body": "#5c8a38",
     "dark": "#27401a", "light": "#d3e8a0", "head_mark": "#27401a"},
    {"name": "CORAL", "style": "coral", "head": "#3a3430", "body": "#d93a2b",
     "band": "#f3d54a", "dark": "#3a3430", "head_mark": "#f3d54a",
     "eye": ("#f0f1e8", "#121410")},
    {"name": "ZEBRA", "style": "zebra", "head": "#f4f4ee", "body": "#f0f0e8",
     "dark": "#3d3d39", "head_mark": "#3d3d39"},
    {"name": "CANDY", "style": "candy", "head": "#ffd9ea", "body": "#ff7eb6",
     "band": "#ffffff", "head_mark": "#ffffff"},
    {"name": "RAINBOW", "style": "rainbow"},
    {"name": "ELECTRIC", "style": "pulse", "head": "#dffcff", "body": "#0e5870",
     "glow": "#4eefff", "head_mark": "#4eefff"},
    {"name": "LAVA", "style": "lava", "head": "#fff1b8"},
    {"name": "GALAXY", "style": "galaxy", "head": "#3a3a8a", "body": "#1a1c4c",
     "light": "#cfd0ff", "head_mark": "#cfd0ff", "eye": ("#f0f1e8", "#121410")},
    {"name": "ROYAL", "style": "blotch", "head": "#f0c75e", "body": "#d9a526",
     "dark": "#6e3f10", "light": "#fff0b0", "head_mark": "#6e3f10", "blotch_every": 1},
)
SKIN_NAMES = tuple(skin["name"] for skin in SKINS)
SKIN_COLUMNS = 2
SKIN_Y0 = 226
SKIN_DY = 60
SKIN_CELL_W = (W - 248) // 2 - 8


def skin_by_name(name):
    for skin in SKINS:
        if skin["name"] == name:
            return skin
    return SKINS[0]


def skin_cell_rect(index):
    column, row = index % SKIN_COLUMNS, index // SKIN_COLUMNS
    x0 = 124 + column * (SKIN_CELL_W + 16)
    y = SKIN_Y0 + row * SKIN_DY
    return x0, y - 26, x0 + SKIN_CELL_W, y + 26


COMBO_WINDOW = 2.5
FOOD_PER_LEVEL = 5
MAX_OBSTACLES = 18
COUNTDOWN_SECONDS = 3.2

MENU_ITEMS = ("play", "difficulty", "walls", "skin", "sound", "options", "scores", "quit")
MENU_Y0 = 230
MENU_DY = 46
OPTION_ITEMS = ("sound", "motion", "grid", "contrast", "back")
OPTION_Y0 = 228
OPTION_DY = 48

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SCORE_FILE = os.path.join(BASE_DIR, "snake_scores.json")
SETTINGS_FILE = os.path.join(BASE_DIR, "snake_settings.json")


# ---------------------------------------------------------------------------
# Small utilities
# ---------------------------------------------------------------------------

def clamp(value, low, high):
    return max(low, min(high, value))


def lerp(a, b, amount):
    return a + (b - a) * amount


def rgb(color):
    return tuple(int(color[i:i + 2], 16) for i in (1, 3, 5))


@lru_cache(maxsize=4096)
def mix_cached(first, second, steps):
    """Mix two hex colors at a quantized, cache-friendly step."""
    amount = steps / 32.0
    a, b = rgb(first), rgb(second)
    return "#%02x%02x%02x" % tuple(
        int(a[i] + (b[i] - a[i]) * amount) for i in range(3)
    )


def mix(first, second, amount):
    return mix_cached(first, second, int(clamp(amount, 0.0, 1.0) * 32))


def valid_score(value):
    # bool is an int subclass, so exclude it explicitly.
    return isinstance(value, int) and not isinstance(value, bool) and 0 <= value <= 999999999


def read_json_object(path):
    """Read a JSON object without allowing malformed data to reach the UI."""
    try:
        with open(path, "r", encoding="utf-8") as handle:
            value = json.load(handle)
        return value if isinstance(value, dict) else {}
    except (OSError, ValueError, TypeError):
        return {}


def write_json_atomic(path, value):
    """Write via a sibling temporary file so an interruption cannot corrupt saves."""
    temporary = path + ".tmp"
    with open(temporary, "w", encoding="utf-8") as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, path)


def choose_font(available, preferences, fallback):
    for name in preferences:
        if name in available:
            return name
    return fallback


# ---------------------------------------------------------------------------
# Pure gameplay model
# ---------------------------------------------------------------------------

class SnakeModel:
    """Rules and simulation only. This class never imports or touches tkinter."""

    def __init__(self, difficulty="Normal", walls="Solid", rng=None):
        if difficulty not in DIFFS:
            difficulty = "Normal"
        if walls not in WALLS:
            walls = "Solid"
        self.difficulty = difficulty
        self.walls = walls
        self.rng = rng or random.Random()
        self.reset()

    @property
    def key(self):
        return "%s|%s" % (self.difficulty, self.walls)

    @property
    def theme(self):
        return THEMES[(self.level - 1) % len(THEMES)]

    def reset(self):
        cx, cy = COLS // 2, ROWS // 2
        self.snake = [(cx, cy), (cx - 1, cy), (cx - 2, cy)]
        self.previous = self.snake[:]
        self.direction = (1, 0)
        self.queue = []
        self.score = 0
        self.eaten = 0
        self.level = 1
        self.combo = 0
        self.max_combo = 0
        self.last_eat = -100.0
        self.obstacles = set()
        self.food = None
        self.powerup = None
        self.effects = {}
        self.elapsed = 0.0
        self.accumulator = 0.0
        self.countdown_left = COUNTDOWN_SECONDS
        self.state = "countdown"
        self.won = False
        self.events = []
        self.food = self.free_cell()
        self.food_born = 0.0

    def emit(self, kind, position=None, value=None):
        self.events.append((kind, position, value))

    def active(self, name):
        return self.effects.get(name, 0.0) > self.elapsed

    def remaining(self, name):
        return max(0.0, self.effects.get(name, 0.0) - self.elapsed)

    def delay(self):
        starting, fastest = DIFFS[self.difficulty]
        value = max(fastest, starting - self.eaten * 3.25)
        return value * (1.7 if self.active("slow") else 1.0)

    def turn(self, new_direction):
        """Queue at most two legal turns; reject reversals and redundant input."""
        if self.state not in ("play", "countdown"):
            return False
        previous = self.queue[-1] if self.queue else self.direction
        reverse = (new_direction[0] + previous[0], new_direction[1] + previous[1]) == (0, 0)
        if new_direction == previous or reverse or len(self.queue) >= 2:
            return False
        self.queue.append(new_direction)
        return True

    def toggle_pause(self):
        if self.state == "play":
            self.state = "paused"
        elif self.state == "paused":
            self.state = "play"
        else:
            return False
        return True

    def skip_countdown(self):
        if self.state == "countdown":
            self.countdown_left = 0.0
            self.state = "play"
            self.accumulator = 0.0
            self.emit("go")
            return True
        return False

    def free_cells(self):
        occupied = set(self.snake) | self.obstacles
        if self.food is not None:
            occupied.add(self.food)
        if self.powerup is not None:
            occupied.add(self.powerup["pos"])
        return [
            (x, y)
            for y in range(ROWS)
            for x in range(COLS)
            if (x, y) not in occupied
        ]

    def free_cell(self, distance=0):
        """Choose a free cell, falling back if the distance filter is too strict."""
        free = self.free_cells()
        if not free:
            return None
        if distance:
            hx, hy = self.snake[0]
            distant = [p for p in free if abs(p[0] - hx) + abs(p[1] - hy) >= distance]
            if distant:
                free = distant
        return self.rng.choice(free)

    def board_connected(self, extra_obstacle=None):
        """Verify that obstacles cannot seal off part of the board."""
        blocked = self.obstacles
        if extra_obstacle is not None:
            blocked = blocked | {extra_obstacle}
        start = self.snake[0]
        if start in blocked:
            return False
        seen = {start}
        pending = [start]
        while pending:
            x, y = pending.pop()
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                point = (nx, ny)
                if self.walls == "Wrap-around":
                    nx, ny = nx % COLS, ny % ROWS
                    point = (nx, ny)
                if not (0 <= nx < COLS and 0 <= ny < ROWS):
                    continue
                if point not in blocked and point not in seen:
                    seen.add(point)
                    pending.append(point)
        reachable_floor = COLS * ROWS - len(blocked)
        return len(seen) == reachable_floor

    def add_obstacles(self, count=2):
        """Place sparse obstacles with clearance and a full connectivity check."""
        for _ in range(count):
            if len(self.obstacles) >= MAX_OBSTACLES:
                break
            candidates = self.free_cells()
            hx, hy = self.snake[0]
            self.rng.shuffle(candidates)
            candidates.sort(
                key=lambda p: -1 if abs(p[0] - hx) + abs(p[1] - hy) >= 6 else 0
            )
            placed = False
            for candidate in candidates:
                x, y = candidate
                # Preserve breathing room and avoid solid two-cell blocks.
                if any((x + dx, y + dy) in self.obstacles
                       for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                    continue
                if self.board_connected(candidate):
                    self.obstacles.add(candidate)
                    placed = True
                    break
            if not placed:
                break

    def update(self, dt):
        """Advance the simulation using seconds, independent of rendering rate."""
        if dt <= 0.0 or self.state not in ("countdown", "play"):
            return
        dt = min(dt, 0.10)
        if self.state == "countdown":
            self.countdown_left -= dt
            if self.countdown_left <= 0.0:
                self.skip_countdown()
            return

        self.elapsed += dt
        if self.powerup is not None:
            if self.elapsed - self.powerup["born"] >= self.powerup["life"]:
                self.powerup = None

        self.accumulator += dt * 1000.0
        steps = 0
        while self.accumulator >= self.delay() and self.state == "play" and steps < 8:
            interval = self.delay()
            self.accumulator -= interval
            self.step()
            steps += 1
        # Never allow a stalled frame to create an unbounded movement spiral.
        if steps == 8:
            self.accumulator = min(self.accumulator, self.delay())

    def step(self):
        if self.state != "play":
            return
        if self.queue:
            self.direction = self.queue.pop(0)

        old = self.snake[:]
        hx, hy = old[0]
        dx, dy = self.direction
        nx, ny = hx + dx, hy + dy
        ghost = self.active("ghost")
        outside = not (0 <= nx < COLS and 0 <= ny < ROWS)
        if self.walls == "Wrap-around" or (ghost and outside):
            nx, ny = nx % COLS, ny % ROWS
            outside = False
        head = (nx, ny)

        ate = head == self.food
        # With no growth, the vacating tail cell is legal to enter.
        body_to_check = old if ate else old[:-1]
        collision = (head in body_to_check or head in self.obstacles) and not ghost
        if outside or collision:
            self.finish(won=False, position=head)
            return

        self.previous = old + ([old[-1]] if ate else [])
        self.snake = [head] + (old if ate else old[:-1])

        if ate:
            self.on_eat(head)
            if self.state != "play":
                return
        if self.powerup is not None and head == self.powerup["pos"]:
            self.on_powerup(head)

    def on_eat(self, head):
        self.eaten += 1
        if self.elapsed - self.last_eat < COMBO_WINDOW:
            self.combo = min(5, self.combo + 1)
        else:
            self.combo = 1
        self.max_combo = max(self.max_combo, self.combo)
        self.last_eat = self.elapsed
        self.score += self.combo
        self.emit("eat", head, self.combo)
        self.food = self.free_cell()
        self.food_born = self.elapsed
        if self.food is None:
            self.finish(won=True, position=head)
            return
        if self.eaten % FOOD_PER_LEVEL == 0:
            self.level += 1
            self.add_obstacles(2)
            self.emit("level", head, self.level)
        elif self.powerup is None and self.rng.random() < 0.30:
            kind = self.rng.choices(("star", "slow", "ghost"), weights=(3, 2, 2), k=1)[0]
            position = self.free_cell(distance=4)
            if position is not None:
                self.powerup = {
                    "kind": kind,
                    "pos": position,
                    "born": self.elapsed,
                    "life": 8.0,
                }

    def on_powerup(self, head):
        power = self.powerup
        self.powerup = None
        kind = power["kind"]
        if kind == "star":
            self.score += 5
        else:
            self.effects[kind] = self.elapsed + POWER[kind][2]
        self.emit("power", head, kind)

    def finish(self, won=False, position=None):
        if self.state == "over":
            return
        self.state = "over"
        self.won = won
        self.queue = []
        self.emit("win" if won else "death", position, won)

    def interpolated_points(self, amount):
        """Positions in cell coordinates, including a growth-aware tail."""
        amount = clamp(amount, 0.0, 1.0)
        points = []
        old_length = len(self.previous)
        for index, current in enumerate(self.snake):
            if index == 0:
                previous = (current[0] - self.direction[0], current[1] - self.direction[1])
            elif index < old_length:
                previous = self.previous[index]
            else:
                previous = current
            if abs(previous[0] - current[0]) > 1 or abs(previous[1] - current[1]) > 1:
                previous = current
            points.append((
                lerp(previous[0], current[0], amount),
                lerp(previous[1], current[1], amount),
            ))
        return points


# ---------------------------------------------------------------------------
# Dependency-free synthesized sound
# ---------------------------------------------------------------------------

class SoundEngine:
    """Small PCM synth with platform players; all failures disable audio safely."""

    def __init__(self):
        if sys.platform == "darwin":
            self.command = shutil.which("afplay")
        elif os.name == "nt" and winsound is not None:
            self.command = "winsound"
        else:
            self.command = shutil.which("paplay") or shutil.which("aplay")
        self.directory = os.path.join(tempfile.gettempdir(), "snake_field_audio")
        self.files = {}
        self.processes = []
        self.failed = False

    @property
    def available(self):
        return bool(self.command) and not self.failed

    def write_tone(self, name, notes):
        """Create a soft square/sine hybrid with a short attack and decay."""
        rate = 22050
        samples = array("h")
        for frequency, duration in notes:
            count = int(rate * duration)
            for index in range(count):
                position = index / rate
                progress = index / max(1, count)
                attack = min(1.0, index / max(1.0, rate * 0.004))
                envelope = attack * (1.0 - progress) ** 1.6
                tone = math.sin(math.tau * frequency * position)
                tone += 0.22 * math.sin(math.tau * frequency * 2.0 * position)
                sample = int(11200 * envelope * tone)
                samples.append(clamp(sample, -32767, 32767))
            samples.extend([0] * int(rate * 0.012))
        if sys.byteorder != "little":
            samples.byteswap()
        os.makedirs(self.directory, exist_ok=True)
        path = os.path.join(self.directory, name + ".wav")
        with wave.open(path, "wb") as output:
            output.setnchannels(1)
            output.setsampwidth(2)
            output.setframerate(rate)
            output.writeframes(samples.tobytes())
        return path

    def ensure_files(self):
        definitions = {
            "select": ((660, 0.035),),
            "eat": ((720, 0.045),),
            "power": ((660, 0.055), (880, 0.055), (1175, 0.10)),
            "level": ((440, 0.06), (660, 0.06), (990, 0.12)),
            "death": ((280, 0.12), (190, 0.16), (120, 0.20)),
            "win": ((523, 0.09), (659, 0.09), (784, 0.09), (1047, 0.22)),
        }
        for name, notes in definitions.items():
            if name not in self.files:
                self.files[name] = self.write_tone(name, notes)

    def play(self, name):
        if not self.available:
            return
        try:
            self.ensure_files()
            path = self.files[name]
            self.processes = [p for p in self.processes if p.poll() is None]
            if self.command == "winsound":
                flags = winsound.SND_FILENAME | winsound.SND_ASYNC
                winsound.PlaySound(path, flags)
            else:
                if len(self.processes) >= 3:
                    return
                process = subprocess.Popen(
                    [self.command, path],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
                self.processes.append(process)
        except (OSError, RuntimeError, AttributeError):
            self.failed = True

    def close(self):
        for process in self.processes:
            if process.poll() is None:
                try:
                    process.terminate()
                except OSError:
                    pass
        self.processes = []


# ---------------------------------------------------------------------------
# Canvas adapter
# ---------------------------------------------------------------------------

class TaggedCanvas:
    """Give every newly created canvas item the active rendering-layer tag."""

    def __init__(self, canvas):
        self.canvas = canvas
        self.tag = "dynamic"

    def __getattr__(self, name):
        method = getattr(self.canvas, name)
        if name.startswith("create_"):
            def wrapped(*args, **kwargs):
                kwargs.setdefault("tags", self.tag)
                return method(*args, **kwargs)
            return wrapped
        return method


# ---------------------------------------------------------------------------
# Application and rendering
# ---------------------------------------------------------------------------

class SnakeApp:
    def __init__(self, root):
        self.root = root
        root.title("Snake: Field Edition")
        root.resizable(False, False)
        root.configure(bg=BG)
        self.canvas = tk.Canvas(
            root, width=W, height=H, bg=BG,
            highlightthickness=0, bd=0, cursor="arrow",
        )
        self.canvas.pack()
        self.c = TaggedCanvas(self.canvas)

        families = set(tkfont.families(root))
        self.font_ui = choose_font(
            families,
            ("Avenir Next", "Segoe UI", "Helvetica Neue", "DejaVu Sans"),
            "TkDefaultFont",
        )
        self.font_display = choose_font(
            families,
            ("Avenir Next Condensed", "Bahnschrift", "Arial Narrow", "DejaVu Sans Condensed"),
            self.font_ui,
        )
        self.font_mono = choose_font(
            families,
            ("Menlo", "Consolas", "DejaVu Sans Mono", "Courier New"),
            "TkFixedFont",
        )

        self.settings = self.load_settings()
        self.scores = self.load_scores()
        self.storage_warning = ""
        self.audio = SoundEngine()
        self.model = SnakeModel(self.settings["difficulty"], self.settings["walls"])
        self.screen = "menu"
        self.selection = 0
        self.option_selection = 0
        self.clock = 0.0
        self.previous_frame = time.perf_counter()
        self.after_id = None
        self.particles = []
        self.floaters = []
        self.shake_remaining = 0.0
        self.shake_duration = 0.35
        self.current_shift = (0.0, 0.0)
        self.static_key = None
        self.new_best = False
        self.finish_recorded = False
        self.closing = False

        root.bind("<Key>", self.on_key)
        self.canvas.bind("<Button-1>", self.on_click)
        self.canvas.bind("<Motion>", self.on_motion)
        root.protocol("WM_DELETE_WINDOW", self.quit)
        self.canvas.focus_set()
        self.frame()

    # ------------------------------------------------------------------ data

    def load_scores(self):
        raw = read_json_object(SCORE_FILE)
        valid_keys = {"%s|%s" % (d, w) for d in DIFFS for w in WALLS}
        return {key: value for key, value in raw.items()
                if key in valid_keys and valid_score(value)}

    def load_settings(self):
        raw = read_json_object(SETTINGS_FILE)
        return {
            "difficulty": raw.get("difficulty") if raw.get("difficulty") in DIFFS else "Normal",
            "walls": raw.get("walls") if raw.get("walls") in WALLS else "Solid",
            "skin": raw.get("skin") if raw.get("skin") in SKIN_NAMES else "CLASSIC",
            "sound": raw.get("sound", True) is not False,
            "reduced_motion": raw.get("reduced_motion", False) is True,
            "grid": raw.get("grid", True) is not False,
            "high_contrast": raw.get("high_contrast", False) is True,
        }

    def save_settings(self):
        try:
            write_json_atomic(SETTINGS_FILE, self.settings)
        except OSError:
            self.storage_warning = "Settings could not be saved"

    def save_scores(self):
        try:
            write_json_atomic(SCORE_FILE, self.scores)
        except OSError:
            self.storage_warning = "Scores could not be saved"

    @property
    def best(self):
        return self.scores.get(self.model.key, 0)

    def play_sound(self, name):
        if self.settings["sound"]:
            self.audio.play(name)

    def cycle(self, name, step):
        if name == "difficulty":
            values = list(DIFFS)
        elif name == "walls":
            values = list(WALLS)
        else:
            values = list(SKIN_NAMES)
        current = self.settings[name]
        self.settings[name] = values[(values.index(current) + step) % len(values)]
        self.model.difficulty = self.settings["difficulty"]
        self.model.walls = self.settings["walls"]
        self.save_settings()
        self.static_key = None
        self.play_sound("select")

    def toggle_setting(self, name):
        self.settings[name] = not self.settings[name]
        self.save_settings()
        self.static_key = None
        if name == "sound" and self.settings["sound"]:
            self.play_sound("select")

    # -------------------------------------------------------------- lifecycle

    def start_game(self):
        self.model = SnakeModel(
            self.settings["difficulty"], self.settings["walls"]
        )
        self.screen = "game"
        self.new_best = False
        self.finish_recorded = False
        self.particles = []
        self.floaters = []
        self.shake_remaining = 0.0
        self.static_key = None
        self.previous_frame = time.perf_counter()
        self.play_sound("select")

    def show_menu(self):
        self.screen = "menu"
        self.selection = 0
        self.particles = []
        self.floaters = []
        self.shake_remaining = 0.0
        self.static_key = None

    def show_options(self):
        self.screen = "options"
        self.option_selection = 0
        self.static_key = None

    def show_scores(self):
        self.screen = "scores"
        self.static_key = None

    def show_skins(self):
        self.screen = "skins"
        self.static_key = None

    def skin_index(self):
        return SKIN_NAMES.index(self.settings["skin"])

    def set_skin(self, index):
        index %= len(SKINS)
        if SKINS[index]["name"] != self.settings["skin"]:
            self.settings["skin"] = SKINS[index]["name"]
            self.save_settings()
            self.play_sound("select")

    def quit(self):
        if self.closing:
            return
        self.closing = True
        if self.after_id is not None:
            try:
                self.root.after_cancel(self.after_id)
            except tk.TclError:
                pass
        self.audio.close()
        self.root.destroy()

    def record_finish(self):
        if self.finish_recorded:
            return
        self.finish_recorded = True
        self.new_best = self.model.score > self.best and self.model.score > 0
        if self.new_best:
            self.scores[self.model.key] = self.model.score
            self.save_scores()

    # ---------------------------------------------------------------- effects

    def burst(self, position, color, count=14, speed=5.0, lifetime=(0.3, 0.7)):
        if self.settings["reduced_motion"]:
            count = min(count, 3)
            speed *= 0.35
        count = min(count, max(0, 120 - len(self.particles)))
        x, y = position
        for _ in range(count):
            angle = random.random() * math.tau
            velocity = speed * random.uniform(0.35, 1.0)
            life = random.uniform(*lifetime)
            self.particles.append([
                x, y,
                math.cos(angle) * velocity, math.sin(angle) * velocity,
                life, life, color, random.uniform(2.0, 4.5),
            ])

    def float_text(self, position, text, color, duration=1.0):
        self.floaters.append([position[0], position[1], text, duration, duration, color])

    def process_events(self):
        for kind, position, value in self.model.events:
            theme = self.model.theme
            if kind == "eat":
                label = "+%d" % value
                if value > 1:
                    label += "  x%d" % value
                self.float_text(position, label, theme[4])
                self.burst(position, theme[4], 14, 5.5)
                self.play_sound("eat")
            elif kind == "power":
                color = POWER[value][0]
                text = "+5  STAR" if value == "star" else value.upper()
                self.float_text(position, text, color, 1.2)
                self.burst(position, color, 24, 7.0)
                self.play_sound("power")
            elif kind == "level":
                self.float_text((COLS / 2 - 2.0, ROWS / 2 - 3), "LEVEL %d" % value, theme[2], 1.4)
                self.burst(position, theme[2], 24, 7.0)
                self.play_sound("level")
                self.static_key = None
            elif kind in ("death", "win"):
                self.record_finish()
                if not self.settings["reduced_motion"]:
                    self.shake_remaining = self.shake_duration if kind == "death" else 0.0
                color = theme[2] if kind == "death" else GOLD
                for index, cell in enumerate(self.model.snake):
                    if index % 2 == 0:
                        self.burst(cell, color, 4, 5.0, (0.45, 0.9))
                self.play_sound(kind)
            elif kind == "go":
                self.play_sound("select")
        self.model.events = []

    def update_effects(self, dt):
        for particle in self.particles:
            particle[0] += particle[2] * dt
            particle[1] += particle[3] * dt
            particle[2] *= 0.965
            particle[3] *= 0.965
            particle[4] -= dt
        self.particles = [p for p in self.particles if p[4] > 0]
        for floater in self.floaters:
            floater[1] -= 1.6 * dt
            floater[3] -= dt
        self.floaters = [f for f in self.floaters if f[3] > 0]

    # ------------------------------------------------------------------ frame

    def frame(self):
        if self.closing:
            return
        now = time.perf_counter()
        dt = clamp(now - self.previous_frame, 0.0, 0.05)
        self.previous_frame = now
        self.clock += dt

        if self.screen == "game":
            self.model.update(dt)
            self.process_events()
        if not (self.screen == "game" and self.model.state == "paused"):
            self.update_effects(dt)
        if self.shake_remaining > 0.0:
            self.shake_remaining = max(0.0, self.shake_remaining - dt)

        self.canvas.delete("dynamic")
        self.canvas.delete("hud")
        if self.screen == "game":
            # Paused keeps the in-between position so resuming does not jump.
            if self.model.state in ("play", "paused"):
                amount = clamp(self.model.accumulator / self.model.delay(), 0.0, 1.0)
            else:
                amount = 1.0
            self.draw_game(amount)
        elif self.screen == "menu":
            self.draw_menu()
        elif self.screen == "options":
            self.draw_options()
        elif self.screen == "skins":
            self.draw_skins()
        else:
            self.draw_scores()

        elapsed_ms = (time.perf_counter() - now) * 1000.0
        self.after_id = self.root.after(max(1, int(16 - elapsed_ms)), self.frame)

    # --------------------------------------------------------------- base draw

    def point(self, x, y):
        return (x + 0.5) * CELL, TOP + (y + 0.5) * CELL

    @property
    def line_color(self):
        return LINE_HIGH if self.settings["high_contrast"] else LINE

    @property
    def muted_color(self):
        return MUTED_HIGH if self.settings["high_contrast"] else MUTED

    def text(self, x, y, value, size=14, color=TEXT, font=None,
             anchor="center", weight="normal"):
        family = font or self.font_ui
        return self.c.create_text(
            x, y, text=value, fill=color, anchor=anchor,
            font=(family, size, weight),
        )

    def ensure_static(self, key, builder):
        if key == self.static_key:
            return
        self.canvas.delete("static")
        self.canvas.move("dynamic", -self.current_shift[0], -self.current_shift[1])
        self.current_shift = (0.0, 0.0)
        self.c.tag = "static"
        builder()
        self.canvas.tag_lower("static")
        self.static_key = key

    def draw_grid(self, accent=None):
        if self.settings["grid"]:
            color = GRID_HIGH if self.settings["high_contrast"] else GRID
            for column in range(COLS + 1):
                x = column * CELL
                self.c.create_line(x, TOP, x, TOP + ROWS * CELL, fill=color)
            for row in range(ROWS + 1):
                y = TOP + row * CELL
                self.c.create_line(0, y, W, y, fill=color)
        if accent:
            self.c.create_rectangle(
                1, TOP + 1, W - 1, TOP + ROWS * CELL - 1,
                outline=mix(self.line_color, accent, 0.30), width=2,
            )

    # --------------------------------------------------------------- game draw

    def draw_board_static(self):
        self.draw_grid(self.model.theme[2])
        if self.settings["walls"] == "Solid":
            self.c.create_rectangle(
                3, TOP + 3, W - 3, TOP + ROWS * CELL - 3,
                outline=self.line_color, width=2,
            )
        else:
            # Gate marks communicate connected edges without decorative clutter.
            for x in range(CELL, W, CELL * 3):
                self.c.create_line(x, TOP + 2, x + CELL, TOP + 2, fill=self.model.theme[2], width=2)
                self.c.create_line(x, TOP + ROWS * CELL - 2, x + CELL,
                                   TOP + ROWS * CELL - 2, fill=self.model.theme[2], width=2)
        for x, y in sorted(self.model.obstacles):
            px, py = self.point(x, y)
            radius = CELL * 0.43
            self.c.create_rectangle(
                px - radius, py - radius, px + radius, py + radius,
                fill=mix(BG, DANGER, 0.18), outline=DANGER, width=2,
            )
            self.c.create_line(px - radius + 5, py - radius + 5,
                               px + radius - 5, py + radius - 5, fill=DANGER, width=2)
            self.c.create_line(px - radius + 5, py + radius - 5,
                               px + radius - 5, py - radius + 5, fill=DANGER, width=2)

    def split_ribbon(self, points):
        """Split a polyline at wrap jumps. Every adjacent segment is preserved."""
        if not points:
            return []
        runs = []
        current = [points[0]]
        for index in range(1, len(points)):
            previous, point = points[index - 1], points[index]
            if abs(previous[0] - point[0]) > CELL * 1.5 or abs(previous[1] - point[1]) > CELL * 1.5:
                runs.append(current)
                current = [point]
            else:
                current.append(point)
        runs.append(current)
        return runs

    def draw_ribbon(self, points, color, width):
        for run in self.split_ribbon(points):
            if len(run) == 1:
                x, y = run[0]
                radius = width * 0.5
                self.c.create_oval(x - radius, y - radius, x + radius, y + radius,
                                   fill=color, outline="")
                continue
            coordinates = [value for point in run for value in point]
            # A dark casing gives separation from grid lines without fake glow.
            self.c.create_line(
                *coordinates, fill=BG, width=int(width + 4),
                capstyle="round", joinstyle="round",
            )
            self.c.create_line(
                *coordinates, fill=color, width=int(width),
                capstyle="round", joinstyle="round",
            )
        # Sparse segment marks make direction and growth readable.
        for index in range(3, len(points), 4):
            x, y = points[index]
            self.c.create_rectangle(x - 2, y - 2, x + 2, y + 2, fill=BG, outline="")

    def draw_head(self, x, y, direction, look, color, scale=1.0, mark=None, eye=None):
        radius = CELL * 0.48 * scale
        self.c.create_rectangle(
            x - radius, y - radius, x + radius, y + radius,
            fill=color, outline=BG, width=max(1, int(round(2 * scale))),
        )
        fx, fy = direction
        perpendicular_x, perpendicular_y = -fy, fx
        if mark:
            mx, my = x - fx * radius * 0.45, y - fy * radius * 0.45
            self.c.create_line(
                mx - perpendicular_x * radius * 0.92, my - perpendicular_y * radius * 0.92,
                mx + perpendicular_x * radius * 0.92, my + perpendicular_y * radius * 0.92,
                fill=mark, width=max(2, int(3 * scale)), capstyle="butt",
            )
        eye_color, pupil_color = eye or (TEXT_DARK, TEXT)
        half, pupil = 4 * scale, 1.5 * scale
        for side in (-1, 1):
            eye_x = x + fx * CELL * 0.16 * scale + perpendicular_x * side * CELL * 0.20 * scale
            eye_y = y + fy * CELL * 0.16 * scale + perpendicular_y * side * CELL * 0.20 * scale
            self.c.create_rectangle(eye_x - half, eye_y - half, eye_x + half, eye_y + half,
                                    fill=eye_color, outline="")
            dx, dy = look[0] - eye_x, look[1] - eye_y
            length = math.hypot(dx, dy) or 1.0
            pupil_x = eye_x + dx / length * 1.8 * scale
            pupil_y = eye_y + dy / length * 1.8 * scale
            self.c.create_rectangle(pupil_x - pupil, pupil_y - pupil,
                                    pupil_x + pupil, pupil_y + pupil, fill=pupil_color, outline="")
        if not self.settings["reduced_motion"] and int(self.clock * 2.2) % 5 == 0:
            start_x, start_y = x + fx * radius, y + fy * radius
            end_x, end_y = x + fx * radius * 1.65, y + fy * radius * 1.65
            self.c.create_line(start_x, start_y, end_x, end_y, fill=DANGER, width=2)
            for side in (-1, 1):
                self.c.create_line(
                    end_x, end_y,
                    end_x + fx * 3 * scale + perpendicular_x * side * 3 * scale,
                    end_y + fy * 3 * scale + perpendicular_y * side * 3 * scale,
                    fill=DANGER, width=2,
                )

    # ------------------------------------------------------------------ skins

    def index_runs(self, points):
        """Like split_ribbon, but every run remembers its first index in the snake."""
        if not points:
            return []
        runs, start, current = [], 0, [points[0]]
        for index in range(1, len(points)):
            previous, point = points[index - 1], points[index]
            if abs(previous[0] - point[0]) > CELL * 1.5 or abs(previous[1] - point[1]) > CELL * 1.5:
                runs.append((start, current))
                start, current = index, [point]
            else:
                current.append(point)
        runs.append((start, current))
        return runs

    def skin_gradient(self, skin, fraction, t):
        """Color along the body for the gradient skins (0 = head, 1 = tail)."""
        if skin["style"] == "rainbow":
            red, green, blue = colorsys.hsv_to_rgb((fraction * 0.85 - t * 0.25) % 1.0, 0.62, 0.96)
            return "#%02x%02x%02x" % (int(red * 255), int(green * 255), int(blue * 255))
        hot, middle, cool = "#ffc94d", "#e8481f", "#6a140c"
        if fraction < 0.5:
            return mix(hot, middle, fraction / 0.5)
        return mix(middle, cool, (fraction - 0.5) / 0.5)

    def draw_skin(self, points, skin, width, spacing, tone=None, theme=None, t=0.0):
        """Draw the snake body with a skin. Returns what draw_head needs.

        points  - pixel positions, head first
        spacing - pixel distance between neighbouring points (patterns scale with it)
        tone    - function that recolors everything (dead / ghost / won states)
        """
        tone = tone or (lambda color: color)
        theme = theme or THEMES[0]
        style = skin["style"]
        if style == "theme":
            self.draw_ribbon(points, tone(theme[2]), width)
            return {"head": tone(theme[1]), "mark": None, "eye": None}

        n = len(points)
        runs = self.index_runs(points)
        step = max(1, int(round(width * 1.2 / max(1.0, spacing))))
        pitch = spacing * step
        half = width * 0.5
        gradient = style in ("rainbow", "lava")

        # dark casing keeps the body readable on top of grid lines
        for start, run in runs:
            if len(run) > 1:
                self.c.create_line(*[v for p in run for v in p], fill=BG, width=int(width + 4),
                                   capstyle="round", joinstyle="round")

        # base color
        if gradient:
            chunk = max(2, n // 14)
            pieces = []
            for start, run in runs:
                if len(run) == 1:
                    pieces.append((start, run, 0))
                    continue
                for j in range(0, len(run) - 1, chunk):
                    pieces.append((start + j, run[j:j + chunk + 1], chunk))
            for first, run, length in reversed(pieces):
                color = tone(self.skin_gradient(skin, (first + length / 2) / max(1, n - 1), t))
                if len(run) == 1:
                    x, y = run[0]
                    self.c.create_oval(x - half, y - half, x + half, y + half, fill=color, outline="")
                else:
                    self.c.create_line(*[v for p in run for v in p], fill=color, width=int(width),
                                       capstyle="round", joinstyle="round")
        else:
            body = tone(skin["body"])
            for start, run in runs:
                if len(run) == 1:
                    x, y = run[0]
                    self.c.create_oval(x - half, y - half, x + half, y + half, fill=body, outline="")
                else:
                    self.c.create_line(*[v for p in run for v in p], fill=body, width=int(width),
                                       capstyle="round", joinstyle="round")

        def usable(i):
            """False at wrap jumps, where a pattern mark would be drawn across the board."""
            for a, b in ((i - 1, i), (i, i + 1)):
                if 0 <= a < n and 0 <= b < n:
                    pa, pb = points[a], points[b]
                    if abs(pa[0] - pb[0]) > CELL * 1.5 or abs(pa[1] - pb[1]) > CELL * 1.5:
                        return False
            return True

        def frame_at(i):
            a, b = points[max(0, i - 1)], points[min(n - 1, i + 1)]
            dx, dy = b[0] - a[0], b[1] - a[1]
            length = math.hypot(dx, dy)
            if length < 1e-6:
                return 1.0, 0.0, 0.0, 1.0
            return dx / length, dy / length, -dy / length, dx / length

        def band(i, thickness, color):
            tx, ty, px, py = frame_at(i)
            x, y = points[i]
            self.c.create_line(x - px * half, y - py * half, x + px * half, y + py * half,
                               fill=color, width=max(1, int(thickness)), capstyle="butt")

        marks = [i for i in range(1, n, step) if usable(i)]

        if style == "blotch":
            every = skin.get("blotch_every", 2)
            dark, light = tone(skin["dark"]), tone(skin["light"])
            dot = max(1.5, width * 0.07)
            for i in marks:
                k = (i - 1) // step
                tx, ty, px, py = frame_at(i)
                x, y = points[i]
                if k % every == 0:
                    a, b = pitch * 0.46, half * 0.70
                    self.c.create_polygon(x + tx * a, y + ty * a, x + px * b, y + py * b,
                                          x - tx * a, y - ty * a, x - px * b, y - py * b,
                                          fill=dark, outline="")
                    if every == 1:
                        self.c.create_oval(x - dot, y - dot, x + dot, y + dot, fill=light, outline="")
                else:
                    for side in (-1, 1):
                        ox, oy = x + px * side * half * 0.62, y + py * side * half * 0.62
                        self.c.create_oval(ox - dot, oy - dot, ox + dot, oy + dot, fill=light, outline="")
        elif style == "coral":
            yellow, black = tone(skin["band"]), tone(skin["dark"])
            for i in marks:
                phase = ((i - 1) // step) % 4
                if phase == 1 or phase == 3:
                    band(i, pitch * 0.20, yellow)
                elif phase == 2:
                    band(i, pitch * 0.38, black)
        elif style == "zebra":
            dark = tone(skin["dark"])
            for i in marks:
                if ((i - 1) // step) % 2 == 1:
                    band(i, pitch * 0.5, dark)
        elif style == "candy":
            white = tone(skin["band"])
            for i in marks:
                band(i, pitch * 0.22, white)
        elif style == "pulse":
            body, glow = tone(skin["body"]), tone(skin["glow"])
            for start, run in runs:
                if len(run) > 1:
                    self.c.create_line(*[v for p in run for v in p], fill=mix(body, glow, 0.5),
                                       width=max(2, int(width * 0.18)),
                                       capstyle="round", joinstyle="round")
            for phase in (0.0, 0.5):
                center = ((t * 1.6 + phase) % 1.0) * (n + 8) - 4
                for i in range(max(1, int(center - 3)), min(n, int(center + 4))):
                    if not usable(i) or not usable(i - 1):
                        continue
                    weight = 1 - abs(i - center) / 4.0
                    if weight <= 0:
                        continue
                    (x1, y1), (x2, y2) = points[i - 1], points[i]
                    self.c.create_line(x1, y1, x2, y2, fill=mix(body, glow, 0.35 + 0.65 * weight),
                                       width=max(2, int(width * 0.62 * weight)), capstyle="round")
                    self.c.create_line(x1, y1, x2, y2, fill=mix(glow, TEXT, weight),
                                       width=2, capstyle="round")
        elif style == "galaxy":
            body, light = tone(skin["body"]), tone(skin["light"])
            for i in marks:
                h = (i * 2654435761) & 0xFFFFFFFF
                lateral = (((h & 255) / 255.0) - 0.5) * width * 0.7
                along = ((((h >> 8) & 255) / 255.0) - 0.5) * pitch * 0.8
                radius = 1.3 + ((h >> 16) & 255) / 255.0 * 1.4
                glint = 0.5 + 0.5 * math.sin(t * 3.0 + i)
                tx, ty, px, py = frame_at(i)
                x = points[i][0] + px * lateral + tx * along
                y = points[i][1] + py * lateral + ty * along
                self.c.create_oval(x - radius, y - radius, x + radius, y + radius,
                                   fill=mix(body, light, 0.35 + 0.65 * glint), outline="")
        elif style == "lava":
            ember = tone("#ffe39a")
            for i in marks:
                if math.sin(t * 7.0 + i * 1.9) > 0.35:
                    tx, ty, px, py = frame_at(i)
                    off = math.sin(i * 2.3) * half * 0.45
                    x, y = points[i][0] + px * off, points[i][1] + py * off
                    self.c.create_oval(x - 2, y - 2, x + 2, y + 2, fill=ember, outline="")

        if gradient:
            head = tone(self.skin_gradient(skin, 0.0, t))
        else:
            head = tone(skin["head"])
        mark = skin.get("head_mark")
        return {"head": head, "mark": tone(mark) if mark else None, "eye": skin.get("eye")}

    def draw_skin_preview(self, head_x, y, skin, animated):
        """A short horizontal snake that wiggles when animated (menu and gallery)."""
        moving = animated and not self.settings["reduced_motion"]
        t = self.clock if moving else 0.0
        amplitude = 4.0 if moving else 3.0
        points = [(head_x - i * 12, y + amplitude * math.sin(t * 2.2 - i * 0.55)) for i in range(14)]
        info = self.draw_skin(points, skin, 13, 12.0, theme=THEMES[0], t=t)
        self.draw_head(points[0][0], points[0][1], (1, 0), (head_x + 40, y),
                       info["head"], 0.47, info["mark"], info["eye"])

    def star_points(self, x, y, radius, rotation=0.0):
        points = []
        for index in range(10):
            current_radius = radius if index % 2 == 0 else radius * 0.45
            angle = rotation + index * math.pi / 5
            points.extend((x + math.cos(angle) * current_radius,
                           y + math.sin(angle) * current_radius))
        return points

    def draw_food(self):
        if self.model.food is None:
            return
        x, y = self.point(*self.model.food)
        pulse = 0.0 if self.settings["reduced_motion"] else 0.8 * math.sin(self.clock * 5)
        radius = CELL * 0.30 + pulse
        color = self.model.theme[4]
        self.c.create_oval(x - radius, y - radius, x + radius, y + radius,
                           fill=color, outline=BG, width=2)
        self.c.create_line(x + 1, y - radius + 2, x + 4, y - radius - 4,
                           fill=self.model.theme[2], width=2)
        self.c.create_rectangle(x - 4, y - 5, x, y - 1, fill=TEXT, outline="")

    def draw_powerup(self):
        power = self.model.powerup
        if power is None:
            return
        color, letter, _ = POWER[power["kind"]]
        x, y = self.point(*power["pos"])
        fraction = clamp(1.0 - (self.model.elapsed - power["born"]) / power["life"], 0.0, 1.0)
        visible = fraction > 0.25 or self.settings["reduced_motion"] or int(self.clock * 8) % 2 == 0
        if not visible:
            return
        if power["kind"] == "star":
            rotation = 0.0 if self.settings["reduced_motion"] else self.clock * 1.6
            self.c.create_polygon(
                self.star_points(x, y, CELL * 0.45, rotation),
                fill=color, outline=TEXT, width=1,
            )
        else:
            radius = CELL * 0.40
            self.c.create_oval(x - radius, y - radius, x + radius, y + radius,
                               fill=PANEL, outline=color, width=2)
            self.text(x, y, letter, size=13, color=color, font=self.font_mono, weight="bold")
        self.c.create_arc(
            x - CELL * 0.58, y - CELL * 0.58,
            x + CELL * 0.58, y + CELL * 0.58,
            start=90, extent=360 * fraction,
            style="arc", outline=color, width=2,
        )

    def draw_game(self, amount):
        key = (
            "game", self.model.level % len(THEMES), self.settings["walls"],
            frozenset(self.model.obstacles), self.settings["grid"],
            self.settings["high_contrast"],
        )
        self.ensure_static(key, self.draw_board_static)
        self.c.tag = "dynamic"
        self.draw_food()
        self.draw_powerup()

        theme = self.model.theme
        skin = skin_by_name(self.settings["skin"])
        tone = None
        if self.model.active("ghost"):
            ghost = POWER["ghost"][0]
            tone = lambda color: mix(color, ghost, 0.6)
        if self.model.state == "over" and not self.model.won:
            tone = lambda color: mix(color, BG, 0.45)
        elif self.model.won:
            tone = lambda color: mix(color, GOLD, 0.6)

        points = [self.point(x, y) for x, y in self.model.interpolated_points(amount)]
        info = self.draw_skin(points, skin, CELL * 0.68, CELL, tone=tone, theme=theme,
                              t=self.model.elapsed)
        look = self.point(*(self.model.food or self.model.snake[0]))
        self.draw_head(points[0][0], points[0][1], self.model.direction, look,
                       info["head"], 1.0, info["mark"], info["eye"])
        self.draw_effects()
        self.draw_hud()

        self.c.tag = "hud"
        if self.model.state == "countdown":
            index = int((COUNTDOWN_SECONDS - self.model.countdown_left) / 0.8)
            value = ("3", "2", "1", "GO")[clamp(index, 0, 3)]
            self.overlay_panel(value, "GET READY", theme[2], "SPACE TO SKIP")
        elif self.model.state == "paused":
            self.overlay_panel("PAUSED", "THE BOARD IS FROZEN", TEXT, "SPACE TO CONTINUE  |  M FOR MENU")
        elif self.model.state == "over":
            title = "BOARD CLEARED" if self.model.won else "RUN ENDED"
            subtitle = "SCORE %d   |   BEST %d" % (self.model.score, max(self.best, self.model.score))
            detail = "%d FOOD   |   LEVEL %d   |   MAX COMBO x%d" % (
                self.model.eaten, self.model.level, self.model.max_combo,
            )
            if self.new_best:
                detail = "NEW BEST   |   " + detail
            self.overlay_panel(title, subtitle, GOLD if self.model.won else theme[4],
                               "R TO RETRY  |  M FOR MENU", detail)

        if not self.settings["reduced_motion"] and self.shake_remaining > 0.0:
            strength = 7.0 * self.shake_remaining / self.shake_duration
            sx, sy = random.uniform(-strength, strength), random.uniform(-strength, strength)
        else:
            sx, sy = 0.0, 0.0
        self.canvas.move("static", sx - self.current_shift[0], sy - self.current_shift[1])
        self.canvas.move("dynamic", sx, sy)
        self.current_shift = (sx, sy)

    def draw_effects(self):
        for x, y, vx, vy, life, maximum, color, size in self.particles:
            px, py = self.point(x, y)
            ratio = clamp(life / maximum, 0.0, 1.0)
            radius = max(1.0, size * ratio)
            shade = mix(BG, color, 0.35 + 0.65 * ratio)
            self.c.create_rectangle(px - radius, py - radius, px + radius, py + radius,
                                    fill=shade, outline="")
        for x, y, value, life, maximum, color in self.floaters:
            px, py = self.point(x, y)
            shade = mix(BG, color, clamp(life * 1.7, 0.0, 1.0))
            self.text(px, py, value, size=15, color=shade, font=self.font_mono, weight="bold")

    def draw_hud(self):
        self.c.tag = "hud"
        self.c.create_rectangle(0, 0, W, TOP, fill=PANEL, outline="")
        self.c.create_line(0, TOP - 1, W, TOP - 1, fill=self.line_color, width=1)
        self.text(SPACE * 2, SPACE, "SCORE", size=9, color=self.muted_color,
                  font=self.font_mono, anchor="nw", weight="bold")
        self.text(SPACE * 2, SPACE * 3, str(self.model.score), size=24, color=TEXT,
                  font=self.font_mono, anchor="nw", weight="bold")
        self.text(W - SPACE * 2, SPACE, "BEST", size=9, color=self.muted_color,
                  font=self.font_mono, anchor="ne", weight="bold")
        self.text(W - SPACE * 2, SPACE * 3, str(max(self.best, self.model.score)),
                  size=24, color=TEXT, font=self.font_mono, anchor="ne", weight="bold")
        theme = self.model.theme
        self.text(W / 2, SPACE * 2, "LEVEL %02d  /  %s" % (self.model.level, theme[0]),
                  size=15, color=theme[2], font=self.font_display, weight="bold")
        level_progress = self.model.eaten % FOOD_PER_LEVEL
        segment_width = 26
        start = W / 2 - (FOOD_PER_LEVEL * segment_width) / 2
        for index in range(FOOD_PER_LEVEL):
            x = start + index * segment_width
            self.c.create_rectangle(
                x, SPACE * 5, x + segment_width - 4, SPACE * 5 + 3,
                fill=theme[2] if index < level_progress else self.line_color, outline="",
            )

        footer_y = TOP + ROWS * CELL
        self.c.create_rectangle(0, footer_y, W, H, fill=PANEL, outline="")
        self.c.create_line(0, footer_y, W, footer_y, fill=self.line_color, width=1)
        combo_left = COMBO_WINDOW - (self.model.elapsed - self.model.last_eat)
        if combo_left > 0 and self.model.combo > 1 and self.model.state != "over":
            self.text(SPACE * 2, footer_y + BOTTOM / 2, "COMBO x%d" % self.model.combo,
                      size=12, color=theme[4], font=self.font_mono, anchor="w", weight="bold")
            self.c.create_rectangle(128, footer_y + 19, 228, footer_y + 23, fill=self.line_color, outline="")
            self.c.create_rectangle(128, footer_y + 19, 128 + 100 * combo_left / COMBO_WINDOW,
                                    footer_y + 23, fill=theme[4], outline="")
        else:
            self.text(SPACE * 2, footer_y + BOTTOM / 2, "ARROWS / WASD TO MOVE",
                      size=10, color=self.muted_color, font=self.font_mono, anchor="w")
        active = [name for name in ("slow", "ghost") if self.model.active(name)]
        if active:
            status = "   ".join("%s %.1fs" % (name.upper(), self.model.remaining(name)) for name in active)
            self.text(W - SPACE * 2, footer_y + BOTTOM / 2, status, size=11,
                      color=POWER[active[0]][0], font=self.font_mono, anchor="e", weight="bold")
        else:
            self.text(W - SPACE * 2, footer_y + BOTTOM / 2, "SPACE PAUSE  |  R RESTART  |  M MENU",
                      size=10, color=self.muted_color, font=self.font_mono, anchor="e")

    def overlay_panel(self, title, subtitle, color, hint, detail=""):
        center_x = W / 2
        center_y = TOP + ROWS * CELL / 2
        self.c.create_rectangle(center_x - 248, center_y - 104, center_x + 248, center_y + 112,
                                fill=PANEL, outline=self.line_color, width=2)
        self.c.create_line(center_x - 216, center_y - 72, center_x + 216, center_y - 72, fill=color, width=3)
        self.text(center_x, center_y - 32, title, size=34, color=color,
                  font=self.font_display, weight="bold")
        self.text(center_x, center_y + 10, subtitle, size=14, color=TEXT,
                  font=self.font_mono, weight="bold")
        if detail:
            self.text(center_x, center_y + 42, detail, size=10, color=GOLD if self.new_best else TEXT,
                      font=self.font_mono, weight="bold")
        self.text(center_x, center_y + 84, hint, size=10, color=self.muted_color,
                  font=self.font_mono)

    # ---------------------------------------------------------------- menu draw

    def draw_menu_static(self):
        self.draw_grid()
        self.c.create_line(SPACE * 4, 160, W - SPACE * 4, 160, fill=self.line_color)
        self.text(SPACE * 4, 24, "SNAKE", size=64, color=TEXT,
                  font=self.font_display, anchor="nw", weight="bold")
        self.text(SPACE * 4 + 2, 128, "EAT. GROW. DO NOT COLLIDE.", size=12,
                  color=self.muted_color, font=self.font_mono, anchor="nw")
        self.text(W - SPACE * 4, 48, "FIELD EDITION", size=13, color=THEMES[0][2],
                  font=self.font_mono, anchor="ne", weight="bold")
        self.text(W - SPACE * 4, 72, "001 / ARCADE", size=10, color=self.muted_color,
                  font=self.font_mono, anchor="ne")
        self.c.create_rectangle(104, MENU_Y0 - 30, W - 104,
                                MENU_Y0 + MENU_DY * (len(MENU_ITEMS) - 1) + 30,
                                fill=PANEL, outline=self.line_color, width=1)
        self.text(W / 2, H - 38, "ARROWS SELECT  |  ENTER CONFIRM  |  O OPTIONS  |  K SKINS  |  ESC QUIT",
                  size=10, color=self.muted_color, font=self.font_mono)
        self.text(W / 2, H - 18, "FOOD BUILDS COMBOS  |  STAR +5  |  S SLOW  |  G GHOST",
                  size=9, color=self.muted_color, font=self.font_mono)

    def sound_status(self):
        if not self.audio.available:
            return "UNAVAILABLE"
        return "ON" if self.settings["sound"] else "OFF"

    def menu_row(self, item):
        """Return (label, value). A value means the row is an adjustable setting."""
        if item == "play":
            return "START RUN", None
        if item == "difficulty":
            return "DIFFICULTY", self.settings["difficulty"].upper()
        if item == "walls":
            return "WALL RULE", self.settings["walls"].upper()
        if item == "skin":
            return "SNAKE SKIN", self.settings["skin"]
        if item == "sound":
            return "SOUND", self.sound_status()
        if item == "options":
            return "OPTIONS", None
        if item == "scores":
            return "LOCAL SCORES", None
        return "QUIT", None

    def draw_row(self, y, label, value, selected):
        """Two-column row: label on the left, value on the right, never space-padded."""
        if selected:
            self.c.create_rectangle(120, y - 19, W - 120, y + 19,
                                    fill=PANEL_ACTIVE, outline="")
        color = TEXT_DARK if selected else self.muted_color
        weight = "bold" if selected else "normal"
        if value is None:
            self.text(W / 2, y, label, size=15, color=color,
                      font=self.font_mono, weight=weight)
            return
        self.text(152, y, label, size=15, color=color,
                  font=self.font_mono, anchor="w", weight=weight)
        self.text(W - 152, y, "<  %s  >" % value, size=15, color=color,
                  font=self.font_mono, anchor="e", weight="bold")

    def draw_menu(self):
        self.ensure_static(("menu", self.settings["grid"], self.settings["high_contrast"]),
                           self.draw_menu_static)
        self.current_shift = (0.0, 0.0)
        self.c.tag = "dynamic"

        # Live preview of the selected skin.
        self.draw_skin_preview(W - 64, 128, skin_by_name(self.settings["skin"]), True)
        self.text(W - SPACE * 4, 98, "SKIN / %s" % self.settings["skin"], size=10,
                  color=self.muted_color, font=self.font_mono, anchor="ne")

        for index, item in enumerate(MENU_ITEMS):
            label, value = self.menu_row(item)
            self.draw_row(MENU_Y0 + index * MENU_DY, label, value, index == self.selection)
        best = self.scores.get(self.model.key, 0)
        self.text(W / 2, MENU_Y0 + MENU_DY * len(MENU_ITEMS) + 16,
                  "BEST / %s / %s: %d" % (
                      self.settings["difficulty"].upper(),
                      self.settings["walls"].upper(), best,
                  ), size=11, color=THEMES[0][2], font=self.font_mono, weight="bold")
        if self.storage_warning:
            self.text(W / 2, H - 58, self.storage_warning, size=10, color=DANGER,
                      font=self.font_mono)

    def draw_options(self):
        self.ensure_static(("options", self.settings["grid"], self.settings["high_contrast"]),
                           lambda: self.draw_aux_static(
                               "OPTIONS", "ACCESSIBILITY AND PLAYBACK",
                               "ARROWS SELECT  |  LEFT / RIGHT CHANGE  |  ESC BACK"))
        self.c.tag = "dynamic"
        values = {
            "sound": ("SOUND", self.sound_status()),
            "motion": ("MOTION", "REDUCED" if self.settings["reduced_motion"] else "FULL"),
            "grid": ("GRID", "ON" if self.settings["grid"] else "OFF"),
            "contrast": ("CONTRAST", "HIGH" if self.settings["high_contrast"] else "STANDARD"),
            "back": ("BACK TO MENU", None),
        }
        for index, item in enumerate(OPTION_ITEMS):
            label, value = values[item]
            self.draw_row(OPTION_Y0 + index * OPTION_DY, label, value,
                          index == self.option_selection)
        notes = (
            "REDUCED MOTION TURNS OFF SCREEN SHAKE AND LIMITS PARTICLES.",
            "HIGH CONTRAST BRIGHTENS GRID LINES, BORDERS AND HELP TEXT.",
        )
        for index, note in enumerate(notes):
            self.text(W / 2, 512 + index * 24, note, size=10,
                      color=self.muted_color, font=self.font_mono)

    def draw_skin_cell(self, index, selected):
        x1, y1, x2, y2 = skin_cell_rect(index)
        skin = SKINS[index]
        yc = (y1 + y2) / 2
        self.c.create_rectangle(x1, y1, x2, y2,
                                fill=PANEL_ACTIVE if selected else mix(PANEL, BG, 0.35),
                                outline="" if selected else self.line_color)
        self.text(x1 + 16, yc, skin["name"], size=13,
                  color=TEXT_DARK if selected else self.muted_color,
                  font=self.font_mono, anchor="w", weight="bold" if selected else "normal")
        self.draw_skin_preview(x2 - 30, yc, skin, selected)

    def build_skins_static(self, selected):
        self.draw_aux_static("SKINS", "PICK A SNAKE SKIN. THE CHOICE IS SAVED.",
                             "ARROWS CHOOSE  |  ENTER OR ESC BACK  |  CLICK TO PICK")
        for index in range(len(SKINS)):
            if index != selected:
                self.draw_skin_cell(index, False)
        self.c.create_rectangle(280, 510, W - 280, 554, fill=PANEL_ACTIVE, outline="")
        self.text(W / 2, 532, "BACK TO MENU", size=15, color=TEXT_DARK,
                  font=self.font_mono, weight="bold")

    def draw_skins(self):
        selected = self.skin_index()
        self.ensure_static(
            ("skins", selected, self.settings["grid"], self.settings["high_contrast"]),
            lambda: self.build_skins_static(selected))
        self.c.tag = "dynamic"
        self.draw_skin_cell(selected, True)

    def draw_aux_static(self, title, subtitle, hint):
        self.draw_grid()
        self.text(SPACE * 4, SPACE * 4, title, size=48, color=TEXT,
                  font=self.font_display, anchor="nw", weight="bold")
        self.text(SPACE * 4 + 2, 112, subtitle, size=11, color=self.muted_color,
                  font=self.font_mono, anchor="nw")
        self.c.create_line(SPACE * 4, 144, W - SPACE * 4, 144, fill=self.line_color)
        self.c.create_rectangle(104, 188, W - 104, 570, fill=PANEL, outline=self.line_color)
        self.text(W / 2, H - 32, hint, size=10, color=self.muted_color, font=self.font_mono)

    def draw_scores(self):
        self.ensure_static(("scores", self.settings["grid"], self.settings["high_contrast"]),
                           lambda: self.draw_aux_static(
                               "LOCAL SCORES", "SAVED ON THIS COMPUTER",
                               "ENTER, ESC OR CLICK TO RETURN"))
        self.c.tag = "dynamic"
        self.text(152, 210, "MODE", size=10, color=self.muted_color,
                  font=self.font_mono, anchor="w", weight="bold")
        self.text(430, 210, "SOLID", size=10, color=self.muted_color,
                  font=self.font_mono, weight="bold")
        self.text(626, 210, "WRAP-AROUND", size=10, color=self.muted_color,
                  font=self.font_mono, weight="bold")
        for index, difficulty in enumerate(DIFFS):
            y = 264 + index * 66
            selected = difficulty == self.settings["difficulty"]
            if selected:
                self.c.create_rectangle(128, y - 24, W - 128, y + 24,
                                        fill=mix(PANEL, THEMES[0][2], 0.12), outline="")
            self.text(152, y, difficulty.upper(), size=17,
                      color=TEXT if selected else self.muted_color,
                      font=self.font_mono, anchor="w", weight="bold")
            for column, wall in enumerate(WALLS):
                key = "%s|%s" % (difficulty, wall)
                self.text(430 + column * 196, y, "%06d" % self.scores.get(key, 0),
                          size=20, color=TEXT, font=self.font_mono, weight="bold")
        self.text(W / 2, 488, "SCORES ARE SEPARATE FOR EACH RULE SET.",
                  size=11, color=self.muted_color, font=self.font_mono)
        self.c.create_rectangle(280, 510, W - 280, 554, fill=PANEL_ACTIVE, outline="")
        self.text(W / 2, 532, "BACK TO MENU", size=15, color=TEXT_DARK,
                  font=self.font_mono, weight="bold")

    # ---------------------------------------------------------------- input

    def item_at(self, event):
        if self.screen == "menu":
            y0, dy, count = MENU_Y0, MENU_DY, len(MENU_ITEMS)
        elif self.screen == "options":
            y0, dy, count = OPTION_Y0, OPTION_DY, len(OPTION_ITEMS)
        else:
            return None
        if not (120 <= event.x <= W - 120):
            return None
        for index in range(count):
            if abs(event.y - (y0 + index * dy)) <= dy / 2:
                return index
        return None

    def on_motion(self, event):
        index = self.item_at(event)
        if index is not None:
            if self.screen == "menu":
                self.selection = index
            elif self.screen == "options":
                self.option_selection = index

    def on_click(self, event):
        self.canvas.focus_set()
        if self.screen == "scores":
            self.show_menu()
            self.play_sound("select")
            return
        if self.screen == "skins":
            if 280 <= event.x <= W - 280 and 510 <= event.y <= 554:
                self.show_menu()
                self.play_sound("select")
                return
            for index in range(len(SKINS)):
                x1, y1, x2, y2 = skin_cell_rect(index)
                if x1 <= event.x <= x2 and y1 <= event.y <= y2:
                    self.set_skin(index)
                    return
            return
        index = self.item_at(event)
        if index is None:
            return
        if self.screen == "menu":
            self.selection = index
            self.activate_menu(MENU_ITEMS[index])
        elif self.screen == "options":
            self.option_selection = index
            self.activate_option(OPTION_ITEMS[index], 1)

    def activate_menu(self, item):
        if item == "play":
            self.start_game()
        elif item == "difficulty":
            self.cycle("difficulty", 1)
        elif item == "walls":
            self.cycle("walls", 1)
        elif item == "skin":
            self.show_skins()
            self.play_sound("select")
        elif item == "sound":
            self.toggle_setting("sound")
        elif item == "options":
            self.show_options()
            self.play_sound("select")
        elif item == "scores":
            self.show_scores()
            self.play_sound("select")
        else:
            self.quit()

    def activate_option(self, item, direction):
        if item == "back":
            self.show_menu()
            self.play_sound("select")
        elif item == "motion":
            self.toggle_setting("reduced_motion")
        else:
            self.toggle_setting(item if item != "contrast" else "high_contrast")

    def on_key(self, event):
        key_symbol = event.keysym
        # Fall back to keysym so letter shortcuts still work when char is empty.
        key = key_symbol if key_symbol in DIRECTIONS else (event.char or key_symbol).lower()

        if self.screen == "menu":
            item = MENU_ITEMS[self.selection]
            if key in ("Up", "w"):
                self.selection = (self.selection - 1) % len(MENU_ITEMS)
                self.play_sound("select")
            elif key in ("Down", "s"):
                self.selection = (self.selection + 1) % len(MENU_ITEMS)
                self.play_sound("select")
            elif key in ("Left", "a"):
                if item in ("difficulty", "walls", "skin"):
                    self.cycle(item, -1)
                elif item == "sound":
                    self.toggle_setting("sound")
            elif key in ("Right", "d"):
                if item in ("difficulty", "walls", "skin"):
                    self.cycle(item, 1)
                elif item == "sound":
                    self.toggle_setting("sound")
            elif key_symbol in ("Return", "space"):
                self.activate_menu(item)
            elif key == "o":
                self.show_options()
            elif key == "k":
                self.show_skins()
            elif key_symbol == "Escape":
                self.quit()
            return

        if self.screen == "options":
            item = OPTION_ITEMS[self.option_selection]
            if key in ("Up", "w"):
                self.option_selection = (self.option_selection - 1) % len(OPTION_ITEMS)
                self.play_sound("select")
            elif key in ("Down", "s"):
                self.option_selection = (self.option_selection + 1) % len(OPTION_ITEMS)
                self.play_sound("select")
            elif key in ("Left", "a"):
                self.activate_option(item, -1)
            elif key in ("Right", "d"):
                self.activate_option(item, 1)
            elif key_symbol in ("Return", "space"):
                self.activate_option(item, 1)
            elif key_symbol == "Escape" or key == "m":
                self.show_menu()
            return

        if self.screen == "skins":
            index = self.skin_index()
            if key in ("Left", "a"):
                self.set_skin(index - 1)
            elif key in ("Right", "d"):
                self.set_skin(index + 1)
            elif key in ("Up", "w"):
                self.set_skin(index - SKIN_COLUMNS)
            elif key in ("Down", "s"):
                self.set_skin(index + SKIN_COLUMNS)
            elif key_symbol in ("Escape", "Return", "space") or key == "m":
                self.show_menu()
            return

        if self.screen == "scores":
            if key_symbol in ("Escape", "Return", "space") or key == "m":
                self.show_menu()
            return

        if key in DIRECTIONS:
            self.model.turn(DIRECTIONS[key])
        elif key_symbol == "space":
            if self.model.state == "countdown":
                self.model.skip_countdown()
            elif self.model.state == "over":
                self.start_game()
            else:
                self.model.toggle_pause()
        elif key_symbol == "Return" and self.model.state == "over":
            self.start_game()
        elif key == "r":
            self.start_game()
        elif key == "m" or key_symbol == "Escape":
            self.show_menu()


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def main():
    root = tk.Tk()
    if sys.platform == "darwin" and tk.TkVersion < 8.6:
        sys.stderr.write(
            "Warning: Tk %s is outdated and may freeze on macOS. "
            "Use a Python build with Tk 8.6 or newer.\n" % tk.TkVersion
        )
    try:
        SnakeApp(root)
    except tk.TclError:
        root.destroy()
        raise
    root.mainloop()


if __name__ == "__main__":
    main()