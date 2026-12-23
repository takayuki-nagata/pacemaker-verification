# SPDX-License-Identifier: GPL-2.0-or-later
"""Reading and writing the inventory's files (formats in findings/README.md and
coverage/README.md). Reading never raises: what cannot be read becomes an error of the
inventory."""

from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from scripts.inventory.schema import is_id

META_OPEN = "```json\n"
META_CLOSE = "\n```\n"
UNREAD = object()  # a record that could not be read (reported when loading)


@dataclass
class Finding:
    path: Path
    meta: dict[str, Any]
    body: str
    private: bool = False

    @property
    def id(self) -> str:
        """The file name, which the metadata's id must equal."""
        return self.path.stem


@dataclass
class Inventory:
    root: Path
    findings: list[Finding] = field(default_factory=list)
    areas: dict[str, tuple[Path, Any]] = field(default_factory=dict)
    faults: Any = UNREAD
    campaigns: dict[str, tuple[Path, Any]] = field(default_factory=dict)
    designs: dict[str, tuple[Path, Any]] = field(default_factory=dict)
    errors: list[str] = field(default_factory=list)

    def rel(self, path: Path) -> str:
        try:
            return str(path.relative_to(self.root))
        except ValueError:
            return str(path)

    def err(self, path: Path, msg: str) -> None:
        self.errors.append(f"{self.rel(path)}: {msg}")


def default_private_dir(root: Path) -> Path | None:
    try:
        out = subprocess.run(
            ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=root, capture_output=True, text=True, check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return Path(out) / "pcmk-private-findings"


def read_text(path: Path) -> tuple[str | None, str | None]:
    """(text, error) of a UTF-8 file."""
    try:
        return path.read_text(encoding="utf-8"), None
    except UnicodeDecodeError:
        return None, "not valid UTF-8"
    except OSError as e:
        return None, f"cannot be read: {e.strerror or e}"


def parse_finding(text: str) -> tuple[Any, str, str | None]:
    """(metadata, body, error) of the text of a finding: a ```json block, then Markdown."""
    if not text.startswith(META_OPEN):
        return None, "", "must start with a ```json metadata block"
    end = text.find(META_CLOSE, len(META_OPEN) - 1)
    if end < 0:
        return None, "", "the ```json metadata block is not closed"
    try:
        meta = json.loads(text[len(META_OPEN):end + 1])
    except json.JSONDecodeError as e:
        return None, "", f"metadata is not valid JSON: {e}"
    return meta, text[end + len(META_CLOSE):], None


def dump(data: Any) -> str:
    return json.dumps(data, indent=2, ensure_ascii=False) + "\n"


def write_finding(path: Path, meta: dict[str, Any], body: str) -> None:
    path.write_text(META_OPEN + dump(meta) + META_CLOSE.lstrip("\n") + body, encoding="utf-8")


def _load_json(inv: Inventory, path: Path) -> Any:
    """The JSON value of a file (of any type: the schema checks it), or UNREAD."""
    text, error = read_text(path)
    if text is None:
        inv.err(path, error or "unreadable")
        return UNREAD
    try:
        return json.loads(text)
    except json.JSONDecodeError as e:
        inv.err(path, f"not valid JSON: {e}")
        return UNREAD


def _records(inv: Inventory, directory: Path, prefix: str, suffix: str) -> list[Path]:
    """The files F-NNNN.md or C-NNNN.json of a directory; anything else is an error."""
    paths = []
    for path in sorted(directory.iterdir()) if directory.is_dir() else []:
        if path.name in (".gitkeep", "README.md"):
            continue
        if path.is_file() and path.suffix == suffix and is_id(prefix, path.stem):
            paths.append(path)
        else:
            inv.err(path, f"a file here must be named {prefix}-NNNN{suffix}")
    return paths


def load(root: Path, private: Path | None) -> Inventory:
    """Read every record. What cannot be read is reported and left out; a finding's metadata
    must be a JSON object, other records are checked against the schema whatever their type."""
    inv = Inventory(root)
    dirs = [(root / "findings", False)] + ([(private, True)] if private and private.is_dir() else [])
    for d, is_private in dirs:
        for path in _records(inv, d, "F", ".md"):
            text, error = read_text(path)
            meta, body, error = parse_finding(text) if text is not None else (None, "", error)
            if error:
                inv.err(path, error)
            elif not isinstance(meta, dict):
                inv.err(path, "metadata must be a JSON object")
            else:
                inv.findings.append(Finding(path, meta, body, is_private))
    cov = root / "coverage"
    if (cov / "faults.json").is_file():
        inv.faults = _load_json(inv, cov / "faults.json")
    else:
        inv.err(cov / "faults.json", "missing")
    for path in sorted(cov.glob("*.json")) if cov.is_dir() else []:
        if path.name != "faults.json" and (data := _load_json(inv, path)) is not UNREAD:
            inv.areas[path.stem] = (path, data)
    for path in sorted((cov / "design").glob("*.json")):
        if (data := _load_json(inv, path)) is not UNREAD:
            inv.designs[path.stem] = (path, data)
    for path in _records(inv, cov / "campaigns", "C", ".json"):
        if (data := _load_json(inv, path)) is not UNREAD:
            inv.campaigns[path.stem] = (path, data)
    return inv
