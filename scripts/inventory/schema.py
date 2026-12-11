# SPDX-License-Identifier: GPL-2.0-or-later
"""The shapes of the records, checked with JSON Schema (schemas/inventory.schema.json).

`problems(kind, value)` lists, for any JSON value, how it differs from the definition
`kind` of the schema (`finding`, `area`, `faults`, `campaign`, `corpus_entry` or
`model_corpus`); it never raises. The formats the schema uses besides `date` are defined
here, on plain strings.
"""

from __future__ import annotations

import json
import string
from functools import cache
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator, FormatChecker, validators
from jsonschema.exceptions import ValidationError, best_match

SCHEMA = Path(__file__).with_name("schemas") / "inventory.schema.json"
PACEMAKER = "2.1.11"  # the release of upstream/pacemaker, as campaigns record it
FORK_REPO = "takayuki-nagata/pacemaker"
FORK_ISSUE_PREFIX = f"https://github.com/{FORK_REPO}/issues/"
NAME_CHARS = frozenset(string.ascii_lowercase + string.digits + "-")
HEX = frozenset("0123456789abcdef")


def is_number(s: str) -> bool:
    """Digits 0-9 only, without a leading zero."""
    return s.isascii() and s.isdigit() and not s.startswith("0")


def is_id(prefix: str, s: object) -> bool:
    """F-NNNN or C-NNNN (four digits)."""
    return (isinstance(s, str) and len(s) == 6 and s.startswith(prefix + "-")
            and s[2:].isascii() and s[2:].isdigit())


def is_fork_issue(url: str) -> bool:
    """https://github.com/<the fork>/issues/<n>"""
    return url.startswith(FORK_ISSUE_PREFIX) and is_number(url[len(FORK_ISSUE_PREFIX):])


FORMATS = {
    "finding-id": lambda s: is_id("F", s),
    "campaign-id": lambda s: is_id("C", s),
    "name": lambda s: s[:1].islower() and s[:1].isascii() and set(s) <= NAME_CHARS,
    "git-sha": lambda s: len(s) == 40 and set(s) <= HEX,
    "https-url": lambda s: s.startswith("https://") and len(s) > len("https://"),
    "fork-issue": is_fork_issue,
    "one-line": lambda s: bool(s.strip()) and "\n" not in s,
}


@cache
def _schema() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(SCHEMA.read_text(encoding="utf-8"))
    return data


def choices(definition: str, *props: str) -> tuple[str, ...]:
    """The values an enum of the schema allows: choices("finding", "status")."""
    node = _schema()["$defs"][definition]
    for p in props:
        node = node["properties"][p]
    return tuple(node["enum"])


# JSON Schema counts 1.0 as an integer; the records' counts and line numbers index lists
Validator = validators.extend(  # type: ignore[no-untyped-call]  # untyped in types-jsonschema
    Draft202012Validator, type_checker=Draft202012Validator.TYPE_CHECKER.redefine(
        "integer", lambda _, v: isinstance(v, int) and not isinstance(v, bool)))


@cache
def _validators() -> dict[str, Any]:
    schema = _schema()
    checker = FormatChecker(["date"])
    for name, test in FORMATS.items():
        # a format applies to strings only; the schema states the type beside it
        checker.checks(name)(lambda v, test=test: not isinstance(v, str) or bool(test(v)))
    return {kind: Validator({"$defs": schema["$defs"], "$ref": f"#/$defs/{kind}"}, format_checker=checker)
            for kind in schema["$defs"]}


def _describe(error: ValidationError) -> str:
    if error.context:  # oneOf, anyOf: the alternative that came closest
        error = best_match(error.context)
    where = "".join(f"[{p}]" if isinstance(p, int) else f".{p}" for p in error.absolute_path)
    return f"{where.lstrip('.') or '(record)'}: {error.message}"


def problems(kind: str, value: Any) -> list[str]:
    errors = _validators()[kind].iter_errors(value)
    return sorted({_describe(e) for e in errors})
