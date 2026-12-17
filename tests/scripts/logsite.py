# SPDX-License-Identifier: GPL-2.0-or-later
"""For tests that make up log lines: the call (testbed/logcat.py) that would have logged a
message, as the `func` and `loc` fields of a log event."""

from __future__ import annotations

from testbed import logcat


def stamp(msg: str, func: str | None = None) -> dict[str, str]:
    """The `func` and `loc` of the first listed call (of function `func`, if given) whose format
    fits `msg`. When none does: a call of no listed site if `func` is given (the line is then
    not read), else an error, so that a mistyped message does not go unread unnoticed."""
    for s in logcat.SITES:
        if func in (None, s.func) and (s.xml or logcat.pattern(s).fullmatch(msg)):
            if s.xml and not msg.startswith(s.fmt + " "):
                continue
            return {"func": s.func, "loc": f"{logcat.basename(s.file)}:{s.line}"}
    if func is None:
        raise ValueError(f"no listed call logs {msg!r}: give the function of an unlisted one")
    return {"func": func, "loc": "f.c:1"}
