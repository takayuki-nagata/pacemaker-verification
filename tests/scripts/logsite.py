# SPDX-License-Identifier: GPL-2.0-or-later
"""For tests that make up log lines: the call (testbed/logcat.py) that would have logged a
message, as the `func` and `loc` fields of a log event."""

from __future__ import annotations

from testbed import logcat


def stamp(msg: str, func: str | None = None) -> dict[str, str]:
    """The `func` and `loc` of the listed call (of function `func`, if given) whose format fits
    `msg` most closely: of those that fit, the one with the most literal text, and of those, the
    last listed (a request that succeeded rather than failed). When none fits: a call of no
    listed site if `func` is given (the line is then not read), else an error, so that a
    mistyped message does not go unread unnoticed. A line of a dump of a patchset (a site with
    `raw`), or of a site whose format has no text of its own, fits only when `func` names its function."""
    fits = [s for s in logcat.SITES if func in (None, s.func)
            and (func == s.func if s.raw or s.fmt == "%s"
                 else msg.startswith(s.fmt + " ") if s.xml else logcat.pattern(s).fullmatch(msg))]
    if fits:
        best = max(enumerate(fits), key=lambda x: (len(logcat.CONVERSION.sub("", x[1].fmt)), x[0]))[1]
        return {"func": best.func, "loc": f"{logcat.basename(best.file)}:{best.line}"}
    if func is None:
        raise ValueError(f"no listed call logs {msg!r}: give the function of an unlisted one")
    return {"func": func, "loc": "f.c:1"}
