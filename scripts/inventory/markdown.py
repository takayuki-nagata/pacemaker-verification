# SPDX-License-Identifier: GPL-2.0-or-later
"""What the inventory reads from Markdown, through markdown-it-py's tokens (CommonMark):
the sections of a finding, and the markers by which a document states values of campaigns.

A marker is an HTML comment whose text starts with `inv` and continues with a JSON object
mapping campaign ids to dotted keys of the campaign's record and their values:

    394,149 requests compared <!-- inv {"C-0001": {"result.compared": 394149}} -->

Markers in code (fenced, indented or inline) are examples, not markers. Prose is not read.
"""

from __future__ import annotations

import json
from collections.abc import Iterator
from functools import cache
from typing import Any

from markdown_it import MarkdownIt
from markdown_it.token import Token

MARKER = "inv"
HTML = ("html_block", "html_inline")


@cache
def _md() -> MarkdownIt:
    return MarkdownIt("commonmark")


def _tokens(text: str) -> Iterator[tuple[int, Token]]:
    """(line from 1, token): block tokens and the inline tokens inside them, in order."""
    for block in _md().parse(text):
        line = block.map[0] + 1 if block.map else 0
        yield line, block
        for t in block.children or []:
            yield line, t
            if t.type in ("softbreak", "hardbreak"):
                line += 1
            elif t.type == "html_inline":
                line += t.content.count("\n")


def section_has_text(text: str, heading: str, level: int = 2) -> bool:
    """Whether the document has a heading `heading` of that level with some content, other
    than HTML, before the next heading."""
    tokens = list(_md().parse(text))
    tag = f"h{level}"
    for i, t in enumerate(tokens):
        if t.type == "heading_open" and t.tag == tag and tokens[i + 1].content.strip() == heading:
            for u in tokens[i + 3:]:  # heading_open, inline, heading_close
                if u.type == "heading_open":
                    break
                if u.type == "inline":
                    if any(c.content.strip() for c in u.children or [] if c.type not in HTML):
                        return True
                elif u.type not in HTML and u.content.strip():
                    return True
    return False


def plain_text(text: str) -> Iterator[str]:
    """The text outside code: the prose, and raw HTML as it is written (GitHub renders it,
    so it may hold prose too)."""
    for _, t in _tokens(text):
        if t.type == "text" or t.type in HTML:
            yield t.content


def _comments(html: str) -> Iterator[tuple[int, str]]:
    """(lines before it, text) of every HTML comment in a piece of HTML."""
    end = 0
    while (start := html.find("<!--", end)) >= 0:
        close = html.find("-->", start + 4)
        if close < 0:
            return
        yield html.count("\n", 0, start), html[start + 4:close]
        end = close + 3


def markers(text: str) -> Iterator[tuple[int, Any]]:
    """(line, value) of every marker; the value is what its JSON reads as, or a
    json.JSONDecodeError. The line is counted from the tokens, so after a code span that
    crosses a line break (which the parser turns into a space) it can be too small."""
    for line, t in _tokens(text):
        if t.type not in HTML:
            continue
        for offset, comment in _comments(t.content):
            word, rest = (comment.split(None, 1) + [""])[:2]
            if word != MARKER:
                continue
            try:
                yield line + offset, json.loads(rest)
            except json.JSONDecodeError as e:
                yield line + offset, e
