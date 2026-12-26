# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the CIB operations of `pcmk-model` (PcmkVerif.Cli.Cib), run as the built
pcmk-model: how each outcome of the model is answered, without the oracle."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path
from typing import Any

from difftest import cib

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


def patch(current: dict[str, Any], fmt: str | None, removed: Any = None, added: Any = None,
          **extra: Any) -> dict[str, Any]:
    return {"op": "cib_apply_patchset",
            "input": {"current": current, "format": fmt, "removed": removed, "added": added, **extra}}


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class CibCli(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = subprocess.run(["lake", "build", "pcmk-model"], cwd=ROOT, capture_output=True, text=True,
                               check=False)
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_answers(self) -> None:
        v = cib.version
        cases: list[tuple[dict[str, Any], dict[str, Any]]] = [
            ({"op": "cib_replace", "input": {"existing": v("0", "5", "3"), "replacement": v("0", "5", "2")}},
             {"ok": "old_data"}),
            ({"op": "cib_replace", "input": {"existing": v("0", "5", "3"), "replacement": v("0", "5", "3")}},
             {"ok": "ok"}),
            # a field above INT_MAX reads as -1
            ({"op": "cib_replace", "input": {"existing": v("0", "0", "0"), "replacement": v("0", "2147483648", "0")}},
             {"ok": "old_data"}),
            (patch(v("1", "1", "1"), "2"), {"ok": "ok"}),
            (patch(v("1", "1", "1"), "2", removed=v("1", "1", "2")), {"ok": "diff_resync"}),
            (patch(v("1", "1", "1"), "2", removed=v("1", "1", "0")), {"ok": "old_data"}),
            (patch(v("1", "1", "1"), "3"), {"ok": "einval"}),
            (patch(v("1", "1", "1"), "1", in_cib=True),
             {"unsupported": "applying a format 1 patchset is not modelled"}),
            (patch(v("1", "1", "2147483647"), "2"),
             {"unsupported": "num_updates + 1 overflows a C int (undefined behaviour)"}),
            (patch(v("1", "1", "1"), "2", in_cib=1), {"error": "in_cib: boolean expected"}),
            ({"op": "cib_replace", "input": {"existing": v("é", None, None), "replacement": v(None, None, None)}},
             {"unsupported": "admin_epoch: only ASCII strings without NUL are modelled"}),
        ]
        self.assertEqual(self.answers([req for req, _ in cases]), [expected for _, expected in cases])

    def answers(self, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
        stdin = "".join(json.dumps(r) + "\n" for r in requests)
        result = subprocess.run([str(MODEL)], cwd=ROOT, input=stdin, capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        return [json.loads(line) for line in result.stdout.splitlines()]

    def test_requests_on_the_content(self) -> None:
        """A sequence, with every return code, and what the model leaves unanswered."""
        c0, c1, s0 = ("configuration", 0, 1), ("configuration", 1, 1), ("status", 0, 1)
        c2: cib.Change = ("configuration", 2, 1)
        gone, start = ("configuration", 0, None), cib.whole("1.5.3", [c0, c1, s0])

        def ask(*requests: dict[str, Any], c: dict[str, Any] = start) -> dict[str, Any]:
            return {"op": "cib_elements", "input": {"cib": c, "requests": list(requests)}}

        def step(rc: str, config: bool | None, version: str, *content: cib.Change) -> dict[str, Any]:
            return {"rc": rc, "config": config, "version": version, "content": cib.entries(list(content))}

        set_c0, set_s0 = cib.patch([("configuration", 0, 2)], "item"), cib.patch([("status", 0, 2)], "item")
        old = {"op": "replace", "cib": cib.whole("1.5.2", [])}
        same = {"op": "replace", "cib": start}
        commit = cib.transaction([([("status", 0, 2)], "item")])
        top = f"0.0.{cib.INT_MAX}"
        needing = {"op": "patch", "changes": cib.entries([s0]), "needs": cib.entries([("status", 1, 1)])}
        moved = "elements: the model has no order"
        cases: list[tuple[dict[str, Any], dict[str, Any]]] = [
            (ask(set_c0, commit, {"op": "modify", "key": cib.key("status", 0), "value": 2},
                 {**needing, "strict": True}, needing, old),
             {"ok": [step("ok", True, "1.6.0", ("configuration", 0, 2), c1, s0),
                     step("ok", False, "1.6.2", ("configuration", 0, 2), c1, ("status", 0, 2)),
                     step("ok", False, "1.6.2", ("configuration", 0, 2), c1, ("status", 0, 2)),
                     step("enxio", False, "1.6.2", ("configuration", 0, 2), c1, ("status", 0, 2)),
                     step("ok", False, "1.6.2", ("configuration", 0, 2), c1, ("status", 0, 2)),
                     step("old_data", None, "1.6.2", ("configuration", 0, 2), c1, ("status", 0, 2))]}),
            (ask(same), {"ok": [step("ok", None, "1.5.3", c0, c1, s0)]}),
            (ask(), {"ok": []}),
            # after a refused replacement, until the CIB changes
            (ask(old, commit), {"unsupported": "a transaction after a refused replacement may count moves (F-0014)"}),
            (ask(old, same), {"unsupported": "a replacement after a refused one may count moves (F-0014)"}),
            (ask(old, set_s0, commit),
             {"ok": [step("old_data", None, "1.5.3", c0, c1, s0),
                     step("ok", False, "1.5.4", c0, c1, ("status", 0, 2)),
                     step("ok", False, "1.5.4", c0, c1, ("status", 0, 2))]}),
            # an element removed and made again goes after the others
            (ask(cib.transaction([([gone], "item"), ([c0], "item")])),
             {"unsupported": f"a transaction that moves {moved}"}),
            (ask(cib.patch([gone], "item"), cib.patch([c0], "item"),
                 {"op": "replace", "cib": cib.whole("1.8.0", [c0, c1])}),
             {"unsupported": f"a replacement that moves {moved}"}),
            (ask(set_s0, c=cib.whole(top, [])), {"unsupported": "the version overflows a C int"}),
            (ask(commit, c=cib.whole(f"0.0.{cib.INT_MAX - 1}", [])), {"unsupported": "the version overflows a C int"}),
            (ask(c=cib.whole("0.0.2147483648", [])), {"unsupported": "a version beyond a C int from 0 up"}),
            (ask({"op": "replace", "cib": cib.whole("2147483648.0.0", [])}),
             {"unsupported": "a version beyond a C int from 0 up"}),
            (ask(c={"version": "1.5.3", "content": cib.entries([c1, c0])}),
             {"error": "content: not sorted by key, or a key twice"}),
            (ask(c={"version": "1.5.3", "content": cib.entries([gone])}),
             {"error": "content: an element without a value"}),
            # a transaction that counts nothing on the way overflows nothing
            (ask(cib.transaction([([gone], "item")] * 2), c=cib.whole(top, [])),
             {"ok": [step("ok", False, top)]}),
            # an attribute given to an element later has no place among the elements
            ({**ask(cib.patch([c1], "item"), {"op": "replace", "cib": cib.whole("1.7.0", [c0, c1, c2])},
                    c=cib.whole("1.5.3", [c0, c2])), "op": "cib_attributes"},
             {"ok": [step("ok", True, "1.6.0", c0, c1, c2), step("ok", None, "1.7.1", c0, c1, c2)]}),
            (ask({"op": "erase"}), {"error": "request: unknown op erase"}),
        ]
        for (request, expected), answer in zip(cases, self.answers([r for r, _ in cases]), strict=True):
            with self.subTest(request=request["input"]["requests"]):
                self.assertEqual(answer, expected)
