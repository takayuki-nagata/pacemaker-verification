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
        stdin = "".join(json.dumps(req) + "\n" for req, _ in cases)
        result = subprocess.run([str(MODEL)], cwd=ROOT, input=stdin, capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        answers = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(answers, [expected for _, expected in cases])
