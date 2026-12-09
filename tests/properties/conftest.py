# SPDX-License-Identifier: GPL-2.0-or-later
"""The settings of the property tests (hypothesis): derandomized and without an example
database, so that a run gives the same answer every time; a failure prints the smallest
example found. Hypothesis keeps what it writes under .lake/hypothesis/."""

from __future__ import annotations

from pathlib import Path

from hypothesis import HealthCheck, settings
from hypothesis.configuration import set_hypothesis_home_dir

set_hypothesis_home_dir(str(Path(__file__).resolve().parents[2] / ".lake" / "hypothesis"))
settings.register_profile(
    "check", derandomize=True, database=None, deadline=None, print_blob=False,
    suppress_health_check=[HealthCheck.too_slow, HealthCheck.differing_executors])
settings.load_profile("check")
