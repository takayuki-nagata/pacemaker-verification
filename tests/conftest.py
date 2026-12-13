# SPDX-License-Identifier: GPL-2.0-or-later
"""Settings of every test: git finds the repository from the directory it runs in, also when
the tests are run from a hook or a shell that names one (tests make repositories of their
own, and must not commit to that one)."""

from __future__ import annotations

import os

for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY", "GIT_PREFIX"):
    os.environ.pop(name, None)
