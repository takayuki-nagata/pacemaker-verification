# SPDX-License-Identifier: GPL-2.0-or-later
"""`python scripts/inventory ...` (in uv's dev environment): see cli.py."""

import sys
from pathlib import Path

if __package__ in (None, ""):  # run as a directory (python path/to/inventory): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.inventory.cli import main  # noqa: E402

sys.exit(main())
