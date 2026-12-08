@AGENTS.md

## Claude Code notes

- Quick checks while iterating:
  - `lake build` and `lake env lean <file>` for a single module
  - `python3 -I scripts/check_lean_hygiene.py`
  - `lake env lean --run scripts/lean/CheckAxioms.lean`
  - `lake env lean --run scripts/lean/SpecLock.lean --check`
  - `python3 -I scripts/inventory.py check` and `... report` (findings and coverage)
  - `scripts/check_python.sh` (ruff, mypy), `scripts/check_tests.sh` (pytest with coverage),
    or one test file: `uv run --locked --group dev pytest tests/scripts/test_inventory.py`
- Before committing: `scripts/check_all.sh` (mandatory, see AGENTS.md).
- `lake`, `lean`, `python3` and `uv` come from `PATH`; if `lake` is missing, ask the user to
  put elan's `bin` directory on `PATH` rather than hard-coding a path.
- Never write paths of the local machine, plan files or local notes into tracked files or
  commit messages; the public-safety hooks reject them.
