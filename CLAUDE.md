@AGENTS.md

## Claude Code notes

- Quick checks while iterating:
  - `lake build` and `lake env lean <file>` for a single module
  - `python3 -I scripts/check_lean_hygiene.py`
  - `lake env lean --run scripts/lean/CheckAxioms.lean`
  - `lake env lean --run scripts/lean/SpecLock.lean --check`
  - `python3 -I scripts/inventory.py check` and `... report` (findings and coverage)
- Before committing: `scripts/check_all.sh` (mandatory, see AGENTS.md).
- `lake`, `lean` and `python3` come from `PATH`; if `lake` is missing, ask the user to put
  elan's `bin` directory on `PATH` rather than hard-coding a path.
- Never write paths of the local machine, plan files or local notes into tracked files or
  commit messages; the public-safety hooks reject them.
