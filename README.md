# pacemaker-verification

A Lean 4 specification, executable model and proofs of parts of
[Pacemaker](https://github.com/ClusterLabs/pacemaker) 2.1.11, checked against the real
implementation by differential testing.

**Status:** score arithmetic (`lib/common/scores.c`) is modeled, specified, proved and
tested. The attribute manager (pacemaker-attrd) is modeled, specified, explored within
small bounds, and tested by validating the traces of test bed runs. The cluster's daemons
are checked on a multi-node test bed. See "Current claims" in `docs/METHODOLOGY.md`.

What the project claims:

- **proved** (by the Lean kernel): the model satisfies the specification;
- **explored** (exhaustive enumeration, so far for the attribute manager): the model
  satisfies a property in every state reachable within stated bounds;
- **tested** (differential tests, and trace validation for the attribute manager): the
  model agrees with Pacemaker 2.1.11 on the inputs and the test bed runs that were made;
- **checked** (the multi-node test bed, `testbed/`): Pacemaker 2.1.11 passed external
  checks, such as no sanitizer report and no resource active on two nodes, in the runs
  that were made; no model is involved.

Suspected bugs of Pacemaker are kept in `findings/`, and the scope of the search and every
run made in `coverage/`; `uv run --locked --group dev python scripts/inventory report` summarizes both.

See `docs/METHODOLOGY.md` for the exact meaning of each, and `AGENTS.md` for the layout and
the rules of work.

## Requirements

- [elan](https://github.com/leanprover/elan) with its `bin` directory on `PATH` (for
  example by sourcing elan's `env` file from your shell profile); `lean-toolchain` selects
  Lean `v4.36.0`
- Python 3 (3.12 or later; what the hooks, the differential tests and the test bed run uses
  the standard library only)
- [uv](https://docs.astral.sh/uv/), which runs the development tools `uv.lock` pins
  (ruff, mypy, pytest, ...) for the checks, and the libraries of the inventory's tools
- git

## Getting started

```sh
git clone --recurse-submodules <this repository>
cd pacemaker-verification
scripts/setup_local.sh      # git hooks, local excludes, local denylist
scripts/check_all.sh        # build and run every check
```

`upstream/pacemaker` is a shallow submodule pinned to the tag `Pacemaker-2.1.11`; after a
clone without `--recurse-submodules`, run `git submodule update --init`.

## License

GPL-2.0-or-later; see `LICENSE`. Pacemaker itself is GPL-2.0-or-later and
LGPL-2.1-or-later, and is only referenced as a submodule.
