# pacemaker-verification

A Lean 4 specification, executable model and proofs of parts of
[Pacemaker](https://github.com/ClusterLabs/pacemaker) 2.1.11, checked against the real
implementation by differential testing, trace validation and a multi-node test bed.

This is not a project of ClusterLabs or of Pacemaker's developers, and none of them has
reviewed it. It is developed with AI coding agents (see "How this project is made").

**Status:** score arithmetic (`lib/common/scores.c`) is modeled, specified, proved and
tested. The version check of a replacement of the whole CIB (`admin_epoch`, `epoch`,
`num_updates`) is modeled, specified, proved and tested; the version check of a patchset is
modeled and tested, with proved properties beyond the documentation. Dates, times and
durations (`lib/common/iso8601.c`, without rules) are modeled and tested; how a date
is read is specified: proved for dates in UTC and for the form of the documentation's example,
and violated by the model for the form of ISO 8601 with another distance from UTC. The conditions of
rules on the date and time (`date_expression` in `lib/common/rules.c`) are modeled and specified: how
they are evaluated is proved for ranges of calendar numbers other than weeks, and for the comparison with a start and an end in
the years 2 to 9999 unless a time comes to midnight in UTC; the model violates the specification for some
times that do, and in that a date without a time does not mean 00:00:00 of that date. How the conditions
of a rule are combined, and its conditions on node attributes, resources and operations, are modeled, specified and
proved, but for intervals written as ISO 8601 durations, which are not specified; for node
attributes the model violates the specification for an empty `value`, the number `-0`, and versions
whose comparison never ends. Which of several blocks of options with rules and scores gives a value
(`lib/pengine/rules.c`) is modeled, specified and tested: proved as documented, for the blocks that the
specification covers, for the options of the cluster as the scheduler reads them, and for a resource's if no two
blocks have the same score; the model violates the
specification for equal scores, and for the options of the cluster as the CIB manager reads them. Where the
scheduler places a single resource (`lib/pacemaker/pcmk_sched_location.c` and others) is modeled, specified and tested: proved as documented
for the inputs that the specification covers, once the configuration is read, but for the health
strategy `custom`, and for the failures of a resource with a `.` in its ID, where the model violates the
specification. The attribute manager
(pacemaker-attrd) is modeled, specified, explored within small bounds, and tested by
validating the traces of test bed runs. The copies of the CIB among the nodes (the CIB
managers and the controller's join) are modeled, specified, explored within small bounds,
and tested by validating the traces of test bed runs in which no node restarts. Which
controller is the DC once the cluster has settled is specified; the election
and the join of the controllers are modeled, explored within small bounds, and tested by
validating the traces of test bed runs.
The cluster's daemons are checked in the scenarios of a multi-node test bed
(`testbed/README.md`). See "Current claims" in `docs/METHODOLOGY.md`.

What the project claims:

- **proved** (by the Lean kernel): the model satisfies the specification;
- **explored** (exhaustive enumeration, so far for the attribute manager, the copies of
  the CIB, and the election of the DC with the join): the model
  satisfies a property in every state reachable within stated bounds;
- **tested** (differential tests, and trace validation for the attribute manager, the copies
  of the CIB, and the election of the DC with the join): the model agrees with Pacemaker
  2.1.11 on the inputs and the test bed runs that were made;
- **checked** (the multi-node test bed, `testbed/`): Pacemaker 2.1.11 passed external
  checks, such as no sanitizer report and no resource active on two nodes, in the runs
  that were made; no model is involved.

Each claim is limited: a proof is only as meaningful as the statement it proves, an
exploration says nothing beyond its bounds, and a test or a check is evidence about the
runs that were made, not proof. Claims about the daemons hold relative to a stated fault
model. See `docs/METHODOLOGY.md` for the exact meaning of each and for what is not covered.

Suspected bugs of Pacemaker are kept in `findings/`, and the scope of the search and every
run made in `coverage/`; `uv run --locked --group dev python scripts/inventory report`
summarizes both. A finding is what this project suspects, with its evidence; Pacemaker's
developers have not confirmed any of them.

## How this project is made

AI coding agents write the specification, the model, the proofs, the test bed, the tools
and the findings. Each change is to be reviewed, before it is committed, by a person or an
agent that did not write it (`docs/REVIEWING.md`); no check enforces this.

The maintainer directs the work and approves changes of the specification and the
publication of findings, after the agents explain them. The maintainer is not a Pacemaker
developer, so an approval means only that an explanation seemed sound; it is not an
authoritative statement of what Pacemaker is meant to do. What the Lean kernel, the
explorer, the tests and the checks establish is mechanical; whether the specification says
what Pacemaker's documentation means rests on this weaker review.

## Requirements

- [elan](https://github.com/leanprover/elan) with its `bin` directory on `PATH` (for
  example by sourcing elan's `env` file from your shell profile); `lean-toolchain` selects
  Lean `v4.36.0`
- Python 3 (3.12 or later; what the hooks, the differential tests and the test bed run uses
  the standard library only)
- [uv](https://docs.astral.sh/uv/), which runs the development tools `uv.lock` pins
  (ruff, mypy, pytest, ...) for the checks, and the libraries of the inventory's tools
- git
- for the differential tests and the test bed: podman (or another container engine) and
  the oracle image (below)

## Getting started

```sh
git clone --recurse-submodules <this repository>
cd pacemaker-verification
scripts/setup_local.sh      # git hooks, local excludes, local denylist
scripts/check_all.sh        # build and run every check
```

`upstream/pacemaker` is a shallow submodule pinned to the tag `Pacemaker-2.1.11`; after a
clone without `--recurse-submodules`, run `git submodule update --init`.
`scripts/check_all.sh` builds the library, re-checks the proofs and checks the rules of
`AGENTS.md`; it needs neither Pacemaker nor a container.

## The oracle image

The differential tests and the test bed run Pacemaker 2.1.11 in a container image defined
by `oracle/` (Ubuntu 24.04, Pacemaker built from the submodule's commit, also with
AddressSanitizer and UBSan, and the Lean toolchain). Its tag is a hash of its inputs,
printed by `oracle/image-tag.sh`; each campaign in `coverage/campaigns/` records the tag
it ran with. `.github/workflows/image.yml` publishes it as
`ghcr.io/takayuki-nagata/pcmk-verif-ci:<tag>`. To pull and check the one of the current
tree:

```sh
image=ghcr.io/takayuki-nagata/pcmk-verif-ci:$(oracle/image-tag.sh | sed -n 's/^tag=//p')
podman pull "$image"
podman run --rm -i "$image" bash -s -- "$(cat lean-toolchain)" \
    "$(git rev-parse HEAD:upstream/pacemaker)" < oracle/smoke.sh
```

`/usr/share/doc/pcmk-verif-ci/SOURCES.md` in the image points to the corresponding source
of what it redistributes. The image can also be built locally from `oracle/Containerfile`
with the build args `oracle/image-tag.sh` prints.

## Reproducing results

Every result a document cites is a campaign in `coverage/campaigns/`, which records the
commit, the parameters and, where an image was used, its tag. Check out that commit and
run, in that image (with the work tree mounted, as `testbed/README.md` shows):

- first `lake build pcmk-model`, which the differential tests, the explorer and the trace
  validator run;
- a differential test: `oracle/harness/build.sh .lake/harness`, then
  `python3 -I difftest/run.py <scores|dates|rules|cib> --harness .lake/harness --seed 0 --count 100000`;
- an exploration (needs only Lean): `python3 -I explore/run.py <attrd|cib> --bounds '<bounds>'
  --properties <properties> --max-states <n>`, with the values the campaign records;
- test bed runs: `python3 -I testbed/run.py run <scenario> --seed <first seed> --runs <n>`
  (the container needs the privileges `testbed/README.md` lists);
- trace validation of such runs: `python3 -I testbed/validate.py <run directories>`.

Each script's docstring lists its options. Test bed runs depend on timing, so a run with
the same seed need not take the same path. Of the scenarios with fixed steps
(`testbed/README.md`, "Steps"), `attrd-rejoin-restart` and `attrd-rejoin-fenced` (F-0003,
`C-0008`, `C-0009`), `attrd-wait-cluster-merge` (F-0005, `C-0062`, `C-0074`) and
`attrd-election-sync` (F-0007, `C-0063`, `C-0069`) failed as those findings describe in every
recorded run, while `attrd-rejoin-hang` failed in 4 of 10 (`C-0061`): where the steps
cannot set the outcome of the election of the writer, a run may pass.

## Contributions

Issues and pull requests are not accepted. The details of findings are published as
issues on the maintainer's fork of Pacemaker (`findings/README.md`); reporting a finding to
upstream is the maintainer's decision.

## License

GPL-2.0-or-later; see `LICENSE`. Pacemaker itself is GPL-2.0-or-later and
LGPL-2.1-or-later, and is only referenced as a submodule.
