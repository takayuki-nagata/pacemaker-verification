# pacemaker-verification: Design and Agent Guide

This file is the authority on how the repository is organized and how work is done in it,
for people and for AI agents alike. When it disagrees with another document, this file wins
until the other one is fixed.

## Purpose and scope

The project specifies parts of [Pacemaker](https://github.com/ClusterLabs/pacemaker)
2.1.11 in Lean 4, builds an executable model of them, proves properties of the model, and
checks the model against the real implementation with differential tests. For the daemons,
a multi-node test bed (`testbed/`) runs Pacemaker under injected faults and concurrent
client commands and checks what is visible from outside, and the models of the attribute
manager, of the copies of the CIB and of the controllers are explored exhaustively within
bounds and have to account for the traces of the test bed's runs (trace validation).

What the project claims has four kinds, and documents must keep them apart (see "Current
claims" in `docs/METHODOLOGY.md` for those made so far):

- **Proved:** the model satisfies the specification (`PcmkVerif.Proofs`), checked by the
  Lean kernel, with the trusted base listed in `docs/METHODOLOGY.md`.
- **Explored:** the model satisfies a stated property in every state, or every run,
  reachable within stated bounds (numbers of nodes, steps, client requests and faults of
  each kind), found by exhaustive enumeration. This holds only within those bounds, and
  its trusted base is larger than that of a proof (see `docs/METHODOLOGY.md`).
- **Tested:** the model agrees with Pacemaker 2.1.11 on the inputs the differential tests
  ran, or has the traces of the test bed's runs among its behaviours (trace validation).
  This is evidence, not proof.
- **Checked:** Pacemaker 2.1.11 passed the test bed's external checks (listed in
  `testbed/README.md`) in the recorded runs. No model is involved. This is evidence about
  those runs only, weaker than a tested claim: it says nothing about what Pacemaker should
  do, only that the checks found nothing.

Claims about the distributed behaviour of the daemons hold relative to the fault model and
the assumptions about the environment stated in `docs/METHODOLOGY.md` ("Fault model").
Never write that Pacemaker, or any part of it, is "verified" or "bug-free" without these
qualifications.

The work proceeds by subsystem, smallest and most self-contained first: score arithmetic;
then the distributed behaviour of the daemons under faults and concurrent client commands
(the attribute manager, the CIB, the controller, fencing), with a multi-node test bed;
then the scheduler (rule and date evaluation, resource placement, colocation and ordering
with the transition graph).

## Repository layout

```
PcmkVerif/Spec/     specification: declarative statements (recorded in spec.lock)
PcmkVerif/Model/    executable model that follows the C code; <Area>/Design.lean holds properties
                    read from the C code, and <Area>/Expect.lean expectations of ours that go
                    beyond the documentation (see "Order of writing"; so far for Cib,
                    Controld, Date, Placement and Rule)
PcmkVerif/Proofs/   theorems: Model satisfies Spec, and how it relates to the design and expected
                    properties
PcmkVerif/Cli/      pcmk-model, the JSON-lines entry point for differential tests
PcmkVerif.lean      library root (imports Spec, Model, Proofs; not Cli)
spec.lock           pretty-printed statements of every Spec declaration
scripts/            checks and setup (see "Checks"), and development tools: the inventory,
                    fork_issue.py, spacetime.py (a test bed run as a space-time diagram)
scripts/lean/       Lean meta-programs: CheckEnv.lean, SpecLock.lean
tests/scripts/      unit tests of the Python checks, the difftest driver and the test bed
tests/lean/         Lean libraries of deliberate violations for CheckEnv's tests,
                    ExploreCheck.lean, the explorer's tests on small systems, and
                    TraceCheck.lean, CibTraceCheck.lean and ControldTraceCheck.lean, the trace
                    validators' tests on traces of model runs, ControldCheck.lean and
                    ControldClusterCheck.lean, runs of the model of the controllers
                    replayed, and CibDesignTable.lean and
                    ControldDesignTable.lean, which print a table each for a test to compare
upstream/pacemaker  git submodule: ClusterLabs/pacemaker at tag Pacemaker-2.1.11 (read-only)
oracle/             the oracle container image (see "Oracle image")
oracle/harness/     C programs that call Pacemaker's library functions (for example score
                    arithmetic) and answer like pcmk-model; built inside jobs by
                    oracle/harness/build.sh against the image's /opt/pacemaker, not into it
testbed/            the multi-node test bed (Python): a three-node cluster in one container
                    of the oracle image, fault injection, scenarios, traces, external
                    checks, and corpus/ of failed runs that were problems of the test bed
difftest/           the differential-test driver (Python): request generators per subsystem,
                    run.py feeding the same requests to pcmk-model and to a harness, and
                    corpus/ of inputs that once disagreed, each tagged as a model bug, an
                    implementation bug or an intended difference
explore/            explorations (Python): run.py runs `pcmk-model explore` on a model (the
                    explorer is PcmkVerif/Model/Explore.lean) and records the campaign, and
                    corpus/ holds counterexamples that were errors of the model
trace/corpus/       traces rejected through errors of the model or a reducer (trace validation:
                    testbed/validate.py)
trace/mutants/      errors that testbed/mutate.py puts into a model, one at a time, to see whether
                    trace validation notices them; a change of the model at such a place updates
                    the entry
docs/               METHODOLOGY.md (what is proved, tested and checked), PUBLISHING.md,
                    REVIEWING.md (what a review of a change looks for)
findings/           suspected bugs of Pacemaker, one file each (see "Inventory")
coverage/           the scope of the search per area, the fault vocabulary, and campaigns/
                    with a record of every run that was made (see "Inventory"); design/ lists
                    how each design property is checked (coverage/README.md)
.githooks/          pre-commit, commit-msg, pre-push (enabled by scripts/setup_local.sh)
pyproject.toml      the Python development tools (the dev group) and their settings; uv.lock
                    pins them
.claude/settings.json  Claude Code permissions (no GitHub MCP tools, no file-tool writes
                    to .git/, ask before changing the hooks, the guard or the settings) and
                    the hook running scripts/guard.py before shell commands (see "Upstream
                    and licensing")
```

Toolchain: Lean `v4.36.0` (pinned by `lean-toolchain`), no Lake dependencies (no Mathlib;
adding one is a maintainer decision), Python 3, uv, git. Scripts take these from `PATH` and
never change it. Which libraries the project's Python may use depends on where it runs:

- **The standard library only:** what the hooks run (`scripts/guard.py` included), which has to
  work right after a clone, and what makes the runs: `difftest/`, `explore/run.py`,
  `testbed/run.py` with the modules it imports, and `testbed/agents/`, so that no run depends on
  fetching a package.
- **The `dev` group too:** what reads the test bed's runs afterwards (in `testbed/`: `reduce_*`,
  `design_*`, `expect_cib`, `validate`, `perturb`, `mutate`, `unread`), where a library makes the
  code smaller. None uses one so far, so their commands run with `python3 -I`; a command that
  comes to need one, itself or through a module it imports, is run as `uv run --locked --group
  dev python ...`, and the documents that show it change with it. Nothing of the first kind
  imports these modules.

The development tools (ruff, mypy, pytest, coverage, hypothesis, mutmut, ShellCheck, actionlint,
zizmor) are the `dev` group of `pyproject.toml`, pinned in `uv.lock`; the checks run them with
`uv run --locked --group dev` from the top level of the work tree, and their caches are under
`.lake/`. The inventory (`scripts/inventory/`) and `scripts/fork_issue.py` are development tools
too: they read structured input with libraries of that group (jsonschema, markdown-it-py,
tree-sitter) rather than with regular expressions, and run as `uv run --locked --group dev
python ...`. So is `scripts/spacetime.py`, which draws a run of the test bed as a space-time
diagram for triage with Plotly; no code of the test bed, the difftest driver or the hooks
imports it.

The Python of `scripts/`, `difftest/`, `explore/`, `testbed/` and `tests/` is one set of
packages rooted at the top level of the repository: modules import each other as `from
scripts import inventory`, `from difftest import driver` or `from testbed import checks`,
never by adding a directory to `sys.path` or loading a file with `importlib`. A script that
is run as a file (`python3 -I difftest/run.py`) and imports another module of the project
starts with `if __package__ in (None, ""): sys.path.insert(0, <the top level>)`, and nothing
else does.
Every command line is `main(argv: list[str] | None = None) -> int` (the hook `guard.py`
reads only stdin: `main() -> int`), and the tests call it in-process;
only `tests/scripts/test_entry_points.py` runs the scripts as files (and
`tests/scripts/test_check_env.py` runs `CheckEnv.lean` through lake, and
`tests/scripts/test_setup_local.py` runs `setup_local.sh` and the pre-push hook). Tests do
not measure wall-clock time: keep the algorithms linear instead.

## Oracle image

`oracle/` defines the container image the differential tests run Pacemaker in. Tooling
outside the repository that runs jobs in it only builds, pulls and runs it; its definition
lives here.

- `oracle/Containerfile`: Ubuntu 24.04 (pinned by digest); Pacemaker fetched by the
  submodule's commit, checked, patched with `oracle/patches/*.patch`, built and installed
  in `/opt/pacemaker`, with the source and build tree kept in `/opt/pacemaker-src`; elan and
  the toolchain in `/opt/elan`, both checked by sha256 (`oracle/lean-toolchains.sha256`
  lists the toolchains `lean-toolchain` may name); `SOURCES.md` for the corresponding
  source of what the image redistributes, with the license texts of elan, uv and some
  libraries in the Lean archive that their archives leave out (`oracle/write-sources.sh`).
- `oracle/image-tag.sh`: the only definition of the image tag and build args, a hash of
  the index entries of `lean-toolchain`, the submodule's gitlink and `oracle/` (without
  `harness/`). It refuses to run when those differ from the index.
- `oracle/smoke.sh`: checks a built image (toolchain, build hash, one scheduler input,
  license texts).
- `.github/workflows/image.yml`: on pushes to `main` that change those inputs (or by
  hand), builds the image, runs the smoke test and publishes it as
  `ghcr.io/<owner>/pcmk-verif-ci:<tag>` if that tag does not exist yet.

Changing the toolchain means adding its archive's sha256 to `oracle/lean-toolchains.sha256`
in the same commit, and reviewing what `oracle/write-sources.sh` says the Lean archive
bundles (it refuses another version until then). Patches to Pacemaker go in
`oracle/patches/`, never in the submodule. Locally, podman runs on the host
(`flatpak-spawn --host podman` from a toolbox).

## Layers

| Layer | Contents | Rules |
|---|---|---|
| `Spec` | Types and propositions saying what Pacemaker should do, written from the documentation (*Pacemaker Explained*, *Pacemaker Administration*, the man pages), not from the C code | Imports neither `Model`, `Proofs` nor `Cli`. Every declaration is recorded in `spec.lock`. Changes need the maintainer's approval |
| `Model` | Computable functions that follow the C implementation; in `<Area>/Design.lean` and `<Area>/Expect.lean`, statements of what the C code does and of what we expect of Pacemaker (see "Order of writing") | May import `Spec`. No `partial`; every definition is total and computable |
| `Proofs` | `theorem`s relating `Model` to `Spec`, or to the design and expected properties (these are not **proved** claims) | Only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| `Cli` | `pcmk-model`: reads `{"op": ..., "input": ...}` per line, answers `{"ok": ...}`, `{"unsupported": ...}` or `{"error": ...}`; `pcmk-model explore` explores a model within bounds | Nothing imports it. `partial` is allowed here (I/O loops) |

When the model and the specification disagree, do not bend either to match the other
without recording why: the disagreement is a finding about Pacemaker or about our reading of
its documentation. The model answers `unsupported` for inputs outside the modeled subset;
it never guesses.

### Order of writing

A new model of an area, or a new part of one, is written in this order, so that each step is
written without knowing what the later ones say:

1. **Expected properties** (`Model/<Area>/Expect.lean`, prefix `expect`): what somebody who runs a
   cluster would take for granted, written before the documentation and the C code of that part are
   read for it. Each names the harm of a violation and the faults under which it is expected.
   Write only those whose violation would hurt a user; there may be none.
2. **Specification** (`Spec`): from the documentation. What the documentation supports of an
   expectation is stated there, with the quotation and the maintainer's approval as for any change
   of `Spec`; what goes beyond it stays in `Expect.lean`, whose docstring quotes the text and says
   what it adds. An expectation never enters `Spec` without a text it rests on.
3. **Design properties** (`Model/<Area>/Design.lean`, prefix `design`): what the C code does, read
   from it and written without a procedure, before the model. They say also what can happen, not
   only what always holds, since a model that lacks a step satisfies every property of that step.
   `coverage/design/<area>.json` records how each is checked; until the model exists, it gives
   that as the gap.
4. **Model**, then the proofs, explorations and tests that compare it with the three.

What a later step teaches may correct an earlier one; the commit message says what was learned.
So the losses that are by design are known only after steps 2 and 3: an expectation that counts one
as a violation is narrowed, and its docstring says by what and on which source; or, where that
cannot be stated simply, its docstring names the cases, and every violation is read. That Pacemaker or
the model violates a statement is by itself no reason to weaken it. When the model turns out to
misread the C code, first ask which design property should have shown it, and add or correct that
property before the model is fixed. A disagreement with the design properties is an error of the
model or of our reading of the code; one with `Spec` or an expectation may be a finding, and the
finding says which of the two it is.

Neither kind of property is in `spec.lock` or needs the maintainer's approval, and no document may
present one as approved, or as documented beyond the text it quotes ("Design properties" and
"Expected properties" in `docs/METHODOLOGY.md`). Models written before this rule (the scores, the
attribute manager) get these properties when they are extended, for the part that is added. An area
that is a single module (`Model/Score.lean`) is split first, as a module with submodules may only
import.

### Traceability

Every `Model` definition names what it models in its docstring:

```
upstream: lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11
```

What comes from the C library, or has no counterpart upstream, says so instead:
``upstream: C library `LLONG_MAX` `` or `upstream: none (<why>)`. Instances (derived ones
included) need no line of their own, so a hand-written instance only wraps traced
definitions. `scripts/lean/CheckEnv.lean` checks that every other `Model` declaration has
such a line and, for the first form, that the file exists in the submodule and contains the
name as an identifier.

Read the upstream source in `upstream/pacemaker` (`git submodule update --init` after a
fresh clone). Never edit files inside the submodule; `scripts/check_upstream.sh` fails if
anything there changed. Move the submodule to another release only when the maintainer
decides to.

## Checks

`scripts/check_all.sh` runs, in order:

1. `lake build` and `lake exe pcmk-model --version`
2. `scripts/run_leanchecker.sh`: the toolchain's `leanchecker` re-checks the compiled
   declarations of every module under `PcmkVerif/`, one module at a time (a module with
   submodules, such as the root, is skipped: it may only import)
3. `scripts/check_upstream.sh`: the submodule is at the tag's commit and unchanged
4. `lake env lean --run scripts/lean/CheckEnv.lean`: in the compiled environment, the
   library imports only itself and the toolchain and has no `initialize` code, every
   declaration depends only on the standard axioms, the layers import in the allowed
   direction, nothing is `unsafe`, `@[extern]` or `@[implemented_by]`, `partial` only in
   `Cli`, every `Model` declaration has its `upstream:` line ("Traceability"), a module
   with submodules declares nothing, and every module outside `Cli` is imported by the
   library root `PcmkVerif` (which is all `SpecLock.lean` reads)
5. `lake env lean --run scripts/lean/SpecLock.lean --check`: `spec.lock` matches `Spec`
6. `scripts/check_python.sh`: ruff and mypy (strict, the tests included)
7. `scripts/check_shell.sh`: ShellCheck over the shell scripts, actionlint and zizmor over
   the workflows
8. `scripts/check_tests.sh`: the tests (`tests/`) in one pytest run under branch coverage;
   every measured file keeps the floor `scripts/check_coverage.py` records for it (raise a
   floor freely, lower it only with the reason in the commit message)
9. `scripts/inventory check`: the findings, the coverage records and the values documents
   state of campaigns are consistent (see "Inventory")
10. `scripts/check_public_safety.py --tree` (see "Public safety")

CI (`.github/workflows/ci.yml`) installs the toolchain and builds with
`leanprover/lean-action`, installs uv, then runs the same script.

Not part of `check_all.sh`, because it takes about an hour and a half and memory that the
machine running the other checks may not have: mutation testing of the core of the tooling
(the differential tests' comparison, the inventory, the test bed's checks, the reducers and
the driver of trace validation), configured in `[tool.mutmut]` of `pyproject.toml`. Run it
in the oracle image on a host with enough memory, with limits on memory and processors:
`ulimit -v 1500000; uv run --locked --group dev mutmut run --max-children 2` (the limit in
KiB per process ends a mutant that loops while it collects data), then `uv run --locked
--group dev python scripts/check_mutants.py`, which requires each mutated file to keep the
share of killed mutants that `FLOORS` records (raised and lowered like the coverage floors).
Run it after changing those modules or their tests. mutmut counts a mutant that makes the
tests time out as killed, so a loaded host can only raise the score.

## Inventory

`findings/` and `coverage/` record what was found and how far the search went; the formats
are in `findings/README.md` and `coverage/README.md`, and `scripts/inventory` creates,
checks and reports them (here and in the other documents, `scripts/inventory <command>`
stands for `uv run --locked --group dev python scripts/inventory <command>`).

- Every disagreement, failed proof attempt that reveals a difference between `Model` and
  `Spec`, counterexample of an exploration and violation seen in a test run ends up either
  as a finding (when Pacemaker or its documentation may be wrong) or in the regression
  corpus (when the model was wrong). A campaign with failures lists the findings and
  corpus files its failures were triaged to. When instead an expected or design property was
  wrong, it is corrected and the run repeated; the run that showed it is not made a campaign, nor
  is one whose only violations are cases that the property's docstring names as not meant.
- Every differential test, exploration or trace validation whose result a document cites
  is recorded as a campaign (`difftest/run.py --campaign` or `explore/run.py --campaign`,
  then `scripts/inventory add-campaign`), run on a committed tree. A document that states a
  campaign's numbers marks them (`<!-- inv {"C-NNNN": {"result.compared": n}} -->`), and the
  check compares the mark with the record.
- Before reporting a finding upstream, check whether upstream's development branch still
  has the problem and record it in `upstream_main`.
- A suspected bug that may be a security problem is not committed before it is disclosed;
  keep it in the private directory described in `findings/README.md`.

## Agent workflow rules

### Before every commit (mandatory)

Run `scripts/check_all.sh`; do not commit unless it passes. Never bypass the git hooks
(`--no-verify`, `core.hooksPath` changes, `-c` overrides); if a hook is wrong, fix the hook
in its own change. Then have the staged change reviewed by a person or an agent that did
not write it, and fix or dispute every finding, as `docs/REVIEWING.md` describes. No check
enforces this step; it is required all the same.

### Forbidden in `PcmkVerif/`

`sorry`, `admit`, any `axiom` declaration, `native_decide`, `implemented_by`, `extern`,
`unsafe`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `debug.skipKernelTC`, `initialize`,
imports from outside the library and the toolchain, and `partial` outside `Cli`.
`CheckEnv.lean` rejects them, or their effect, in the compiled environment, and leanchecker
re-checks what `debug.skipKernelTC` would let through; the pre-commit hook's
`check_lean_hygiene.py --staged` only catches an obvious `sorry` or `debug.skipKernelTC`
early. Do not work around these checks (for example with macros that expand to a forbidden
construct); a proof that needs one of them is not finished.

### Specification changes

`Spec` and `spec.lock` define what the project claims. An agent may propose a change, but
does not make it on its own authority:

1. explain the change and why it is needed (a documented behavior, an observed behavior,
   a mistake in the old statement);
2. run `lake env lean --run scripts/lean/SpecLock.lean --update` and show the diff of
   `spec.lock`;
3. wait for the maintainer's approval before committing it.

Weakening a statement so that a proof goes through is a specification change.

The maintainer is not a Pacemaker developer: an approval means that the explanation seemed
sound, not that the statement is authoritative (see "Who
checks what" in `docs/METHODOLOGY.md`). So the explanation must stand on its own: quote the
documentation the statement rests on, say in plain words what the statement requires and
where it goes beyond the documentation's words, and give an example of a run it allows and
one it forbids. Documents must not present an approval as more than this.

### Dividing work among agents

- Implementing, proving and fixing stay in one agent: a proof is a tight loop of writing,
  checking and reading errors, and a new agent would have to rebuild the context.
- Use a separate agent for what gains from fresh eyes or a short report: an independent
  review of a finished change (above all, whether each theorem states what its docstring
  and the documents claim, and whether `Spec` matches Pacemaker's documentation); running a
  long check and reporting the verdict with its decisive log lines; broad searches of the
  upstream source.
- A reviewer does not take the author's word: it reads the code, the statements and the
  logs itself, and confirms that results belong to the commit under review.
- Give each agent the commit, the files and the question; it starts without context.
- What a review looks for, how severe a finding is, and when a finding may be disputed
  differ between the formal layer and the helper code: see `docs/REVIEWING.md`.

### Commits

One logical change per commit. Messages describe the change by its content. They do not
refer to local notes, plans or item numbers kept outside the repository.

## Public safety

The repository is public, or kept private only until it is first published. Nothing
environment-specific or private may enter it: no absolute paths of anyone's home
directory, host or container names, private addresses, credentials or tokens, and no
references to notes, plans or other files kept only locally. This applies to file
contents, file names, commit messages and author identities.

`scripts/check_public_safety.py` enforces this with two sets of rules:

- generic rules kept in the repository, which also run in CI over the whole history
  (`.github/workflows/public-safety.yml`, together with gitleaks); and
- a local denylist kept in the git directory (never committed), which the git hooks apply
  before every commit and push. `scripts/setup_local.sh` creates it; maintainers add
  entries to it. Do not copy its contents anywhere.

Commit messages are also checked for references to upstream issues and pull requests
(`ClusterLabs/pacemaker#<n>` or a link to one): once pushed to a public repository, they
would add a cross-reference to upstream's timeline. Describe an upstream issue by its
content instead.

Run `scripts/setup_local.sh` once after cloning. A finding is fixed by removing the text.
A generic rule may be waived for a line with `public-safety: allow <rule> <reason>`, or for
files in `.public-safety-allow`, only for text that is meant to be public (for example a
documentation example); secrets and local denylist entries cannot be waived.
`docs/PUBLISHING.md` has the checklist for making the repository public.

## Upstream and licensing

This project is licensed under GPL-2.0-or-later (`LICENSE`). Pacemaker is licensed under
GPL-2.0-or-later and LGPL-2.1-or-later; the model follows its code, so keep the project's
license compatible with both. Upstream is referenced through the submodule only; do not
copy upstream files into the repository (test inputs derived from upstream's test corpus
keep their origin in a comment or a sidecar file).

Nothing is ever created on the upstream repository (ClusterLabs/pacemaker) by agents or by
the project's tools: no issues, pull requests, comments, reviews, releases or pushes.
Reporting a finding upstream is the maintainer's decision and is done by hand (the
finding's `report`). The details of findings are published instead as issues on the
maintainer's fork, `takayuki-nagata/pacemaker`, with `scripts/fork_issue.py` and only after
the maintainer agrees (see `findings/README.md`). These guards back this rule:

- `.claude/settings.json` denies the GitHub MCP tools (gh is the only way to GitHub).
  `scripts/guard.py`, a PreToolUse hook there, stops obvious slips in shell commands: it
  denies `gh issue`/`gh pr`/`gh release` writes without `--repo` naming the fork (in the
  submodule or a clone of a fork, gh targets upstream; `gh repo edit` may instead name the
  fork or this repository right after `edit`), such writes that name ClusterLabs
  or `@` mention someone, `gh api` writes to ClusterLabs, `--no-verify` and
  `git commit -n`, and removing or moving files inside `.git`; it asks before setting
  `core.hooksPath` and `git commit-tree`. It reads the command as words, not as a shell
  would run it: it is a guard against mistakes, not a sandbox.
- `scripts/setup_local.sh` makes git itself refuse pushes to ClusterLabs: in this
  repository and in the submodule, `url.<path>.pushInsteadOf` rewrites the usual spellings
  of its GitHub URLs (https, ssh, scp-like) into a path that does not exist, and the
  submodule's remotes get a push URL that fails. The pre-push hook refuses any other
  spelling (`github.com[:/]clusterlabs/`, case ignored).
- `scripts/fork_issue.py` refuses text that would reach upstream from the fork:
  references to upstream issues or pull requests, and `@` mentions; the commit-msg and
  pre-push hooks refuse such references in commit messages.

Do not work around these guards; if one is wrong, fix it in its own change.
