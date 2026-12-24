# Reviewing changes

Every commit is reviewed before it is made, by a person or an agent that did not write it.
This document says what a review looks for and how its findings are handled. No check
enforces the review: `scripts/check_all.sh` and the git hooks check what can be checked
mechanically, and the review covers the rest.

## Procedure

1. The author stages the change (`git add <paths>`), leaves nothing else in the work tree
   (`git status --porcelain` prints nothing: `scripts/check_all.sh` checks the work tree,
   untracked files included, not the index), runs `scripts/check_all.sh`, and notes the
   staged tree (`git write-tree`).
2. The reviewer gets the tree, the files, and the question: what the change is meant to do
   and what to look at. A reviewer starts without context and does not take the author's
   word: it reads the code, the statements and the logs itself, and confirms that results
   belong to the tree under review.
3. The reviewer answers with a list of findings, each with its severity, its place
   (`file:line`), the problem and a suggested fix, and for high and medium findings a
   concrete scenario where it goes wrong; and says so when a severity has no findings.
4. The author fixes each finding in the change or disputes it (see "Disputes").
5. After any change to the tree, the author runs `scripts/check_all.sh` again on the new
   tree. When high or medium findings were fixed, the reviewer also reviews the difference
   from the reviewed tree, until no high or medium finding is open.

## Severity

- **high**: the change makes the project claim something it has not shown (a theorem that
  does not state what its docstring or the documents say; a document that overstates a
  claim, its kind or its bounds; a test or check that passes when it should fail), loses
  or corrupts recorded results, or breaks a rule of `AGENTS.md` (a specification change
  without the maintainer's approval, public safety, upstream, the forbidden constructs).
- **medium**: wrong behaviour in the intended use that the checks do not catch, a
  regression of something the previous version did, a document that misdescribes how a
  tool behaves.
- **low**: clarity, simplicity, naming, missing tests of cases that work, wording.

## What to look for

### The formal layer and the claims

`PcmkVerif/Spec`, `Model`, `Proofs` and `Cli`, `spec.lock`, and what states or records the
claims: `docs/METHODOLOGY.md`, the README files (`testbed/README.md` lists the external
checks behind checked claims), `findings/`, `coverage/`, and the corpora `difftest/corpus/`,
`testbed/corpus/`, `explore/corpus/` and `trace/corpus/`. The project's claims rest on
these; review them as thoroughly as the question allows.

- `Spec` follows Pacemaker's documentation (*Pacemaker Explained*, *Pacemaker Administration*, the
  man pages), not the C code. Ask
  whether each statement is what the documentation says, and whether a reading that goes
  beyond its words is explained. A change of `Spec` or `spec.lock` needs the maintainer's
  approval; weakening a statement so that a proof goes through is such a change. That
  approval rests on the author's explanation (`AGENTS.md`, "Specification changes"), so
  the review is the main check that a statement means what the explanation says.
- A document that presents the maintainer's approval, or a finding's status, as a review
  by Pacemaker's developers or as an authoritative statement of Pacemaker's intended
  behaviour overstates a claim.
- `Model` follows the C code of Pacemaker 2.1.11. Check each definition against the
  function its `upstream:` line names (`CheckEnv.lean` only checks that the name occurs in
  that file): that it is the right function, that an `upstream: none (...)` reason is
  true, that C's types are reproduced (widths, signedness, saturation, what happens where C
  has undefined behaviour), and the edge cases (empty input, the order of evaluation).
  Inputs outside the modeled subset answer `unsupported`; the model never guesses.
- Design properties (`Model/<Area>/Design.lean`) say what the C code does: check each against the
  lines it names, not against the model, and that what can happen is stated, not only what always
  holds. Expected properties (`Model/<Area>/Expect.lean`) rest on no authority: ask what harm a
  violation does, whether a loss by design would count as one, whether the documentation says more
  of it than the docstring quotes (what it supports belongs in `Spec`), and that nothing presents
  them as approved, or as documented beyond that.
  A new model comes after both ("Order of writing" in `AGENTS.md`).
- `Cli` maps JSON to `Model` and back: check the mapping and when it answers
  `unsupported`, since every tested claim goes through it.
- A theorem relates `Model` to `Spec`, or to the design or expected properties (not `Model` to
  itself, nor to a restatement of `Spec` inside `Proofs`; and one about those properties is not
  presented as a proved claim), quantifies over the whole input domain the documents claim, and
  has hypotheses that can hold (an example shows it). Its statement says what its
  docstring and the documents say, no more.
- Documents and records keep the four kinds of claims (proved, explored, tested, checked)
  apart, state the bounds and the fault model where they apply, and never call Pacemaker
  or a part of it "verified" or "bug-free" without the qualifications of `AGENTS.md`.
- A disagreement between `Model` and `Spec` is a finding about Pacemaker or about our
  reading of its documentation, recorded as `AGENTS.md` says; not bent away.

### Helper code

`scripts/`, `tests/`, `difftest/` and `testbed/` (except their corpora), `oracle/`, the
hooks and the workflows. Look for correctness in the intended use, simplicity and
maintainability.

- The checks and the test bed report what they find: a check that passes when it should
  fail, or a test that passes for a reason other than the one it names, is high.
- The guards (the Claude Code hook, the git hooks, the public-safety check) prevent
  mistakes; they are not a sandbox. Do not report ways around them through shell
  obfuscation, nested interpreters, unusual quoting or other inputs nobody writes by
  accident, nor unrealistic pathological inputs. A gap that an ordinary command falls into
  is a finding.
- Prefer findings that make the code smaller. Where Lean's environment, git's
  configuration or structured data can answer a question, parsing source text or prose
  with regular expressions instead is a finding.

## Disputes

A finding may be disputed when it is wrong (the scenario cannot happen, or the behaviour is
intended and documented) or out of scope by the standards above. The dispute gives the
reason, and the maintainer decides. A disputed high or medium finding holds the commit
until the maintainer has decided; a disputed low finding may be committed, with the dispute
reported to the maintainer. A finding is not disputed only because fixing it is costly, and
is not dropped silently.
