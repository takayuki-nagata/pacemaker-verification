# Methodology

## Three artifacts

1. **Specification** (`PcmkVerif.Spec`): what Pacemaker should do, stated declaratively
   from its documentation (*Pacemaker Explained* and the man pages of the tools). It is
   small, readable, and reviewed by a person; `spec.lock` records every statement so that a
   change cannot pass unnoticed.
2. **Model** (`PcmkVerif.Model`): an executable Lean program that follows the C code of
   Pacemaker 2.1.11 function by function, with a reference to the upstream function in each
   docstring.
3. **Proofs** (`PcmkVerif.Proofs`): theorems that the model satisfies the specification.

Keeping the specification apart from the model is deliberate: a model copied from the C
code reproduces the code's bugs, and a proof that "the model does what the model does"
says nothing. The specification is the independent reading; where the two cannot be
reconciled, the difference is a finding.

## What is proved

For each theorem in `PcmkVerif.Proofs`: the model satisfies the stated property, for every
input. Trusted base:

- the Lean 4 kernel of the toolchain named in `lean-toolchain` (`scripts/run_leanchecker.sh`
  re-checks the compiled declarations with `leanchecker`);
- the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by
  `scripts/lean/CheckAxioms.lean`; `sorry`, `native_decide`, `implemented_by` and custom
  axioms are rejected);
- the statements themselves: a theorem is only as meaningful as its statement, which is why
  `Spec` changes are reviewed.

## What is tested

The differential tests feed the same input to Pacemaker 2.1.11 (the oracle: tools such as
`crm_simulate`, `crm_rule` and `iso8601`, or small C harnesses linked with Pacemaker's
libraries) and to `pcmk-model`, normalize both outputs and compare them. Inputs come from
generators and from upstream's regression corpus (`cts/scheduler`), restricted to the
modeled subset; the model answers `unsupported` outside it, and those cases are skipped,
not counted as agreement.

Agreement on the tested inputs is evidence that the model follows the implementation; it is
not a proof. Each disagreement is kept as a regression input and classified as a bug of the
model, a bug of Pacemaker, or an intended difference.

## Current claims

### Score arithmetic (`lib/common/scores.c`)

Modeled: `pcmk__add_scores`, `pcmk_readable_score` (and `score2char`), `pcmk_parse_score`
with the `strtoll` scan of `pcmk__scan_ll`, and `char2score` (`PcmkVerif.Model.Score`).

**Proved** (`PcmkVerif.Proofs.Score`). The three specification theorems hold for every
score within `±INFINITY` (and, for parsing, every non-`NULL` string of the documented
forms); the facts beyond the documentation hold for every integer:

- `addScores_spec`: addition follows the documented rules (`-INFINITY` added to any score
  is `-INFINITY`; `INFINITY` plus any score other than `-INFINITY` is `INFINITY`) and, as our
  reading of the documented range, adds finite scores as integers bounded to
  `±INFINITY` (`PcmkVerif.Spec.IsScoreAddition`);
- `char2score_spec`: `INFINITY`, `+INFINITY`, `-INFINITY`, `red`, `yellow`, `green` and
  every decimal integer within the bounds read as documented (`PcmkVerif.Spec.IsScoreParser`);
- `readableScore_spec`: every score is displayed as a string that reads back as the same
  score (`PcmkVerif.Spec.IsScoreDisplay`);
- beyond the documentation: addition is commutative, is **not** associative (a finite sum
  that reaches `INFINITY` stays there: `(999999 + 1) + (-1)` is `INFINITY`, while
  `999999 + (1 + (-1))` is 999999), always yields a score, and treats arguments beyond the
  bounds as the bound.

**Tested** (`python3 -I difftest/run.py scores`, harness `oracle/harness/scores.c` linked
with Pacemaker 2.1.11's libcrmcommon): with `--seed 0 --count 100000`, 394,149 requests
compared, all in agreement; 6,803 requests outside the modeled subset (integers beyond a
C `int`, strings that are not ASCII or contain NUL) skipped. The requests cover the
boundaries of every comparison in the code, the inputs of upstream's unit tests, edge cases
of `strtoll` (white space, signs, trailing text, values beyond `long long`) and random
requests, with random values for `red`, `yellow` and `green`.

Finding about Pacemaker: `pcmk__add_scores` adds its arguments before checking them, so
arguments near the limits of `int` (for example `INT_MAX` and 1) overflow a signed `int`,
which is undefined behaviour in C. The overflowed sum is never returned, and the tests
agree on such inputs with the build in the oracle image.

Not covered: how the scheduler sets `red`, `yellow` and `green` from the node health
options (they are inputs here), and strings that are not ASCII.

## What is not covered

Anything outside the modeled subset; the parts of Pacemaker the model does not follow (the
cluster stack, I/O, timing, concurrency between daemons unless modeled explicitly); the
XML parsing of the oracle's input and output, which belongs to the test harness; and the
correctness of the C compiler and of the libraries Pacemaker links with.
