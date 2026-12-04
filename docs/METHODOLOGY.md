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

## What is not covered

Anything outside the modeled subset; the parts of Pacemaker the model does not follow (the
cluster stack, I/O, timing, concurrency between daemons unless modeled explicitly); the
XML parsing of the oracle's input and output, which belongs to the test harness; and the
correctness of the C compiler and of the libraries Pacemaker links with.
