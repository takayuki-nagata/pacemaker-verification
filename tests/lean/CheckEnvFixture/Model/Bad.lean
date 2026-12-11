-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
import CheckEnvFixture.Model.Basic

namespace CheckEnvFixture.Model

-- BAD: no docstring.
def noDoc : Nat := 0

/-- BAD: no upstream line. -/
def noLine : Nat := 0

/-- BAD: the file does not exist.

upstream: lib/common/no_such_file.c:f @ Pacemaker-2.1.11 -/
def missingFile : Nat := 0

/-- BAD: the file does not contain the name.

upstream: lib/common/scores.c:no_such_function_anywhere @ Pacemaker-2.1.11 -/
def missingName : Nat := 0

/-- BAD: another release.

upstream: lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.10 -/
def wrongTag : Nat := 0

/-- BAD: a path out of the submodule.

upstream: ../../lakefile.toml:name @ Pacemaker-2.1.11 -/
def escapes : Nat := 0

/-- BAD: no known form.

upstream: somewhere in scores.c -/
def unknownForm : Nat := 0

/-- BAD: partial outside Cli.

upstream: none (fixture) -/
partial def spin (n : Nat) : Nat := spin n

/-- BAD: partial, through a helper in `where`.

upstream: none (fixture) -/
partial def spinWhere (n : Nat) : Nat := go n
where
  /-- The helper.

  upstream: none (fixture) -/
  go (k : Nat) : Nat := go k

mutual
/-- BAD: mutually partial.

upstream: none (fixture) -/
partial def ping (n : Nat) : Nat := pong n
/-- BAD: mutually partial.

upstream: none (fixture) -/
partial def pong (n : Nat) : Nat := ping n
end

/-- BAD: an ordinary definition by `partial_fixpoint`, which need not terminate when run.

upstream: none (fixture) -/
def fixLoop (n : Nat) : Nat := fixLoop (n + 1)
partial_fixpoint

/-- BAD: a private `partial_fixpoint`.

upstream: none (fixture) -/
private def fixPrivate (n : Nat) : Nat := fixPrivate (n + 1)
partial_fixpoint

mutual
/-- BAD: mutual `partial_fixpoint`.

upstream: none (fixture) -/
def fixA (n : Nat) : Nat := fixB (n + 1)
partial_fixpoint
/-- BAD: mutual `partial_fixpoint`.

upstream: none (fixture) -/
def fixB (n : Nat) : Nat := fixA n
partial_fixpoint
end

/-- BAD: unsafe.

upstream: none (fixture) -/
unsafe def unsafeDef : Nat := 0

/-- upstream: none (fixture) -/
def safeImpl : Nat := 1

/-- BAD: implemented_by.

upstream: none (fixture) -/
@[implemented_by safeImpl] def replaced : Nat := 0

/-- BAD: extern.

upstream: none (fixture) -/
@[extern "fixture_c_function"] def external : Nat := 0

/-- BAD: an axiom.

upstream: none (fixture) -/
axiom fixtureAxiom : False

/-- BAD: sorry.

upstream: none (fixture) -/
theorem sorried : 1 = 2 := sorry

-- BAD: private, and no docstring.
private def hidden : Nat := 0

-- BAD: an internal-looking name, and no docstring.
def _underscore : Nat := 0

/-- BAD: the name occurs only inside longer identifiers.

upstream: lib/common/scores.c:pcmk__add @ Pacemaker-2.1.11 -/
def partOfName : Nat := 0

/-- BAD: forged like the generated `ctorIdx`, but `Forged` is no inductive type.

upstream: none (fixture) -/
unsafe def Forged.ctorIdx._impl : Nat := 0

/-- BAD: implemented by the forged one.

upstream: none (fixture) -/
@[implemented_by Forged.ctorIdx._impl] def Forged.ctorIdx : Nat := 0

end CheckEnvFixture.Model
