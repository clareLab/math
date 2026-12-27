module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import SelbergDefinitions.Artin.Psi

@[expose] public section

noncomputable section
open NumberField

namespace Selberg.Artin

def e3 (q : ℕ) : ℕ := q.factorization 3

def qc (q : ℕ) : ℕ := q / 3 ^ e3 q

def aexp (q : ℕ) : ℕ := if e3 q ≤ 2 then 4 else 2 * e3 q - 1

end Selberg.Artin
