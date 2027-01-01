module

public import B0198.Arithmetic.HasseNorm
public import B0198.Arithmetic.FiniteNorm

public section

namespace B0198.Arithmetic

theorem exists_local_nonNorm {K : Type*} [Field K] [NumberField K] (a : Kˣ) (v : Place K)
    (h : nonsplit a v) : ∃ b : Kˣ, ¬ localNorm a b v := by
  cases v with
  | inl p => exact finite_nonNorm a p h
  | inr w => exact ⟨-1, infinite_nonNorm a w h⟩

theorem quadraticNormTheorem : Statements.QuadraticNormTheorem :=
  quadraticNormTheorem_of_local fun _ _ _ a v => exists_local_nonNorm a v

end B0198.Arithmetic
