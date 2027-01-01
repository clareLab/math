module

public import B0198.Arithmetic.RayCount
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def harmonicSum (f : IntegralIdeal K → ℂ) (X : ℝ) :=
  ∑ I ∈ idealsUpTo K X, f I / (idealNorm I : ℂ)

noncomputable def partialSum (f : IntegralIdeal K → ℂ) (n : ℕ) :=
  ∑ I ∈ idealsUpTo K n, f I

noncomputable def harmonicRemainder (f : IntegralIdeal K → ℂ) (n : ℕ) :=
  harmonicSum f n - partialSum f n / ((n : ℂ) + 1)

theorem harmonicRemainder_step (f : IntegralIdeal K → ℂ) (n : ℕ) :
    harmonicRemainder f (n+1) = harmonicRemainder f n +
      partialSum f (n+1) / ((n : ℂ) + 1) / ((n : ℂ) + 1 + 1) := by
  let g (I : IntegralIdeal K) := f I / (idealNorm I : ℂ) - f I / ((n : ℂ) + 1)
  have he : ∑ I ∈ idealsUpTo K n, g I = ∑ I ∈ idealsUpTo K (n+1 : ℕ), g I := by
    refine sum_subset ?_ ?_
    · intro I hi
      rw [mem_idealsUpTo (Nat.cast_nonneg _)] at hi ⊢
      exact hi.trans (Nat.cast_le.mpr (Nat.le_succ n))
    intro I hi hn
    rw [mem_idealsUpTo (Nat.cast_nonneg _), idealNorm, Nat.cast_le] at hi hn
    have hu : Ideal.absNorm I.val = n + 1 := le_antisymm hi (Nat.succ_le_of_lt (not_le.mp hn))
    simp [g, idealNorm, hu]
  simp only [g, sum_sub_distrib, ← sum_div] at he
  change harmonicRemainder f n = harmonicSum f (n+1 : ℕ) -
    partialSum f (n+1) / ((n : ℂ) + 1) at he
  rw [he, harmonicRemainder, Nat.cast_succ (R := ℂ)]
  have ha : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hb : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  field_simp
  ring

theorem harmonicSum_floor (f : IntegralIdeal K → ℂ) (X : ℝ) :
    harmonicSum f (⌊X⌋₊ : ℕ) = harmonicSum f X := by
  simp [harmonicSum, idealsUpTo]

end B0198.Arithmetic
