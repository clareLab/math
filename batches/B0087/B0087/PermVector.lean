module

public import B0087.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0087

open Finset Equiv

variable {I : Type*} [DecidableEq I]

theorem permVector_apply (p : Perm I) (c : I × I) :
    permVector p c = if p c.1 = c.2 then 1 else 0 := by
  simp [permVector, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem permVector_eq_one_iff (p : Perm I) (c : I × I) : permVector p c = 1 ↔ p c.1 = c.2 := by
  rw [permVector_apply]
  split_ifs with h <;> simp [h]

theorem permVector_eq_zero_iff (p : Perm I) (c : I × I) : permVector p c = 0 ↔ p c.1 ≠ c.2 := by
  rw [permVector_apply]
  split_ifs with h <;> simp [h]

theorem permVector_nonneg (p : Perm I) (c : I × I) : 0 ≤ permVector p c := by
  rw [permVector_apply]
  split_ifs <;> norm_num

theorem permVector_binary (p : Perm I) (c : I × I) :
    permVector p c = 0 ∨ permVector p c = 1 := by
  rw [permVector_apply]
  split_ifs <;> simp

theorem permVector_ne_zero [Nonempty I] (p : Perm I) : permVector p ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := congr_fun h (i, p i)
  rw [permVector_apply] at h1
  simp at h1

theorem permVector_separate (p q : Perm I) (h : p ≠ q) :
    ∃ c, permVector p c = 1 ∧ permVector q c = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra hno
    push Not at hno
    exact h (Equiv.ext hno)
  exact ⟨(i, p i), (permVector_eq_one_iff _ _).mpr rfl,
    (permVector_eq_zero_iff _ _).mpr (Ne.symm hi)⟩

theorem permVector_row_sum [Fintype I] (p : Perm I) (i : I) : ∑ j, permVector p (i, j) = 1 := by
  simp [permVector_apply]

theorem permVector_col_sum [Fintype I] (p : Perm I) (j : I) : ∑ i, permVector p (i, j) = 1 := by
  simp [permVector_apply, ← Equiv.eq_symm_apply]

end B0087
