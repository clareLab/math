module

public import B0198.Arithmetic.IdealLattice

public section

namespace B0198.Arithmetic

open NumberField NumberField.InfinitePlace NumberField.Units Filter
open scoped Classical Real

theorem classNumber_mul_regulator (K : Type*) [Field K] [NumberField K] :
    (classNumber K : ℝ) * ZLattice.covolume (unitLattice K) *
        (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K) =
      dedekindZeta_residue K * torsionOrder K * Real.sqrt (absoluteDiscriminant K) := by
  have ht : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
  have hd : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have hr := Real.sqrt_pos_of_pos (abs_pos.mpr hd)
  rw [dedekindZeta_residue_def, regulator, absoluteDiscriminant]
  field_simp

theorem idealCount_linear_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ((idealsUpTo K Y).card : ℝ) ≤ C * Y := by
  let c := dedekindZeta_residue K + 1
  have hc : 0 < c := add_pos (dedekindZeta_residue_pos K) one_pos
  obtain ⟨B, hB⟩ := eventually_atTop.1
    ((idealCount_limit K).eventually (gt_mem_nhds (lt_add_one (dedekindZeta_residue K))))
  refine ⟨c + (idealsUpTo K B).card, add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg _), ?_⟩
  intro Y hY
  by_cases h : Y < 1
  · have he : idealsUpTo K Y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hi
      exact h.not_ge ((one_le_idealNorm I).trans ((mem_idealsUpTo hY I).mp hi))
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (add_nonneg hc.le (Nat.cast_nonneg _)) hY
  have hy : 1 ≤ Y := le_of_not_gt h
  rcases le_total B Y with hb | hb
  · have hlt : ((idealsUpTo K Y).card : ℝ) / Y < c := hB Y hb
    exact ((div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hy)).mp hlt).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hY)
  · have hsub : idealsUpTo K Y ⊆ idealsUpTo K B := fun I hi =>
      (mem_idealsUpTo (hY.trans hb) I).mpr (((mem_idealsUpTo hY I).mp hi).trans hb)
    calc
      _ ≤ ((idealsUpTo K B).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ((idealsUpTo K B).card : ℝ) * Y := le_mul_of_one_le_right (Nat.cast_nonneg _) hy
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) hY

end B0198.Arithmetic
