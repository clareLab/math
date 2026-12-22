module

public import B0028.SlicePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

private theorem two_cases {R a m n : ℕ} (pos : 0 < n)
    (hR : R^(5*n+13) ≤ 8*m^3) (ha : a^5 ≤ m) :
    R^n * R^n ≤ m ∨ R^n * (4*a^2) ≤ m := by
  by_cases hR1 : R ≤ 1
  · left
    rcases Nat.eq_zero_or_pos R with zero|one
    · simp [zero, pos.ne']
    have eq : R = 1 := by omega
    rw [eq, one_pow, one_mul]
    by_contra! h
    rw [eq, one_pow, show m = 0 by omega] at hR
    norm_num at hR
  right
  have h8 : 8*4^5 ≤ R^13 :=
    Nat.pow_le_pow_left (show 2 ≤ R by omega) 13
  have hcube : (R^n)^5 * 4^5 ≤ m^3 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      _ = (R^n)^5*(8*4^5) := by ring
      _ ≤ (R^n)^5*R^13 := Nat.mul_le_mul_left _ h8
      _ = R^(5*n+13) := by rw [← pow_mul, Nat.mul_comm n, ← pow_add]
      _ ≤ _ := hR
  by_contra! h
  apply (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).not_ge
  calc
    _ = ((R^n)^5 * 4^5) * (a^5)^2 := by ring
    _ ≤ m^3 * m^2 := Nat.mul_le_mul hcube (Nat.pow_le_pow_left ha 2)
    _ = m^5 := by ring

variable {K I : Type*} [Field K] [Fintype I] {S T : Tensor I K}

theorem AfterMerging.six_block (hST : AfterMerging S T) (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (6*n+13)) (tensorPower T n) := by
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun _ _ _ => 0, fun y => isEmptyElim (y 0 ⟨0, pos⟩)⟩
  | inr nonempty =>
    obtain ⟨a, p₀, u₀, v₀, e₀, hlow⟩ := exists_max_rank_sliceMatrix (tensorPower S n)
    obtain ⟨m, p, u, v, e, hhigh⟩ := exists_max_rank_sliceMatrix (tensorPower S (5*n+13))
    have hamp := rank_sliceMatrix_pow_le S n 5 13 pos (by decide) p₀ u₀ v₀ hhigh
    rw [e₀] at hamp
    have hloc := hhigh.local_bound p
    rw [curryPerm_tensorPower, rank_flattening_tpow] at hloc
    have hrank := Nat.pow_le_pow_left (hST.local_rank p) n
    rw [show 6*n+13 = n+(5*n+13) by omega]
    apply restricts_tensorPower_add S T p n (5*n+13)
    rcases two_cases pos hloc hamp with hb|hs
    · apply kron4_restricts ((hST p).pow n) _ u v
      rw [rank_flattening_tpow, rank_flattening_tpow, e]
      exact (Nat.mul_le_mul_right _ hrank).trans hb
    have hsm := hlow.slicesRankLE p
    rw [curryPerm_tensorPower] at hsm
    apply kron4_restricts_of_slicesRankLE ((hST p).pow n) hsm _ u v
    rw [rank_flattening_tpow, e]
    exact (Nat.mul_le_mul_right _ hrank).trans hs

theorem AfterMerging.one_sixth (hST : AfterMerging S T) : 1/6 ≤ conversionRate S T := by
  have hle (n : ℕ) (pos : 0 < n) :
      (n : ENNReal) / ((6*n+13 : ℕ) : ENNReal) ≤ conversionRate S T :=
    le_iSup_of_le (6*n+13) (le_iSup_of_le n (le_iSup_of_le (by omega : 0 < 6*n+13)
      (le_iSup_of_le (hST.six_block n pos) le_rfl)))
  by_contra! hlt
  have ne : (1/6 : ENNReal) ≠ ⊤ := by norm_num
  have hlt' := (ENNReal.toReal_lt_toReal hlt.ne_top ne).mpr hlt
  norm_num at hlt'
  let r := (conversionRate S T).toReal
  have hpos : 0 < 1-6*r := by unfold r; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (13*r/(1-6*r))
  have pos : 0 < n := by
    have := (div_nonneg (mul_nonneg (by norm_num) (ENNReal.toReal_nonneg (a := conversionRate S T)))
      hpos.le).trans_lt hn
    exact_mod_cast this
  have hr := ENNReal.toReal_mono hlt.ne_top (hle n pos)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  push_cast at hr
  have a := (div_lt_iff₀ hpos).mp hn
  have b := (div_le_iff₀ (by positivity : 0 < 6*(n : ℝ)+13)).mp hr
  unfold r at a
  linarith

theorem sixth
    (hST : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    1/6 ≤ conversionRate S T ∧ 1/6 ≤ conversionRate T S :=
  ⟨(linear_of_grouped hST).one_sixth, (linear_of_grouped (grouped_symm hST)).one_sixth⟩

end
end B0028
