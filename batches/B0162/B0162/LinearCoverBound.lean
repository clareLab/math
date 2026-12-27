module

public import B0162.LinearCover
public import B0162.ReedMullerBound

@[expose] public section

namespace B0162

open Finset

theorem two_rpow_sub_logb {n : ℕ} {c : ℝ} (hc : 0 < c) (t : ℕ) :
    (2 : ℝ) ^ ((t : ℝ) - (n - Real.logb 2 c)) = 2 ^ t * (c / 2 ^ n) := by
  rw [show (t : ℝ) - (n - Real.logb 2 c) = (t - n) + Real.logb 2 c by ring, Real.rpow_add two_pos,
    Real.rpow_logb (by norm_num) (by norm_num) hc, Real.rpow_sub two_pos, Real.rpow_natCast,
    Real.rpow_natCast]
  ring

theorem sub_logb_nonneg {n : ℕ} (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) :
    0 ≤ (n : ℝ) - Real.logb 2 C.card := by
  have h0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have h1 : (C.card : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (card_le_univ C).trans_eq (by simp)
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  linarith

theorem sub_logb_le_finrank {n : ℕ} (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (hU : ∀ x, ∃ c ∈ C, x - c ∈ U) :
    (n : ℝ) - Real.logb 2 C.card ≤ Module.finrank (ZMod 2) U := by
  have h0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have h1 : (2 : ℝ) ^ n ≤ C.card * 2 ^ Module.finrank (ZMod 2) U := by
    exact_mod_cast card_le_card_mul_of_cover C U hU
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_mul h0.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at this
  linarith

theorem linear_cover : Statements.LinearCover := by
  intro n d C hd hC hne s
  obtain ⟨m, P, hPdeg, hPC⟩ := hC
  have hP : ∀ i, P i ∈ reedMuller (Fin n) d := fun i => hasDegreeAtMost_iff.1 (hPdeg i)
  have h0 : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hs : 0 ≤ s := sub_logb_nonneg C hne
  refine ⟨fun t ht => ?_, fun U hU => sub_logb_le_finrank C hne U hU,
    (reedMullerDim_ceil_bound d hd hs).2.2⟩
  have e : (2 : ℝ) ^ ((t : ℝ) - s) = 2 ^ t * (C.card / 2 ^ n) := two_rpow_sub_logb h0 t
  rw [e] at ht
  exact exists_cover_of_lt P hP C hPC t ht

end B0162
