module

public import B0092.Orth.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0092

open Finset Real

variable {n : ℕ}

theorem norm_one_add_exp (a : ℝ) :
    ‖1 + Complex.exp (↑(2 * π * a) * Complex.I)‖ = 2 * |Real.cos (π * a)| := by
  have h : 1 + Complex.exp (↑(2 * π * a) * Complex.I) =
      Complex.exp (↑(π * a) * Complex.I) * (2 * Complex.cos ↑(π * a)) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : (↑(π * a) : ℂ) * Complex.I + ↑(π * a) * Complex.I =
        ↑(2 * π * a) * Complex.I := by
      push_cast
      ring
    have e2 : (↑(π * a) : ℂ) * Complex.I + -↑(π * a) * Complex.I = 0 := by ring
    rw [e1, e2, Complex.exp_zero, add_comm]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← Complex.ofReal_cos,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem sum_exp_cube (a : Fin n → ℝ) :
    ∑ x : Fin n → Bool, Complex.exp (↑(2 * π * ∑ j, a j * ((x j).toNat : ℝ)) * Complex.I) =
      ∏ j, (1 + Complex.exp (↑(2 * π * a j) * Complex.I)) := by
  have h1 : ∀ j, 1 + Complex.exp (↑(2 * π * a j) * Complex.I) =
      ∑ b : Bool, Complex.exp (↑(2 * π * (a j * (b.toNat : ℝ))) * Complex.I) := by
    intro j
    simp [add_comm]
  rw [prod_congr rfl fun j _ => h1 j, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

theorem abs_cos_pi_mul_le (a : ℝ) :
    |Real.cos (π * a)| ≤ Real.exp (-2 * (a - round a) ^ 2) := by
  set u := a - round a with hu
  have hu2 : |u| ≤ 1 / 2 := abs_sub_round a
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have h1 : |Real.cos (π * a)| = Real.cos (π * |u|) := by
    have e : π * a = π * u + (round a : ℤ) * π := by
      rw [hu]
      ring
    rw [e, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs (π * u), abs_mul, abs_of_pos Real.pi_pos]
    refine abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have := Real.pi_pos
      nlinarith
    · nlinarith [Real.pi_pos]
  have h2 : Real.cos (π * |u|) ≤ 1 - 2 * u ^ 2 := by
    set t := π * |u| / 2 with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ π / 2 := by
      rw [ht]
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin ht0 ht1
    have hst : 2 / π * t = |u| := by
      rw [ht]
      field_simp
    rw [hst] at hsin
    have hsq : u ^ 2 ≤ Real.sin t ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ hu0 hsin 2
    have hc : Real.cos (π * |u|) = 1 - 2 * Real.sin t ^ 2 := by
      rw [show π * |u| = 2 * t by rw [ht]; ring, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq t
      linarith
    rw [hc]
    linarith
  have h3 := Real.add_one_le_exp (-2 * u ^ 2)
  rw [h1]
  linarith

theorem sum_sq_sub_round_le (a : Fin n → ℝ) (y : ℝ) (ξ : (Fin n → Bool) → ℝ)
    (hint : ∀ x, ∃ z : ℤ, (∑ j, a j * ((x j).toNat : ℝ)) - y - ξ x = z) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * π ^ 2 * η ≤ 1 / 16) (hrow : ∑ x, ξ x ^ 2 ≤ η * 2 ^ n) :
    ∑ j, (a j - round (a j)) ^ 2 ≤ 2 * π ^ 2 * η := by
  set S : (Fin n → Bool) → ℝ := fun x => ∑ j, a j * ((x j).toNat : ℝ) with hS
  have hexp : ∀ x, Complex.exp (↑(2 * π * S x) * Complex.I) =
      Complex.exp (↑(2 * π * y) * Complex.I) * Complex.exp (↑(2 * π * ξ x) * Complex.I) := by
    intro x
    obtain ⟨z, hz⟩ := hint x
    have hS' : S x = y + ξ x + z := by
      simp only [hS]
      linarith
    have e : (↑(2 * π * S x) : ℂ) * Complex.I = ↑(2 * π * y) * Complex.I +
        ↑(2 * π * ξ x) * Complex.I + (z : ℂ) * (2 * π * Complex.I) := by
      rw [hS']
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  have hnorm : ∑ x, Real.cos (2 * π * ξ x) ≤
      ‖∑ x, Complex.exp (↑(2 * π * S x) * Complex.I)‖ := by
    rw [sum_congr rfl fun x _ => hexp x, ← mul_sum, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    calc ∑ x, Real.cos (2 * π * ξ x) =
          (∑ x, Complex.exp (↑(2 * π * ξ x) * Complex.I)).re := by
          rw [Complex.re_sum]
          simp only [Complex.exp_ofReal_mul_I_re]
      _ ≤ _ := Complex.re_le_norm _
  have hcos : ∀ x, 1 - 2 * π ^ 2 * ξ x ^ 2 ≤ Real.cos (2 * π * ξ x) := by
    intro x
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * ξ x)
    have e : (2 * π * ξ x) ^ 2 / 2 = 2 * π ^ 2 * ξ x ^ 2 := by ring
    linarith
  have hlow : (2 : ℝ) ^ n * (1 - 2 * π ^ 2 * η) ≤ ∑ x, Real.cos (2 * π * ξ x) := by
    have h1 := sum_le_sum fun x (_ : x ∈ univ) => hcos x
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h1
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hrow (show (0 : ℝ) ≤ 2 * π ^ 2 by positivity)
    linarith
  have hprod : ‖∑ x, Complex.exp (↑(2 * π * S x) * Complex.I)‖ =
      2 ^ n * ∏ j, |Real.cos (π * a j)| := by
    simp only [hS]
    rw [sum_exp_cube, norm_prod, prod_congr rfl fun j _ => norm_one_add_exp (a j),
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hup : ∏ j, |Real.cos (π * a j)| ≤ Real.exp (-2 * ∑ j, (a j - round (a j)) ^ 2) := by
    rw [mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => abs_cos_pi_mul_le (a j)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hkey : 1 - 2 * π ^ 2 * η ≤ Real.exp (-2 * ∑ j, (a j - round (a j)) ^ 2) := by
    have h1 := hlow.trans (hnorm.trans_eq hprod)
    have h3 := mul_le_mul_of_nonneg_left hup h2n.le
    exact le_of_mul_le_mul_left (h1.trans h3) h2n
  set v := 2 * π ^ 2 * η with hv
  have hv0 : 0 ≤ v := by positivity
  have hpos : 0 < 1 - v := by linarith
  have hlog := Real.log_le_log hpos hkey
  rw [Real.log_exp] at hlog
  have h4 := Real.one_sub_inv_le_log_of_pos hpos
  have h6 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

theorem exists_signed_entry (a : Fin n → ℝ) (ha : ∑ j, a j ^ 2 = 1)
    (hψ : ∑ j, (a j - round (a j)) ^ 2 ≤ 1 / 16) :
    ∃ j₀, (round (a j₀) = 1 ∨ round (a j₀) = -1) ∧ ∀ j, j ≠ j₀ → round (a j) = 0 := by
  classical
  set m : Fin n → ℤ := fun j => round (a j) with hm
  set N : ℤ := ∑ j, m j ^ 2 with hN
  have hNR : (N : ℝ) = ∑ j, (m j : ℝ) ^ 2 := by
    rw [hN]
    push_cast
    rfl
  have hexp : ∑ j, (a j - m j) ^ 2 = 1 - 2 * ∑ j, a j * m j + N := by
    have e : ∀ j, (a j - m j) ^ 2 = a j ^ 2 - 2 * (a j * m j) + (m j : ℝ) ^ 2 := fun j => by
      ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hNR]
  have hCS := sum_mul_sq_le_sq_mul_sq univ a (fun j => (m j : ℝ))
  rw [ha, one_mul, ← hNR] at hCS
  have hψ' : 1 - 2 * ∑ j, a j * m j + N ≤ 1 / 16 := by
    rw [← hexp]
    exact hψ
  have hN0 : (0 : ℝ) ≤ N := by
    rw [hNR]
    positivity
  have hS : 15 / 16 + (N : ℝ) ≤ 2 * ∑ j, a j * m j := by linarith
  have hsq : (15 / 16 + (N : ℝ)) ^ 2 ≤ 4 * N := by
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 15 / 16 + N) hS 2]
  have hN1 : N = 1 := by
    have hNn : 0 ≤ N := by exact_mod_cast hN0
    rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
    · rw [h] at hsq
      norm_num at hsq
    · exact h
    · have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  set T := univ.filter fun j => m j ≠ 0 with hT
  have hone : ∀ j ∈ T, 1 ≤ m j ^ 2 := by
    intro j hj
    rw [hT, mem_filter] at hj
    have h1 : 0 < m j ^ 2 := by
      rw [sq]
      exact mul_self_pos.mpr hj.2
    omega
  have hTcard : T.card ≤ 1 := by
    have h1 : (T.card : ℤ) ≤ ∑ j ∈ T, m j ^ 2 := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_le_sum fun j hj => by simpa using hone j hj
    have h2 : ∑ j ∈ T, m j ^ 2 ≤ N :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) fun j _ _ => sq_nonneg _
    omega
  have hTne : T.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : N = 0 := by
      rw [hN]
      refine sum_eq_zero fun j _ => ?_
      have : j ∉ T := by rw [hne]; exact notMem_empty j
      rw [hT, mem_filter, not_and, not_not] at this
      rw [this (mem_univ j)]
      norm_num
    omega
  obtain ⟨j₀, hj₀⟩ := hTne
  have hzero : ∀ j, j ≠ j₀ → m j = 0 := by
    intro j hj
    by_contra hmj
    have hjT : j ∈ T := by
      rw [hT, mem_filter]
      exact ⟨mem_univ j, hmj⟩
    exact hj (card_le_one.mp hTcard j hjT j₀ hj₀)
  refine ⟨j₀, ?_, hzero⟩
  have hsum : N = m j₀ ^ 2 := by
    rw [hN]
    refine sum_eq_single j₀ (fun j _ hj => ?_) fun h => absurd (mem_univ j₀) h
    rw [hzero j hj]
    norm_num
  have hmm : m j₀ * m j₀ = 1 := by
    rw [← sq, ← hsum, hN1]
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmm

end B0092
