module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0122

open Complex

theorem norm_sub_sq_eq (v u : ℂ) :
    ‖v - u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 - 2 * (v * (starRingEnd ℂ) u).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem norm_div_norm_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem re_mul_conj_eq_norm_mul (z u : ℂ) (hz : z ≠ 0) :
    (z * (starRingEnd ℂ) u).re = ‖z‖ * ((z / (‖z‖ : ℂ)) * (starRingEnd ℂ) u).re := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have : z * (starRingEnd ℂ) u = (‖z‖ : ℂ) * ((z / (‖z‖ : ℂ)) * (starRingEnd ℂ) u) := by
    field_simp
  rw [this, Complex.re_ofReal_mul]

theorem re_mul_conj_ge_of_phase {z u : ℂ} {τ : ℝ} (hu : ‖u‖ = 1) (hz : z ≠ 0)
    (hτ : ‖z / (‖z‖ : ℂ) - u‖ ≤ τ) :
    ‖z‖ * (1 - τ ^ 2 / 2) ≤ (z * (starRingEnd ℂ) u).re := by
  rw [re_mul_conj_eq_norm_mul z u hz]
  have h1 := norm_sub_sq_eq (z / (‖z‖ : ℂ)) u
  rw [norm_div_norm_of_ne_zero hz, hu] at h1
  have h2 : ‖z / (‖z‖ : ℂ) - u‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
  have h3 : 1 - τ ^ 2 / 2 ≤ ((z / (‖z‖ : ℂ)) * (starRingEnd ℂ) u).re := by linarith
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg z)

theorem phase_sum_add_near {ι : Type*} (s : Finset ι) (z : ι → ℂ) (u R : ℂ) (τ lam : ℝ)
    (hs : s.Nonempty) (hu : ‖u‖ = 1) (hz : ∀ i ∈ s, z i ≠ 0)
    (hτ : ∀ i ∈ s, ‖z i / (‖z i‖ : ℂ) - u‖ ≤ τ)
    (hR : ‖R‖ ≤ lam * ∑ i ∈ s, ‖z i‖) (hpos : 0 < 1 - τ ^ 2 / 2 - lam) :
    (∑ i ∈ s, z i + R) ≠ 0 ∧
      ‖(∑ i ∈ s, z i + R) / (‖∑ i ∈ s, z i + R‖ : ℂ) - u‖ ≤ Real.sqrt (τ ^ 2 + 4 * lam) := by
  set S := ∑ i ∈ s, ‖z i‖ with hS
  set T := ∑ i ∈ s, z i + R with hT
  have hSpos : 0 < S := by
    obtain ⟨i, hi⟩ := hs
    exact Finset.sum_pos' (fun j _ => norm_nonneg _) ⟨i, hi, norm_pos_iff.mpr (hz i hi)⟩
  have hlam : 0 ≤ lam := by
    by_contra h
    push Not at h
    have : lam * S < 0 := mul_neg_of_neg_of_pos h hSpos
    linarith [norm_nonneg R]
  set c := 1 - τ ^ 2 / 2 - lam with hc
  have hsum : S * (1 - τ ^ 2 / 2) ≤ (∑ i ∈ s, z i * (starRingEnd ℂ) u).re := by
    rw [Complex.re_sum, hS, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => re_mul_conj_ge_of_phase hu (hz i hi) (hτ i hi)
  have hRre : -(lam * S) ≤ (R * (starRingEnd ℂ) u).re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (R * (starRingEnd ℂ) u))).1
    rw [norm_mul, Complex.norm_conj, hu, mul_one] at h1
    linarith
  have hre : c * S ≤ (T * (starRingEnd ℂ) u).re := by
    rw [hT, add_mul, Finset.sum_mul, Complex.add_re]
    have e : c * S = S * (1 - τ ^ 2 / 2) - lam * S := by rw [hc]; ring
    linarith
  have hrepos : 0 < (T * (starRingEnd ℂ) u).re := lt_of_lt_of_le (mul_pos hpos hSpos) hre
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, zero_mul, Complex.zero_re] at hrepos
    exact lt_irrefl 0 hrepos
  refine ⟨hT0, ?_⟩
  have hnorm : ‖T‖ ≤ (1 + lam) * S := by
    calc ‖T‖ ≤ ‖∑ i ∈ s, z i‖ + ‖R‖ := norm_add_le _ _
      _ ≤ S + lam * S := add_le_add (norm_sum_le _ _) hR
      _ = (1 + lam) * S := by ring
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have key : (2 - τ ^ 2 - 4 * lam) * ‖T‖ ≤ 2 * c * S := by
    rcases le_total 0 (2 - τ ^ 2 - 4 * lam) with h | h
    · calc (2 - τ ^ 2 - 4 * lam) * ‖T‖ ≤ (2 - τ ^ 2 - 4 * lam) * ((1 + lam) * S) :=
            mul_le_mul_of_nonneg_left hnorm h
        _ ≤ 2 * c * S := by
            rw [hc]
            have : 0 ≤ lam * (τ ^ 2 + 4 * lam) * S :=
              mul_nonneg (mul_nonneg hlam (by positivity)) hSpos.le
            nlinarith
    · have : (2 - τ ^ 2 - 4 * lam) * ‖T‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hTpos.le
      nlinarith [mul_pos hpos hSpos]
  have hsq := norm_sub_sq_eq (T / (‖T‖ : ℂ)) u
  rw [norm_div_norm_of_ne_zero hT0, hu] at hsq
  have hdiv : (T / (‖T‖ : ℂ) * (starRingEnd ℂ) u).re = (T * (starRingEnd ℂ) u).re / ‖T‖ := by
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
  rw [hdiv] at hsq
  have hfin : ‖T / (‖T‖ : ℂ) - u‖ ^ 2 ≤ τ ^ 2 + 4 * lam := by
    rw [hsq]
    have h2 : 2 * ‖T‖ - (τ ^ 2 + 4 * lam) * ‖T‖ ≤ 2 * (T * (starRingEnd ℂ) u).re := by
      nlinarith
    have h4 : (2 - (τ ^ 2 + 4 * lam)) / 2 ≤ (T * (starRingEnd ℂ) u).re / ‖T‖ := by
      rw [le_div_iff₀ hTpos]
      linarith
    linarith
  have := Real.abs_le_sqrt hfin
  rwa [abs_of_nonneg (norm_nonneg _)] at this

end B0122
