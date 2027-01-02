module

public import B0189.TracialRank.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements
open scoped ComplexOrder

theorem re_nonneg_of_tracialState {A : Type} [CStarAlgebra A] (τ : TracialState A) (a : A) :
    0 ≤ (τ.toLinearMap (star a * a)).re := by
  have := Complex.le_def.1 (τ.nonneg a)
  simpa using this.1

theorem half_card_le_of_mem_tracialValues {G : Graph} (hG : IsTriangleFree G) {c : ℝ}
    (hc : c ∈ tracialValues G) : (G.n : ℝ) / 2 ≤ c := by
  classical
  obtain ⟨hc0, A, _, τ, P, hP, horth⟩ := hc
  set t : ℝ := c⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hc0
  have hct : c * t = 1 := mul_inv_cancel₀ hc0.ne'
  let nbr : Fin G.n → Finset (Fin G.n) := fun v => Finset.univ.filter fun w => w ≠ v ∧ G.rel v w
  let N : Fin G.n → A := fun v => ∑ w ∈ nbr v, P w
  have hN : ∀ v, IsStarProjection (N v) := fun v => by
    refine IsStarProjection.sum (fun w _ => (hP w).1) fun w hw w' hw' hww' => ?_
    simp only [nbr, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
    refine ((hP w).1.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hP w').1.isSelfAdjoint).2 ?_
    exact horth w w' (hG w v w' hw.1 (Ne.symm hw'.1) hww' (G.symm _ _ hw.2) hw'.2)
  let S : A := ∑ w, P w
  have hPS : ∀ v, P v * S = P v + P v * N v := fun v => by
    have hw : ∀ w, P v * P w =
        (if v = w then P v else 0) + (if w ∈ nbr v then P v * P w else 0) := by
      intro w
      by_cases hwv : v = w
      · subst hwv
        simp [nbr, (hP v).1.isIdempotentElem.eq]
      · by_cases hr : G.rel v w
        · have : w ∈ nbr v := by simp [nbr, Ne.symm hwv, hr]
          simp [hwv, this]
        · have : w ∉ nbr v := by simp [nbr, hr]
          simp [hwv, this, horth v w hr]
    simp only [S, N, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ v), Finset.sum_ite_mem, Finset.univ_inter]
  have hloc : ∀ v, (τ.toLinearMap (P v * S)).re ≤ 2 * t := fun v => by
    have h1 : τ.toLinearMap (P v * N v) = τ.toLinearMap (P v * N v * P v) := by
      rw [τ.map_mul_comm (P v * N v) (P v), ← mul_assoc, (hP v).1.isIdempotentElem.eq]
    have h2 : star ((1 - N v) * P v) * ((1 - N v) * P v) = P v - P v * N v * P v := by
      have hPs := (hP v).1.isSelfAdjoint.star_eq
      have hNs := (hN v).one_sub.isSelfAdjoint.star_eq
      have hNi := (hN v).one_sub.isIdempotentElem.eq
      calc star ((1 - N v) * P v) * ((1 - N v) * P v)
          = P v * ((1 - N v) * (1 - N v)) * P v := by
            rw [star_mul, hPs, hNs]
            simp only [mul_assoc]
        _ = P v * (1 - N v) * P v := by rw [hNi]
        _ = P v - P v * N v * P v := by
            rw [mul_sub, mul_one, sub_mul, (hP v).1.isIdempotentElem.eq]
    have h3 := re_nonneg_of_tracialState τ ((1 - N v) * P v)
    rw [h2, map_sub, Complex.sub_re] at h3
    rw [hPS, map_add, Complex.add_re, h1, (hP v).2]
    simp only [Complex.ofReal_re]
    have h4 := (hP v).2
    rw [h4, Complex.ofReal_re] at h3
    linarith
  have hS : τ.toLinearMap S = ((G.n * t : ℝ) : ℂ) := by
    simp only [S, map_sum, fun v => (hP v).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hSS : (τ.toLinearMap (S * S)).re ≤ 2 * G.n * t := by
    have : S * S = ∑ v, P v * S := by simp only [S, Finset.sum_mul]
    rw [this, map_sum, Complex.re_sum]
    calc ∑ v, (τ.toLinearMap (P v * S)).re ≤ ∑ _v : Fin G.n, 2 * t :=
          Finset.sum_le_sum fun v _ => hloc v
      _ = 2 * G.n * t := by simp; ring
  have hSa : IsSelfAdjoint S := isSelfAdjoint_sum _ fun w _ => (hP w).1.isSelfAdjoint
  set l : ℝ := G.n * t
  have hCS : l ^ 2 ≤ (τ.toLinearMap (S * S)).re := by
    have h1 := re_nonneg_of_tracialState τ (S - (l : ℂ) • 1)
    have h2 : star (S - (l : ℂ) • (1 : A)) = S - (l : ℂ) • 1 := by
      rw [star_sub, hSa.star_eq, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [h2] at h1
    have h3 : (S - (l : ℂ) • (1 : A)) * (S - (l : ℂ) • 1) =
        S * S - (l : ℂ) • S - (l : ℂ) • S + ((l : ℂ) * l) • 1 := by
      simp only [sub_mul, mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_smul]
      abel
    rw [h3] at h1
    simp only [map_add, map_sub, map_smul, hS, τ.map_one] at h1
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    nlinarith
  have hl : l ^ 2 ≤ 2 * l := by
    have : 2 * (G.n : ℝ) * t = 2 * l := by simp only [l]; ring
    linarith
  have hl2 : l ≤ 2 := by
    rcases (show 0 ≤ l by positivity).eq_or_lt with h0 | hpos
    · rw [← h0]
      norm_num
    · nlinarith
  have : (G.n : ℝ) = l * c := by
    simp only [l]
    rw [mul_assoc, mul_comm t, hct, mul_one]
  rw [this]
  nlinarith

end B0189

end
