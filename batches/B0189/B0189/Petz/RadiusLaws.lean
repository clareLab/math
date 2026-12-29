module

public import B0189.Petz.RadiusUpper

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

section Helpers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posDef_smul_of_pos {T : Matrix ι ι ℂ} (hT : T.PosDef) {s : ℝ} (hs : 0 < s) :
    (s • T).PosDef := by
  have h := smul_cfc_eq_cfc T hT.1 s (fun r => r)
  rw [cfc_id' ℝ T (show IsSelfAdjoint T from hT.1)] at h
  rw [h]
  exact posDef_cfc hT fun x hx => mul_pos hs hx

theorem posSemidef_smul_of_nonneg {T : Matrix ι ι ℂ} (hT : T.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    (s • T).PosSemidef := by
  have h := smul_cfc_eq_cfc T hT.1 s (fun r => r)
  rw [cfc_id' ℝ T (show IsSelfAdjoint T from hT.1)] at h
  rw [h]
  exact posSemidef_cfc hT.1 fun k => mul_nonneg hs (hT.eigenvalues_nonneg k)

theorem re_trace_rpow_nonneg {T : Matrix ι ι ℂ} (hT : T.PosSemidef) (q : ℝ) :
    0 ≤ (cfc (fun r : ℝ => r ^ q) T).trace.re :=
  re_trace_nonneg (posSemidef_cfc hT.1 fun k => Real.rpow_nonneg (hT.eigenvalues_nonneg k) q)

theorem re_trace_rpow_pos [Nonempty ι] {T : Matrix ι ι ℂ} (hT : T.PosDef) (q : ℝ) :
    0 < (cfc (fun r : ℝ => r ^ q) T).trace.re :=
  re_trace_pos_of_posDef (posDef_cfc hT fun _ hx => Real.rpow_pos_of_pos hx q)

theorem supportProjection_sum_mul {κ : Type} [Fintype κ] {F : κ → Matrix ι ι ℂ}
    (hF : ∀ k, (F k).PosSemidef) (k : κ) : supportProjection (∑ j, F j) * F k = F k := by
  have hS : (∑ j, F j).PosSemidef := posSemidef_sum _ fun j _ => hF j
  set P' := 1 - supportProjection (∑ j, F j) with hP'
  have hP'h : P'ᴴ = P' := by
    rw [hP', conjTranspose_sub, conjTranspose_one,
      show (supportProjection (∑ j, F j))ᴴ = _ from isSelfAdjoint_supportProjection _]
  have hP'S : P' * (∑ j, F j) = 0 := by
    rw [hP', Matrix.sub_mul, Matrix.one_mul, supportProjection_mul hS.1, sub_self]
  have hsum : ∑ j, (P' * F j * P').trace.re = 0 := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hP'S,
      Matrix.zero_mul, trace_zero, Complex.zero_re]
  have hpsd : ∀ j, (P' * F j * P').PosSemidef := fun j => by
    simpa [hP'h] using (hF j).conjTranspose_mul_mul_same P'
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => re_trace_nonneg (hpsd j)).1 hsum k
    (Finset.mem_univ k)
  have h0 := eq_zero_of_re_trace_eq_zero (hpsd k) hzero
  set sF := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) (F k) with hsF
  have hsFh : sFᴴ = sF := cfc_predicate (fun r : ℝ => r ^ (1 / 2 : ℝ)) (F k)
  have hsFF : sF * sF = F k := cfc_rpow_half_mul_self (hF k)
  have hX : (sF * P')ᴴ * (sF * P') = 0 := by
    rw [conjTranspose_mul, hsFh, hP'h,
      show P' * sF * (sF * P') = P' * (sF * sF) * P' by simp only [Matrix.mul_assoc], hsFF, h0]
  have hX0 := conjTranspose_mul_self_eq_zero.1 hX
  have hFP : F k * P' = 0 := by rw [← hsFF, Matrix.mul_assoc, hX0, Matrix.mul_zero]
  have hPF : P' * F k = 0 := by
    have h := congrArg conjTranspose hFP
    rwa [conjTranspose_mul, hP'h, (hF k).1.eq, conjTranspose_zero] at h
  rw [hP', Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hPF
  exact hPF.symm

theorem shortedOperator_mul_shortedOperator_eq_zero {T Q₁ Q₂ : Matrix ι ι ℂ} (hT : T.PosDef)
    (hQ₁ : IsSelfAdjoint Q₁) (hQ₂ : IsSelfAdjoint Q₂) (h : Q₁ * Q₂ = 0) :
    shortedOperator T Q₁ * shortedOperator T Q₂ = 0 := by
  have hM : (Q₁ * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q₁) *
      (Q₂ * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q₂) = 0 := by
    rw [show ∀ A B C D E F : Matrix ι ι ℂ, A * B * C * (D * E * F) = A * B * (C * D) * E * F
      from fun A B C D E F => by simp only [Matrix.mul_assoc], h, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_mul]
  exact cfc_mul_cfc_eq_zero (posSemidef_compression_inv hT hQ₁).1
    (posSemidef_compression_inv hT hQ₂).1 hM _root_.inv_zero _root_.inv_zero

theorem le_of_forall_pos_le_add_rpow {x y K q : ℝ} (hK : 0 ≤ K) (hq : 0 < q)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + K * ε ^ q) : x ≤ y := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK1 : 0 < K + 1 := by linarith
  set ε := (δ / (K + 1)) ^ q⁻¹ with hε
  have hεpos : 0 < ε := Real.rpow_pos_of_pos (div_pos hδ hK1) _
  have hεq : ε ^ q = δ / (K + 1) := by
    rw [hε, ← Real.rpow_mul (div_pos hδ hK1).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have h1 := h ε hεpos
  rw [hεq] at h1
  have h2 : K * (δ / (K + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hK1]
    nlinarith
  linarith

end Helpers

section Upper

theorem mul_mem_powerTraceValues_prod {q : ℝ} {ι κ : Type} {R : ι → ι → Prop}
    {S : κ → κ → Prop} {c₁ c₂ : ℝ} (h₁ : c₁ ∈ powerTraceValues q R)
    (h₂ : c₂ ∈ powerTraceValues q S) :
    c₁ * c₂ ∈ powerTraceValues q (fun x y : ι × κ => R x.1 y.1 ∧ S x.2 y.2) := by
  obtain ⟨hc₁, d₁, T₁, B₁, hd₁, hT₁, hB₁, hR₁, hcB₁⟩ := h₁
  obtain ⟨hc₂, d₂, T₂, B₂, hd₂, hT₂, hB₂, hR₂, hcB₂⟩ := h₂
  have : Nonempty (Fin d₁ × Fin d₂) := ⟨(⟨0, hd₁⟩, ⟨0, hd₂⟩)⟩
  refine mem_powerTraceValues_of_witness (mul_nonneg hc₁ hc₂) (T₁ ⊗ₖ T₂)
    (fun x => B₁ x.1 ⊗ₖ B₂ x.2) (hT₁.kronecker hT₂)
    (fun x => ⟨(hB₁ x.1).1.kronecker (hB₂ x.2).1, ?_⟩) (fun x y h => ?_) fun x => ?_
  · have e : T₁ ⊗ₖ T₂ - B₁ x.1 ⊗ₖ B₂ x.2 =
        (T₁ - B₁ x.1) ⊗ₖ T₂ + B₁ x.1 ⊗ₖ (T₂ - B₂ x.2) := by
      rw [show (T₁ - B₁ x.1) ⊗ₖ T₂ = T₁ ⊗ₖ T₂ - B₁ x.1 ⊗ₖ T₂ by
          rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel],
        show B₁ x.1 ⊗ₖ (T₂ - B₂ x.2) = B₁ x.1 ⊗ₖ T₂ - B₁ x.1 ⊗ₖ B₂ x.2 by
          rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel]]
      abel
    rw [e]
    exact ((hB₁ x.1).2.kronecker hT₂.posSemidef).add ((hB₁ x.1).1.kronecker (hB₂ x.2).2)
  · rw [← mul_kronecker_mul]
    by_cases h1 : R x.1 y.1
    · rw [hR₂ _ _ fun h2 => h ⟨h1, h2⟩, kronecker_zero]
    · rw [hR₁ _ _ h1, zero_kronecker]
  · rw [cfc_rpow_kronecker hT₁.posSemidef hT₂.posSemidef,
      cfc_rpow_kronecker (hB₁ x.1).1 (hB₂ x.2).1,
      re_trace_kronecker_of_isSelfAdjoint (cfc_predicate _ _) (cfc_predicate _ _),
      re_trace_kronecker_of_isSelfAdjoint (cfc_predicate _ _) (cfc_predicate _ _)]
    calc (cfc (fun r : ℝ => r ^ q) T₁).trace.re * (cfc (fun r : ℝ => r ^ q) T₂).trace.re
        ≤ (c₁ * (cfc (fun r : ℝ => r ^ q) (B₁ x.1)).trace.re) *
          (c₂ * (cfc (fun r : ℝ => r ^ q) (B₂ x.2)).trace.re) :=
          mul_le_mul (hcB₁ x.1) (hcB₂ x.2) (re_trace_rpow_nonneg hT₂.posSemidef q)
            (mul_nonneg hc₁ (re_trace_rpow_nonneg (hB₁ x.1).1 q))
      _ = c₁ * c₂ * ((cfc (fun r : ℝ => r ^ q) (B₁ x.1)).trace.re *
          (cfc (fun r : ℝ => r ^ q) (B₂ x.2)).trace.re) := by ring

end Upper

end B0189

end
