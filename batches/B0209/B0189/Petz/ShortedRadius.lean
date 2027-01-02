module

public import B0189.Petz.ShortedBounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

section Radius

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {T Q : Matrix ι ι ℂ} (hT : T.PosDef) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)

include hT hQ in
theorem one_le_re_trace_rpow_shortedOperator {τ : Matrix ι ι ℂ} (hτ : τ.PosSemidef)
    (hτtr : τ.trace = 1) (hQτ : Q * τ = τ) {a : ℝ} (ha : 1 < a) :
    1 ≤ (cfc (fun r : ℝ => r ^ a) τ * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace.re ^ (a - 1)⁻¹ *
      (cfc (fun r : ℝ => r ^ (a - 1)⁻¹) (shortedOperator T Q)).trace.re := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  have hq : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  set q := (a - 1)⁻¹ with hqdef
  have hτQ : τ * Q = τ := by
    have h := congrArg conjTranspose hQτ
    rwa [conjTranspose_mul, hτ.1.eq, show Qᴴ = Q from hQ] at h
  set τa := cfc (fun r : ℝ => r ^ a) τ with hτadef
  have hQτa : Q * τa = τa := by
    have h1 : (1 - Q) * τ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQτ, sub_self]
    have h := mul_cfc_eq_zero hτ.1 h1 (f := fun r : ℝ => r ^ a) (Real.zero_rpow (by linarith))
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hτaQ : τa * Q = τa := by
    have h := congrArg conjTranspose hQτa
    rwa [conjTranspose_mul, show τaᴴ = τa from cfc_predicate (fun r : ℝ => r ^ a) τ,
      show Qᴴ = Q from hQ] at h
  have e1 : (τa * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace = (M * τa).trace := by
    rw [trace_mul_comm, hMdef, trace_mul_mul_mul_comm, Matrix.mul_assoc, hτaQ, hQτa]
  have e2 := re_trace_cfc_mul hM.1 (fun x => x) τa
  rw [cfc_id' ℝ M (show IsSelfAdjoint M from hM.1)] at e2
  set P := eigenvectorProjection hM.1 with hPdef
  set m := hM.1.eigenvalues with hmdef
  set t : ι → ℝ := fun j => (τ * P j).trace.re with htdef
  have ht0 : ∀ j, 0 ≤ t j := fun j =>
    re_trace_mul_nonneg hτ (posSemidef_eigenvectorProjection hM.1 j)
  have ht1 : ∑ j, t j = 1 := by
    rw [htdef, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hPdef,
      sum_eigenvectorProjection hM.1, Matrix.mul_one, hτtr, Complex.one_re]
  have hmt : ∀ j, m j = 0 → t j = 0 := fun j hj => by
    have h1 : P j * supportProjection M = 0 := by
      rw [supportProjection, hPdef, eigenvectorProjection_mul_cfc hM.1, ← hmdef, hj,
        ite_eq_left rfl,
        zero_smul]
    have hPM := supportProjection_compression_mul hT hQ
    rw [← hMdef] at hPM
    have h2 : P j * Q = 0 := by rw [← hPM, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
    rw [htdef]
    dsimp only
    rw [trace_mul_comm, ← hQτ, ← Matrix.mul_assoc, h2, Matrix.zero_mul, trace_zero, Complex.zero_re]
  have hscalar := one_le_rpow_sum_mul_sum_inv_rpow m t (fun j => hM.eigenvalues_nonneg j) ht0
    hmt ht1 ha
  have hS : (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re = ∑ j, (m j)⁻¹ ^ q := by
    rw [shortedOperator, ← hMdef, cfc_cfc_eq hM.1, trace_cfc_eq_sum hM.1, Complex.re_sum]
    simp only [Complex.ofReal_re, hmdef]
  have hmono : ∑ j, m j * t j ^ a ≤ (τa * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T).trace.re := by
    rw [e1, e2]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hM.eigenvalues_nonneg j)
    rw [trace_mul_comm]
    exact re_trace_mul_cfc_rpow_ge hτ (isSelfAdjoint_eigenvectorProjection hM.1 j)
      (eigenvectorProjection_mul_self hM.1 j) (trace_eigenvectorProjection hM.1 j) ha.le
  have hsum0 : 0 ≤ ∑ j, m j * t j ^ a := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hM.eigenvalues_nonneg j) (Real.rpow_nonneg (ht0 j) a)
  have hZ : 0 ≤ ∑ j, (m j)⁻¹ ^ q := Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (inv_nonneg.2 (hM.eigenvalues_nonneg j)) q
  rw [hS]
  exact hscalar.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsum0 hmono hq.le) hZ)

include hT hQ in
theorem mem_powerTraceValues_of_shortedOperator {κ : Type} {R : κ → κ → Prop} [Nonempty ι]
    (B : κ → Matrix ι ι ℂ) (hB : ∀ y, (B y).PosSemidef) (hBT : ∀ y, (T - B y).PosSemidef)
    (hQB : ∀ y, Q * B y = B y) (hR : ∀ y z, ¬ R y z → B y * B z = 0) {q : ℝ} (hq : 0 < q)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hcB : ∀ y, (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re +
      Fintype.card ι * ε ^ q ≤ c * (cfc (fun r : ℝ => r ^ q) (B y)).trace.re) :
    c ∈ powerTraceValues q R := by
  have hM := posSemidef_compression_inv hT hQ
  set M := Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q with hMdef
  set g : ℝ → ℝ := fun x => if x = 0 then ε else x⁻¹ with hgdef
  have hg : ∀ k, 0 < g (hM.1.eigenvalues k) := fun k => by
    rw [hgdef]
    dsimp only
    split_ifs with h
    · exact hε
    · exact inv_pos.2 ((hM.eigenvalues_nonneg k).lt_of_ne (Ne.symm h))
  have hT₁ := posDef_cfc_of_isHermitian hM.1 hg
  have hT₁S : (cfc g M - shortedOperator T Q).PosSemidef := by
    rw [shortedOperator, ← hMdef, cfc_eq_sum_eigenvectorProjection hM.1,
      cfc_eq_sum_eigenvectorProjection hM.1, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    refine posSemidef_sum_smul (posSemidef_eigenvectorProjection hM.1) fun k => ?_
    rw [hgdef]
    dsimp only
    split_ifs with h
    · rw [h, _root_.inv_zero, sub_zero]
      exact hε.le
    · rw [sub_self]
  have hval : (cfc (fun r : ℝ => r ^ q) (cfc g M)).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re + Fintype.card ι * ε ^ q := by
    rw [shortedOperator, ← hMdef, cfc_cfc_eq hM.1, cfc_cfc_eq hM.1, trace_cfc_eq_sum hM.1,
      trace_cfc_eq_sum hM.1, Complex.re_sum, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [show (Fintype.card ι : ℝ) * ε ^ q = ∑ _k : ι, ε ^ q by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hgdef]
    dsimp only
    split_ifs with h
    · rw [h, _root_.inv_zero, Real.zero_rpow hq.ne', zero_add]
    · linarith [Real.rpow_nonneg hε.le q]
  exact mem_powerTraceValues_of_witness hc (cfc g M) B hT₁
    (fun y => ⟨hB y, by
      have h := hT₁S.add (posSemidef_shortedOperator_sub hT hQ (hB y) (hBT y) (hQB y))
      rwa [sub_add_sub_cancel] at h⟩) hR fun y => hval.trans (hcB y)

end Radius

theorem radiusValues_subset_powerTraceValues {a : ℝ} (ha : 1 < a) (G : Graph) :
    radiusValues a G ⊆ powerTraceValues (a - 1)⁻¹ G.rel := by
  rintro b ⟨hb, d, S, T, hS, hStr, hT, hTo, hD⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp [trace] at hStr
    · exact h
  have ha1 : (a - 1) ≠ 0 := by linarith
  set q := (a - 1)⁻¹ with hqdef
  set T' := cfc (fun r : ℝ => r ^ (a - 1)) S with hT'def
  have hT' : T'.PosDef := posDef_cfc hS fun x hx => Real.rpow_pos_of_pos hx _
  have hTinv : cfc (fun r : ℝ => r ^ (-1 : ℝ)) T' = cfc (fun r : ℝ => r ^ (1 - a)) S := by
    rw [hT'def, cfc_cfc_eq hS.1, cfc_eq_sum_eigenvectorProjection hS.1,
      cfc_eq_sum_eigenvectorProjection hS.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_mul (hS.eigenvalues_pos k).le]
    congr 2
    ring
  have hTq : cfc (fun r : ℝ => r ^ q) T' = S := by
    rw [hT'def, cfc_cfc_eq hS.1, cfc_eq_sum_eigenvectorProjection hS.1]
    conv_rhs => rw [← sum_smul_eigenvectorProjection hS.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_mul (hS.eigenvalues_pos k).le, hqdef, mul_inv_cancel₀ ha1, Real.rpow_one]
  have hPs : ∀ v, IsSelfAdjoint (supportProjection (T v)) := fun v =>
    isSelfAdjoint_supportProjection (T v)
  have hPP : ∀ v, supportProjection (T v) * supportProjection (T v) = supportProjection (T v) :=
    fun v => supportProjection_mul_self (hT v).1.1
  refine ⟨hb, d, T', fun v => shortedOperator T' (supportProjection (T v)), hd, hT',
    fun v => ⟨posSemidef_shortedOperator hT' (hPs v),
      posSemidef_sub_shortedOperator hT' (hPs v) (hPP v)⟩, fun v w h => ?_, fun v => ?_⟩
  · have hvw := supportProjection_mul_supportProjection_eq_zero (hT v).1.1 (hT w).1.1 (hTo v w h)
    have hMvw : (supportProjection (T v) * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T' *
        supportProjection (T v)) * (supportProjection (T w) *
          cfc (fun r : ℝ => r ^ (-1 : ℝ)) T' * supportProjection (T w)) = 0 := by
      rw [show ∀ A B C D E F : Matrix (Fin d) (Fin d) ℂ, A * B * C * (D * E * F) =
          A * B * (C * D) * E * F from fun A B C D E F => by simp only [Matrix.mul_assoc], hvw,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    exact cfc_mul_cfc_eq_zero (posSemidef_compression_inv hT' (hPs v)).1
      (posSemidef_compression_inv hT' (hPs w)).1 hMvw _root_.inv_zero _root_.inv_zero
  · rw [hTq, show S.trace.re = 1 by rw [hStr, Complex.one_re]]
    have h5 := one_le_re_trace_rpow_shortedOperator hT' (hPs v) (hT v).1 (hT v).2
      (supportProjection_mul (hT v).1.1) ha
    rw [hTinv] at h5
    have hY := re_trace_nonneg (posSemidef_cfc (posSemidef_shortedOperator hT' (hPs v)).1
      (f := fun r : ℝ => r ^ q) fun k =>
        Real.rpow_nonneg ((posSemidef_shortedOperator hT' (hPs v)).eigenvalues_nonneg k) q)
    exact h5.trans (mul_le_mul_of_nonneg_right (hD v) hY)

theorem radiusValues_eq_powerTraceValues {a : ℝ} (ha : 1 < a) (G : Graph) :
    radiusValues a G = powerTraceValues (a - 1)⁻¹ G.rel :=
  Set.Subset.antisymm (radiusValues_subset_powerTraceValues ha G)
    (powerTraceValues_subset_radiusValues ha G)

theorem petzRenyiRadius_eq_sInf_powerTraceValues {a : ℝ} (ha : 1 < a) (G : Graph) :
    petzRenyiRadius a G = sInf (powerTraceValues (a - 1)⁻¹ G.rel) := by
  rw [petzRenyiRadius_eq, radiusValues_eq_powerTraceValues ha]

end B0189

end
