module

public import B0189.Petz.SpectralResolution
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

noncomputable section

namespace B0189

open Matrix
open scoped ComplexOrder

section Scalar

variable {κ : Type} [Fintype κ]

theorem sum_rpow_mul_le (c x : κ → ℝ) (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 ≤ x k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ k, x k ^ q * c k ≤ (∑ k, c k) ^ (1 - q) * (∑ k, x k * c k) ^ q := by
  rcases (Finset.sum_nonneg fun k _ => hc k : 0 ≤ ∑ k, c k).lt_or_eq with hS | hS
  · have h := (Real.concaveOn_rpow hq0.le hq1).le_map_sum (t := Finset.univ)
      (w := fun k => c k / ∑ k, c k) (p := x) (fun k _ => div_nonneg (hc k) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne']) (fun k _ => Set.mem_Ici.2 (hx k))
    simp only [smul_eq_mul] at h
    have e1 : ∑ k, c k / (∑ k, c k) * x k ^ q = (∑ k, x k ^ q * c k) / ∑ k, c k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, c k / (∑ k, c k) * x k = (∑ k, x k * c k) / ∑ k, c k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, Real.div_rpow (Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hc k)) hS.le,
      div_le_iff₀ hS] at h
    calc ∑ k, x k ^ q * c k ≤ (∑ k, x k * c k) ^ q / (∑ k, c k) ^ q * ∑ k, c k := h
      _ = (∑ k, c k) ^ (1 - q) * (∑ k, x k * c k) ^ q := by
        rw [Real.rpow_sub hS, Real.rpow_one]
        ring
  · have hc0 : ∀ k, c k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hc k).1 hS.symm k (Finset.mem_univ k)
    simp only [hc0, mul_zero, Finset.sum_const_zero, Real.zero_rpow hq0.ne', le_refl]

theorem sum_rpow_le (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ k, a k ^ q ≤ (Fintype.card κ : ℝ) ^ (1 - q) * (∑ k, a k) ^ q := by
  have h := sum_rpow_mul_le (fun _ => (1 : ℝ)) a (fun _ => zero_le_one) ha hq0 hq1
  simpa using h

end Scalar

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem re_trace_rpow_mul_le {X R : Matrix ι ι ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (cfc (fun r : ℝ => r ^ q) X * R).trace.re ≤
      R.trace.re ^ (1 - q) * (X * R).trace.re ^ q := by
  have h1 := re_trace_cfc_mul hX.1 (fun r : ℝ => r ^ q) R
  have h2 := re_trace_cfc_mul hX.1 (fun r : ℝ => r) R
  have h3 := re_trace_cfc_mul hX.1 (fun _ : ℝ => (1 : ℝ)) R
  rw [cfc_id' ℝ X (show IsSelfAdjoint X from hX.1)] at h2
  rw [cfc_const_one ℝ X (show IsSelfAdjoint X from hX.1), one_mul] at h3
  rw [h1, h2, h3]
  simp only [one_mul]
  exact sum_rpow_mul_le _ hX.1.eigenvalues
    (fun k => re_trace_mul_nonneg_of_idempotent (isSelfAdjoint_eigenvectorProjection hX.1 k)
      (eigenvectorProjection_mul_self hX.1 k) hR) hX.eigenvalues_nonneg hq0 hq1

omit [DecidableEq ι] in
theorem trace_mul_mul_mul_comm (Q M P : Matrix ι ι ℂ) :
    (Q * M * Q * P).trace = (M * (Q * P * Q)).trace := by
  rw [show Q * M * Q * P = Q * (M * Q * P) by simp only [mul_assoc], trace_mul_comm,
    show M * Q * P * Q = M * (Q * P * Q) by simp only [mul_assoc]]

theorem re_trace_mul_rpow_mul_le {X Q : Matrix ι ι ℂ} (hX : X.PosSemidef) (hQ : IsSelfAdjoint Q)
    (hQQ : Q * Q = Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (Q * cfc (fun r : ℝ => r ^ q) X * Q).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) (Q * X * Q)).trace.re := by
  have hQh : Qᴴ = Q := hQ
  have hM : (Q * X * Q).PosSemidef := by
    simpa [hQh] using hX.conjTranspose_mul_mul_same Q
  have hQc2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, mul_sub, mul_sub, hQQ, one_mul, mul_one, one_mul, sub_self, sub_zero]
  have hQc : (1 - Q).PosSemidef :=
    posSemidef_of_isSelfAdjoint_of_idempotent (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hQ) hQc2
  rw [trace_cfc_eq_sum hM.1, Complex.re_sum]
  conv_lhs => rw [← mul_one (Q * _ * Q), ← sum_eigenvectorProjection hM.1, Matrix.mul_sum,
    trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.ofReal_re]
  set P := eigenvectorProjection hM.1 i with hPdef
  have hP : P.PosSemidef := posSemidef_eigenvectorProjection hM.1 i
  have hR : (Q * P * Q).PosSemidef := by
    simpa [hQh] using hP.conjTranspose_mul_mul_same Q
  have e2 : (X * (Q * P * Q)).trace.re = hM.1.eigenvalues i := by
    rw [← trace_mul_mul_mul_comm, hPdef, mul_eigenvectorProjection hM.1, trace_smul,
      trace_eigenvectorProjection, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
  have e3 : (Q * P * Q).trace.re ≤ 1 := by
    have h1 : (Q * P * Q).trace = (P * Q).trace := by
      rw [mul_assoc, trace_mul_comm, mul_assoc, hQQ]
    have h2 : (P * Q).trace + (P * (1 - Q)).trace = 1 := by
      rw [← trace_add, ← mul_add, add_sub_cancel, mul_one, hPdef, trace_eigenvectorProjection]
    have h3 := re_trace_mul_nonneg_of_idempotent (isSelfAdjoint_eigenvectorProjection hM.1 i)
      (eigenvectorProjection_mul_self hM.1 i) hQc
    have h4 := congrArg Complex.re h2
    rw [Complex.add_re, Complex.one_re] at h4
    rw [h1]
    rw [← hPdef] at h3
    linarith
  calc (Q * cfc (fun r : ℝ => r ^ q) X * Q * P).trace.re
      = (cfc (fun r : ℝ => r ^ q) X * (Q * P * Q)).trace.re := by rw [trace_mul_mul_mul_comm]
    _ ≤ (Q * P * Q).trace.re ^ (1 - q) * (X * (Q * P * Q)).trace.re ^ q :=
        re_trace_rpow_mul_le hX hR hq0 hq1
    _ ≤ 1 * hM.1.eigenvalues i ^ q := by
        rw [e2]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_one (re_trace_nonneg hR) e3 (by linarith))
          (Real.rpow_nonneg (hM.eigenvalues_nonneg i) q)
    _ = hM.1.eigenvalues i ^ q := one_mul _

theorem sum_re_trace_rpow_le {J : Type} [Fintype J] (W : J → Matrix ι ι ℂ)
    (hW : ∀ j, (W j).PosSemidef) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ j, (cfc (fun r : ℝ => r ^ q) (W j)).trace.re ≤
      (Fintype.card J : ℝ) ^ (1 - q) * (cfc (fun r : ℝ => r ^ q) (∑ j, W j)).trace.re := by
  have hS : (∑ j, W j).PosSemidef := posSemidef_sum _ fun j _ => hW j
  have h1 : ∀ j, (cfc (fun r : ℝ => r ^ q) (W j)).trace.re ≤
      ∑ i, (W j * eigenvectorProjection hS.1 i).trace.re ^ q := fun j => by
    conv_lhs => rw [← mul_one (cfc _ (W j)), ← sum_eigenvectorProjection hS.1, Matrix.mul_sum,
      trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ (eigenvectorProjection hS.1 i).trace.re ^ (1 - q) *
          (W j * eigenvectorProjection hS.1 i).trace.re ^ q :=
          re_trace_rpow_mul_le (hW j) (posSemidef_eigenvectorProjection hS.1 i) hq0 hq1
      _ = _ := by rw [trace_eigenvectorProjection, Complex.one_re, Real.one_rpow, one_mul]
  have h2 : ∀ i, ∑ j, (W j * eigenvectorProjection hS.1 i).trace.re = hS.1.eigenvalues i :=
    fun i => by
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, mul_eigenvectorProjection, trace_smul,
        trace_eigenvectorProjection, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
  rw [trace_cfc_eq_sum hS.1, Complex.re_sum]
  calc ∑ j, (cfc (fun r : ℝ => r ^ q) (W j)).trace.re
      ≤ ∑ j, ∑ i, (W j * eigenvectorProjection hS.1 i).trace.re ^ q :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ i, ∑ j, (W j * eigenvectorProjection hS.1 i).trace.re ^ q := Finset.sum_comm
    _ ≤ ∑ i, (Fintype.card J : ℝ) ^ (1 - q) *
          (∑ j, (W j * eigenvectorProjection hS.1 i).trace.re) ^ q :=
        Finset.sum_le_sum fun i _ => sum_rpow_le _ (fun j => re_trace_mul_nonneg (hW j)
          (posSemidef_eigenvectorProjection hS.1 i)) hq0 hq1
    _ = (Fintype.card J : ℝ) ^ (1 - q) *
          ∑ i, ((hS.1.eigenvalues i ^ q : ℝ) : ℂ).re := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [h2, Complex.ofReal_re]

theorem re_trace_rpow_mul_rpow_le_of_resolution {J : Type} [Fintype J] [DecidableEq J]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (Q : J → Matrix ι ι ℂ)
    (hQ : ∀ j l, Q j * Q l = if j = l then Q j else 0) (hQs : ∑ j, Q j = 1)
    (hQh : ∀ j, IsSelfAdjoint (Q j)) {y : J → ℝ} (hy : ∀ j, 0 ≤ y j) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    (cfc (fun r : ℝ => r ^ q) X * cfc (fun r : ℝ => r ^ q) (∑ j, y j • Q j)).trace.re ≤
      (Fintype.card J : ℝ) ^ (1 - q) * (cfc (fun r : ℝ => r ^ q)
        (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) (∑ j, y j • Q j) * X *
          cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) (∑ j, y j • Q j))).trace.re := by
  have hYsa := isSelfAdjoint_sum_smul hQh y
  rw [cfc_sum_smul_of_resolution Q y hQ hQs hYsa, cfc_sum_smul_of_resolution Q y hQ hQs hYsa]
  have hsYh : IsSelfAdjoint (∑ j, y j ^ (1 / 2 : ℝ) • Q j) := isSelfAdjoint_sum_smul hQh _
  set sY := ∑ j, y j ^ (1 / 2 : ℝ) • Q j with hsY
  have hZ : (sY * X * sY).PosSemidef := by
    simpa [show sYᴴ = sY from hsYh] using hX.conjTranspose_mul_mul_same sY
  set Z := sY * X * sY with hZdef
  have hsZh : IsSelfAdjoint (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Z) := cfc_predicate _ _
  have hsZZ := cfc_rpow_half_mul_self hZ
  set sZ := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Z with hsZ
  have hQQ : ∀ j, Q j * Q j = Q j := fun j => by rw [hQ, ite_eq_left rfl]
  have hW : ∀ j, (sZ * Q j * sZ).PosSemidef := fun j => by
    simpa [show sZᴴ = sZ from hsZh] using
      (posSemidef_of_isSelfAdjoint_of_idempotent (hQh j) (hQQ j)).conjTranspose_mul_mul_same sZ
  have hsumW : ∑ j, sZ * Q j * sZ = Z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQs, mul_one, hsZZ]
  have hTC := sum_re_trace_rpow_le (fun j => sZ * Q j * sZ) hW hq0 hq1
  rw [hsumW] at hTC
  refine le_trans ?_ hTC
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hQj : (Q j)ᴴ = Q j := hQh j
  have hQXQ : (Q j * X * Q j).PosSemidef := by
    simpa [hQj] using hX.conjTranspose_mul_mul_same (Q j)
  have hQZQ : Q j * Z * Q j = y j • (Q j * X * Q j) := by
    rw [hZdef, show Q j * (sY * X * sY) * Q j = (Q j * sY) * X * (sY * Q j) by
      simp only [mul_assoc], hsY, mul_sum_smul_of_resolution Q _ hQ j,
      sum_smul_mul_of_resolution Q _ hQ j]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Real.rpow_add' (hy j) (by norm_num)]
    norm_num
  have hK := trace_cfc_mul_conjTranspose (Q j * sZ) (f := fun r : ℝ => r ^ q)
    (Real.zero_rpow hq0.ne')
  rw [conjTranspose_mul, hQj, show sZᴴ = sZ from hsZh,
    show Q j * sZ * (sZ * Q j) = Q j * Z * Q j by rw [← hsZZ]; simp only [mul_assoc],
    show sZ * Q j * (Q j * sZ) = sZ * Q j * sZ by rw [mul_assoc, ← mul_assoc (Q j), hQQ,
      mul_assoc]] at hK
  rw [← hK, hQZQ, cfc_rpow_smul hQXQ (hy j), trace_smul, Complex.smul_re, smul_eq_mul,
    Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hy j) q)
  rw [show (cfc (fun r : ℝ => r ^ q) X * Q j).trace =
      (Q j * cfc (fun r : ℝ => r ^ q) X * Q j).trace by
    rw [mul_assoc (Q j), trace_mul_comm (Q j), mul_assoc, hQQ]]
  exact re_trace_mul_rpow_mul_le hX (hQh j) (hQQ j) hq0 hq1

end Matrices

end B0189

end
