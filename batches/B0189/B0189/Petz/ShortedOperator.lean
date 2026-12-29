module

public import B0189.Petz.Variational

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

section Scalar

variable {κ : Type} [Fintype κ]

theorem one_le_sum_rpow_mul_sum_inv_rpow (w x : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hx0 : ∀ k, 0 ≤ x k) (hx : ∀ k, 0 < w k → 0 < x k) (hw1 : ∑ k, w k = 1) {p : ℝ}
    (hp : 0 < p) : 1 ≤ (∑ k, w k * x k ^ p) * (∑ k, w k * (x k)⁻¹) ^ p := by
  have hp1 : (0 : ℝ) < 1 + p := by linarith
  have hr0 : 0 < p / (1 + p) := div_pos hp hp1
  have hr1 : p / (1 + p) ≤ 1 := (div_le_one hp1).2 (by linarith)
  have hxp : ∀ k, 0 ≤ w k * x k ^ p := fun k => mul_nonneg (hw k) (Real.rpow_nonneg (hx0 k) p)
  have h := sum_rpow_mul_le (fun k => w k * x k ^ p) (fun k => x k ^ (-(1 + p)))
    hxp (fun k => Real.rpow_nonneg (hx0 k) _) hr0 hr1
  have e1 : ∑ k, (x k ^ (-(1 + p))) ^ (p / (1 + p)) * (w k * x k ^ p) = 1 := by
    conv_rhs => rw [← hw1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hw k).lt_or_eq with hk | hk
    · have hxk := hx k hk
      rw [← Real.rpow_mul hxk.le, show -(1 + p) * (p / (1 + p)) = -p by field_simp,
        Real.rpow_neg hxk.le]
      field_simp [(Real.rpow_pos_of_pos hxk p).ne']
    · rw [← hk]
      simp
  have e2 : ∑ k, x k ^ (-(1 + p)) * (w k * x k ^ p) = ∑ k, w k * (x k)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hw k).lt_or_eq with hk | hk
    · have hxk := hx k hk
      rw [Real.rpow_neg hxk.le, Real.rpow_add hxk, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hxk p).ne']
    · rw [← hk]
      simp
  rw [e1, e2] at h
  have hA : 0 ≤ ∑ k, w k * x k ^ p := Finset.sum_nonneg fun k _ => hxp k
  have hH : 0 ≤ ∑ k, w k * (x k)⁻¹ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (inv_nonneg.2 (hx0 k))
  have h2 := Real.rpow_le_rpow zero_le_one h hp1.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hH _),
    ← Real.rpow_mul hA, ← Real.rpow_mul hH,
    show (1 - p / (1 + p)) * (1 + p) = 1 by field_simp; ring,
    show p / (1 + p) * (1 + p) = p by field_simp, Real.rpow_one] at h2
  exact h2

theorem one_le_rpow_sum_mul_sum_inv_rpow (m t : κ → ℝ) (hm : ∀ k, 0 ≤ m k)
    (ht : ∀ k, 0 ≤ t k) (hmt : ∀ k, m k = 0 → t k = 0) (ht1 : ∑ k, t k = 1) {a : ℝ}
    (ha : 1 < a) :
    1 ≤ (∑ k, m k * t k ^ a) ^ (a - 1)⁻¹ * ∑ k, (m k)⁻¹ ^ (a - 1)⁻¹ := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  have ha1 : 0 < a - 1 := by linarith
  set q := (a - 1)⁻¹ with hqdef
  have hx0 : ∀ k, 0 ≤ m k ^ q * t k := fun k => mul_nonneg (Real.rpow_nonneg (hm k) q) (ht k)
  have hx : ∀ k, 0 < t k → 0 < m k ^ q * t k := fun k hk =>
    mul_pos (Real.rpow_pos_of_pos ((hm k).lt_of_ne fun h => hk.ne' (hmt k h.symm)) q) hk
  have h := one_le_sum_rpow_mul_sum_inv_rpow t (fun k => m k ^ q * t k) ht hx0 hx ht1 ha1
  have e1 : ∑ k, t k * (m k ^ q * t k) ^ (a - 1) = ∑ k, m k * t k ^ a := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hm k) q) (ht k), ← Real.rpow_mul (hm k), hqdef,
      inv_mul_cancel₀ ha1.ne', Real.rpow_one]
    rcases (ht k).lt_or_eq with hk | hk
    · rw [show t k * (m k * t k ^ (a - 1)) = m k * (t k * t k ^ (a - 1)) by ring,
        ← Real.rpow_one_add' (ht k) (by linarith)]
      ring_nf
    · rw [← hk, zero_mul, Real.zero_rpow (by linarith), mul_zero]
  have e2 : ∑ k, t k * (m k ^ q * t k)⁻¹ ≤ ∑ k, (m k)⁻¹ ^ q := by
    refine Finset.sum_le_sum fun k _ => ?_
    rcases (ht k).lt_or_eq with hk | hk
    · have hmk : 0 < m k := (hm k).lt_of_ne fun h => hk.ne' (hmt k h.symm)
      rw [Real.inv_rpow hmk.le]
      field_simp
      rfl
    · rw [← hk, zero_mul]
      exact Real.rpow_nonneg (inv_nonneg.2 (hm k)) q
  simp only [e1] at h
  have hS : 0 ≤ ∑ k, m k * t k ^ a := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hm k) (Real.rpow_nonneg (ht k) a)
  have hH : 0 ≤ ∑ k, t k * (m k ^ q * t k)⁻¹ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (ht k) (inv_nonneg.2 (hx0 k))
  have h2 : 1 ≤ (∑ k, m k * t k ^ a) * (∑ k, (m k)⁻¹ ^ q) ^ (a - 1) :=
    h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH e2 ha1.le) hS)
  have hZ : 0 ≤ ∑ k, (m k)⁻¹ ^ q := Finset.sum_nonneg fun k _ =>
    Real.rpow_nonneg (inv_nonneg.2 (hm k)) q
  have h3 := Real.rpow_le_rpow zero_le_one h2 hq.le
  rwa [Real.one_rpow, Real.mul_rpow hS (Real.rpow_nonneg hZ _), ← Real.rpow_mul hZ,
    mul_inv_cancel₀ ha1.ne', Real.rpow_one] at h3

end Scalar

section Powers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_rpow_mul_cfc_rpow {T : Matrix ι ι ℂ} (hT : T.PosDef) (x y : ℝ) :
    cfc (fun r : ℝ => r ^ x) T * cfc (fun r : ℝ => r ^ y) T =
      cfc (fun r : ℝ => r ^ (x + y)) T := by
  rw [cfc_mul_cfc_eq hT.1, cfc_eq_sum_eigenvectorProjection hT.1,
    cfc_eq_sum_eigenvectorProjection hT.1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.rpow_add (hT.eigenvalues_pos k)]

theorem cfc_rpow_zero_eq_one {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    cfc (fun r : ℝ => r ^ (0 : ℝ)) T = 1 := by
  simp only [Real.rpow_zero]
  exact cfc_const_one ℝ T hT

theorem cfc_rpow_one_eq {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    cfc (fun r : ℝ => r ^ (1 : ℝ)) T = T := by
  simp only [Real.rpow_one]
  exact cfc_id' ℝ T hT

theorem eq_zero_of_re_trace_eq_zero {X : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (h : X.trace.re = 0) : X = 0 := by
  have h1 := trace_cfc_eq_sum hX.1 (fun x => x)
  rw [cfc_id' ℝ X (show IsSelfAdjoint X from hX.1)] at h1
  rw [h1, Complex.re_sum] at h
  simp only [Complex.ofReal_re] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hX.eigenvalues_nonneg i).1 h
  rw [← sum_smul_eigenvectorProjection hX.1]
  exact Finset.sum_eq_zero fun i _ => by rw [h2 i (Finset.mem_univ i), zero_smul]

theorem posDef_cfc_of_isHermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ k, 0 < f (hM.eigenvalues k)) : (cfc f M).PosDef := by
  rw [cfc_eq_sum_eigenvectorProjection hM]
  exact posDef_sum_smul_of_resolution _ _ (eigenvectorProjection_mul hM)
    (sum_eigenvectorProjection hM) (isSelfAdjoint_eigenvectorProjection hM) hf

theorem re_trace_mul_cfc_rpow_ge {τ P : Matrix ι ι ℂ} (hτ : τ.PosSemidef) (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (htr : P.trace = 1) {a : ℝ} (ha : 1 ≤ a) :
    (τ * P).trace.re ^ a ≤ (cfc (fun r : ℝ => r ^ a) τ * P).trace.re := by
  have h1 := re_trace_cfc_mul hτ.1 (fun r : ℝ => r ^ a) P
  have h2 := re_trace_cfc_mul hτ.1 (fun r : ℝ => r) P
  have h3 := re_trace_cfc_mul hτ.1 (fun _ : ℝ => (1 : ℝ)) P
  rw [cfc_id' ℝ τ (show IsSelfAdjoint τ from hτ.1)] at h2
  rw [cfc_const_one ℝ τ (show IsSelfAdjoint τ from hτ.1), one_mul, htr, Complex.one_re] at h3
  simp only [one_mul] at h3
  rw [h1, h2]
  have hw : ∀ k ∈ Finset.univ, 0 ≤ (eigenvectorProjection hτ.1 k * P).trace.re := fun k _ =>
    re_trace_mul_nonneg (posSemidef_eigenvectorProjection hτ.1 k)
      (posSemidef_of_isSelfAdjoint_of_idempotent hP hPP)
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun k => (eigenvectorProjection hτ.1 k * P).trace.re) hτ.1.eigenvalues hw h3.symm
    (fun k _ => hτ.eigenvalues_nonneg k) ha
  simp only [mul_comm ((eigenvectorProjection hτ.1 _ * P).trace.re)] at h
  exact h

theorem one_le_re_trace_rpow_mul_inv {T P : Matrix ι ι ℂ} (hT : T.PosDef) (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (htr : P.trace = 1) {q : ℝ} (hq : 0 < q) :
    1 ≤ (cfc (fun r : ℝ => r ^ q) T * P).trace.re *
      (cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * P).trace.re ^ q := by
  have h3 := re_trace_cfc_mul hT.1 (fun _ : ℝ => (1 : ℝ)) P
  rw [cfc_const_one ℝ T (show IsSelfAdjoint T from hT.1), one_mul, htr, Complex.one_re] at h3
  simp only [one_mul] at h3
  rw [re_trace_cfc_mul hT.1, re_trace_cfc_mul hT.1]
  have h := one_le_sum_rpow_mul_sum_inv_rpow
    (fun k => (eigenvectorProjection hT.1 k * P).trace.re) hT.1.eigenvalues
    (fun k => re_trace_mul_nonneg (posSemidef_eigenvectorProjection hT.1 k)
      (posSemidef_of_isSelfAdjoint_of_idempotent hP hPP))
    (fun k => (hT.eigenvalues_pos k).le) (fun k _ => hT.eigenvalues_pos k) h3.symm hq
  simp only [Real.rpow_neg_one, mul_comm _ ((eigenvectorProjection hT.1 _ * P).trace.re)]
  exact h

end Powers

section Support

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def supportProjection (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else 1) M

theorem isSelfAdjoint_supportProjection (M : Matrix ι ι ℂ) :
    IsSelfAdjoint (supportProjection M) :=
  cfc_predicate _ _

variable {M : Matrix ι ι ℂ} (hM : M.IsHermitian)

include hM in
theorem supportProjection_mul_self :
    supportProjection M * supportProjection M = supportProjection M := by
  rw [supportProjection, cfc_mul_cfc_eq hM]
  congr 1
  funext x
  split_ifs <;> simp

include hM in
theorem supportProjection_mul : supportProjection M * M = M := by
  have h := cfc_mul_cfc_eq hM (fun x : ℝ => if x = 0 then 0 else 1) (fun x => x)
  rw [cfc_id' ℝ M (show IsSelfAdjoint M from hM)] at h
  rw [supportProjection, h]
  conv_rhs => rw [← cfc_id' ℝ M (show IsSelfAdjoint M from hM)]
  congr 1
  funext x
  split_ifs with hx <;> simp [hx]

include hM in
theorem mul_supportProjection : M * supportProjection M = M := by
  have h := congrArg conjTranspose (supportProjection_mul hM)
  rwa [conjTranspose_mul, hM.eq, show (supportProjection M)ᴴ = supportProjection M from
    isSelfAdjoint_supportProjection M] at h

include hM in
theorem posSemidef_supportProjection : (supportProjection M).PosSemidef :=
  posSemidef_of_isSelfAdjoint_of_idempotent (isSelfAdjoint_supportProjection M)
    (supportProjection_mul_self hM)

include hM in
theorem supportProjection_mul_supportProjection_eq_zero {N : Matrix ι ι ℂ} (hN : N.IsHermitian)
    (h : M * N = 0) : supportProjection M * supportProjection N = 0 :=
  cfc_mul_cfc_eq_zero hM hN h (by simp) (by simp)

end Support

section Shorted

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shortedOperator (T Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => x⁻¹) (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q)

variable {T Q : Matrix ι ι ℂ} (hT : T.PosDef) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)

include hT hQ in
theorem posSemidef_compression_inv : (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q).PosSemidef := by
  have h := (posSemidef_cfc hT.1 (f := fun r : ℝ => r ^ (-1 : ℝ)) fun k =>
    Real.rpow_nonneg (hT.eigenvalues_pos k).le (-1 : ℝ)
    ).conjTranspose_mul_mul_same Q
  rwa [show Qᴴ = Q from hQ] at h

include hT hQ in
theorem posSemidef_shortedOperator : (shortedOperator T Q).PosSemidef :=
  posSemidef_cfc (posSemidef_compression_inv hT hQ).1 fun k =>
    inv_nonneg.2 ((posSemidef_compression_inv hT hQ).eigenvalues_nonneg k)

include hT hQ hQQ in
theorem mul_shortedOperator : Q * shortedOperator T Q = shortedOperator T Q := by
  have hM := posSemidef_compression_inv hT hQ
  have h : (1 - Q) * (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self,
      Matrix.zero_mul, Matrix.zero_mul]
  have h2 := mul_cfc_eq_zero hM.1 h (f := fun x : ℝ => x⁻¹) inv_zero
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
  exact h2.symm

include hT hQ hQQ in
theorem shortedOperator_mul : shortedOperator T Q * Q = shortedOperator T Q := by
  have h := congrArg conjTranspose (mul_shortedOperator hT hQ hQQ)
  rwa [conjTranspose_mul, show (shortedOperator T Q)ᴴ = shortedOperator T Q from
    cfc_predicate (fun x : ℝ => x⁻¹) (Q * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q),
    show Qᴴ = Q from hQ] at h

end Shorted

end B0189

end
