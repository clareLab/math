module

public import B0076.Stable.Evaluation
public import B0076.Polynomial.LogDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0076

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder

variable {n σ : Type} [Fintype n] [DecidableEq n] [Fintype σ]

noncomputable def detPoly (H : Matrix n n ℂ) (B : σ → Matrix n n ℂ) : MvPolynomial σ ℂ[X] :=
  det ((MvPolynomial.C (X : ℂ[X]) : MvPolynomial σ ℂ[X]) •
      (1 : Matrix n n (MvPolynomial σ ℂ[X])) - H.map (fun a => MvPolynomial.C (C a)) +
    ∑ i, (MvPolynomial.X i : MvPolynomial σ ℂ[X]) • (B i).map fun a => MvPolynomial.C (C a))

theorem evalAt_detPoly (H : Matrix n n ℂ) (B : σ → Matrix n n ℂ) (x : ℂ) (z : σ → ℂ) :
    evalAt (detPoly H B) x z = det (x • (1 : Matrix n n ℂ) - H + ∑ i, z i • B i) := by
  rw [evalAt, detPoly, RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [RingHom.mapMatrix_apply, Matrix.sum_apply]
  · simp [RingHom.mapMatrix_apply, Matrix.sum_apply, hab]

theorem isRealMvPolynomial_detPoly {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {B : σ → Matrix n n ℂ} (hB : ∀ i, (B i).IsHermitian) : IsRealMvPolynomial (detPoly H B) := by
  rw [IsRealMvPolynomial, detPoly, RingHom.map_det]
  conv_rhs => rw [← det_transpose]
  congr 1
  ext a b
  have hHab : conj (H a b) = H b a := hH.apply b a
  have hBab : ∀ i, conj ((B i) a b) = (B i) b a := fun i => (hB i).apply b a
  by_cases hab : a = b
  · subst hab
    simp [RingHom.mapMatrix_apply, Matrix.sum_apply, hHab, hBab]
  · simp [RingHom.mapMatrix_apply, Matrix.sum_apply, hab, Ne.symm hab, hHab,
      hBab]

def IsStable (Q : MvPolynomial σ ℂ[X]) : Prop :=
  ∀ (x : ℂ) (z : σ → ℂ), 0 < x.im → (∀ i, 0 ≤ (z i).im) → evalAt Q x z ≠ 0

theorem isStable_detPoly {H : Matrix n n ℂ} (hH : H.IsHermitian) {B : σ → Matrix n n ℂ}
    (hB : ∀ i, (B i).PosSemidef) : IsStable (detPoly H B) := by
  intro x z hx hz
  rw [evalAt_detPoly]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hq := congrArg (fun w => (star v ⬝ᵥ w).im) hMv
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul, Complex.add_im, Complex.sub_im,
    Complex.im_sum, dotProduct_zero, Complex.zero_im] at hq
  have hH' : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
    have := hH.im_star_dotProduct_mulVec_self v
    simpa using this
  have hB' : ∀ i, 0 ≤ (star v ⬝ᵥ (B i *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (B i *ᵥ v)).im :=
    fun i => Complex.nonneg_iff.mp ((hB i).dotProduct_mulVec_nonneg v)
  obtain ⟨hvv, hvv'⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)
  rw [Complex.mul_im, ← hvv', mul_zero, zero_add, hH', sub_zero] at hq
  have hsum : 0 ≤ ∑ i, (z i * (star v ⬝ᵥ (B i *ᵥ v))).im := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.mul_im, ← (hB' i).2, mul_zero, zero_add]
    exact mul_nonneg (hz i) (hB' i).1
  have := mul_pos hx hvv
  linarith

omit [Fintype σ] in
theorem IsStable.isRoot_im_neg [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]}
    (hQ : IsStable Q) (i : σ) {x : ℂ} {z : σ → ℂ} (hx : 0 < x.im)
    (hz : ∀ k, 0 ≤ (z k).im) :
    ∀ r, (restrictLine Q x z (Pi.single i 1)).IsRoot r → r.im < 0 := by
  intro r hr
  by_contra hle
  rw [not_lt] at hle
  refine hQ x (fun k => z k + r * (Pi.single i (1 : ℂ) : σ → ℂ) k) hx (fun k => ?_)
    (by rw [← eval_restrictLine]; exact hr)
  by_cases hk : k = i
  · rw [hk]
    simpa using add_nonneg (hz i) hle
  · simpa [hk] using hz k

theorem IsStable.sub_pderiv [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]}
    (hQ : IsStable Q) (i : σ) : IsStable (Q - MvPolynomial.pderiv i Q) := by
  intro x z hx hz
  have h0 : (restrictLine Q x z (Pi.single i 1)).eval 0 ≠ 0 := by
    rw [eval_restrictLine]
    simpa using hQ x z hx hz
  have e : evalAt (Q - MvPolynomial.pderiv i Q) x z = (restrictLine Q x z (Pi.single i 1) -
      derivative (restrictLine Q x z (Pi.single i 1))).eval 0 := by
    rw [evalAt_sub, eval_sub, derivative_restrictLine_single, eval_restrictLine,
      eval_restrictLine]
    simp
  rw [e]
  exact eval_sub_derivative_ne_zero (w := 0)
    (fun r hr => (hQ.isRoot_im_neg i hx hz r hr).trans_eq Complex.zero_im.symm) h0

theorem IsStable.prodOneSubPderiv [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]}
    (hQ : IsStable Q) (L : List σ) : IsStable (prodOneSubPderiv L Q) := by
  induction L with
  | nil => exact hQ
  | cons i L ih =>
    rw [prodOneSubPderiv_cons]
    exact ih.sub_pderiv i

end B0076
