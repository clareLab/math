module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0073

open Finset Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem ofReal_complex (r : ℝ) : (RCLike.ofReal r : ℂ) = (r : ℂ) :=
  rfl

noncomputable def hermitianForm (R : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (R *ᵥ x)).re

def IsFeasiblePair (X R L : Matrix n n ℂ) : Prop :=
  R.PosSemidef ∧ L.PosSemidef ∧
    ∀ x y, ‖star x ⬝ᵥ (X *ᵥ y)‖ ^ 2 ≤ hermitianForm R x * hermitianForm L y

theorem hermitianForm_one (x : n → ℂ) :
    hermitianForm 1 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ n)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [hermitianForm, one_mulVec, h, ofReal_complex, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hermitianForm_one_nonneg (x : n → ℂ) : 0 ≤ hermitianForm 1 x := by
  rw [hermitianForm_one]
  positivity

theorem norm_dotProduct_sq_le (x y : n → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ hermitianForm 1 x * hermitianForm 1 y := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ n)
    (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [hermitianForm_one, hermitianForm_one, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [DecidableEq n] in
theorem dotProduct_mulVec_eq_conjTranspose (M : Matrix n n ℂ) (x y : n → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

omit [DecidableEq n] in
theorem hermitianForm_conj (G R : Matrix n n ℂ) (x : n → ℂ) :
    hermitianForm (G * R * Gᴴ) x = hermitianForm R (Gᴴ *ᵥ x) := by
  rw [hermitianForm, hermitianForm, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec_eq_conjTranspose G]

theorem hermitianForm_mul_conjTranspose (G : Matrix n n ℂ) (x : n → ℂ) :
    hermitianForm (G * Gᴴ) x = hermitianForm 1 (Gᴴ *ᵥ x) := by
  rw [← hermitianForm_conj, Matrix.mul_one]

omit [DecidableEq n] in
theorem hermitianForm_sum {ι : Type*} (s : Finset ι) (R : ι → Matrix n n ℂ) (x : n → ℂ) :
    hermitianForm (∑ a ∈ s, R a) x = ∑ a ∈ s, hermitianForm (R a) x := by
  simp only [hermitianForm, sum_mulVec, dotProduct_sum, Complex.re_sum]

omit [DecidableEq n] in
theorem hermitianForm_smul (c : ℝ) (R : Matrix n n ℂ) (x : n → ℂ) :
    hermitianForm ((c : ℂ) • R) x = c * hermitianForm R x := by
  simp only [hermitianForm, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

omit [DecidableEq n] in
theorem hermitianForm_nonneg {R : Matrix n n ℂ} (hR : R.PosSemidef) (x : n → ℂ) :
    0 ≤ hermitianForm R x :=
  hR.re_dotProduct_nonneg x

omit [DecidableEq n] in
theorem IsFeasiblePair.norm_le {X R L : Matrix n n ℂ} (h : IsFeasiblePair X R L)
    (x y : n → ℂ) :
    ‖star x ⬝ᵥ (X *ᵥ y)‖ ≤ √(hermitianForm R x) * √(hermitianForm L y) := by
  rw [← Real.sqrt_mul (hermitianForm_nonneg h.1 x)]
  exact Real.le_sqrt_of_sq_le (h.2.2 x y)

theorem isFeasiblePair_gram (X : Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c) :
    IsFeasiblePair ((c : ℂ) • X) ((c : ℂ) • (X * Xᴴ)) ((c : ℂ) • 1) := by
  have hc' : (0 : ℂ) ≤ c := Complex.zero_le_real.2 hc
  refine ⟨(posSemidef_self_mul_conjTranspose X).smul hc', PosSemidef.one.smul hc',
    fun x y => ?_⟩
  rw [hermitianForm_smul, hermitianForm_smul, hermitianForm_mul_conjTranspose, smul_mulVec,
    dotProduct_smul, smul_eq_mul, norm_mul, mul_pow, dotProduct_mulVec_eq_conjTranspose X]
  have h := norm_dotProduct_sq_le (Xᴴ *ᵥ x) y
  have h0 : ‖(c : ℂ)‖ ^ 2 = c * c := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc]
    ring
  rw [h0]
  nlinarith [mul_nonneg hc hc]

omit [DecidableEq n] in
theorem IsFeasiblePair.conj {X R L : Matrix n n ℂ} (h : IsFeasiblePair X R L)
    (G H : Matrix n n ℂ) : IsFeasiblePair (G * X * Hᴴ) (G * R * Gᴴ) (H * L * Hᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same G, h.2.1.mul_mul_conjTranspose_same H,
    fun x y => ?_⟩
  rw [hermitianForm_conj, hermitianForm_conj, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec_eq_conjTranspose G]
  exact h.2.2 _ _

omit [DecidableEq n] in
theorem sum_norm_le_of_feasible {ι : Type*} (s : Finset ι) (X R L : ι → Matrix n n ℂ)
    (h : ∀ a, IsFeasiblePair (X a) (R a) (L a)) (x y : n → ℂ) :
    ∑ a ∈ s, ‖star x ⬝ᵥ (X a *ᵥ y)‖ ≤
      √(hermitianForm (∑ a ∈ s, R a) x) * √(hermitianForm (∑ a ∈ s, L a) y) := by
  rw [hermitianForm_sum, hermitianForm_sum]
  refine (Finset.sum_le_sum fun a _ => (h a).norm_le x y).trans ?_
  exact Real.sum_sqrt_mul_sqrt_le s (fun a => hermitianForm_nonneg (h a).1 x)
    (fun a => hermitianForm_nonneg (h a).2.1 y)

theorem exists_mul_conjTranspose_of_posSemidef {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (hdet : R.det ≠ 0) : ∃ G : Matrix n n ℂ, R = G * Gᴴ ∧ G.det ≠ 0 := by
  set U : Matrix n n ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal fun i => ((√(hR.isHermitian.eigenvalues i) : ℝ) : ℂ)
  have hDD : D * Dᴴ = diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hR.eigenvalues_nonneg i)]
    rfl
  have hRG : R = U * D * (U * D)ᴴ := by
    conv_lhs => rw [hR.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, conjTranspose_mul, Matrix.mul_assoc U D,
      ← Matrix.mul_assoc D, hDD, star_eq_conjTranspose]
    exact Matrix.mul_assoc _ _ _
  refine ⟨U * D, hRG, fun h0 => hdet ?_⟩
  rw [hRG, det_mul, h0, zero_mul]

theorem det_conj (G Y : Matrix n n ℂ) : (G * Y * Gᴴ).det = Y.det * (G * Gᴴ).det := by
  rw [det_mul, det_mul, det_mul]
  ring

theorem det_im_of_posSemidef {Y : Matrix n n ℂ} (hY : Y.PosSemidef) : Y.det.im = 0 := by
  rw [hY.isHermitian.det_eq_prod_eigenvalues]
  simp only [ofReal_complex]
  rw [← Complex.ofReal_prod, Complex.ofReal_im]

theorem det_re_nonneg_of_posSemidef {Y : Matrix n n ℂ} (hY : Y.PosSemidef) : 0 ≤ Y.det.re := by
  rw [hY.isHermitian.det_eq_prod_eigenvalues]
  simp only [ofReal_complex]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => hY.eigenvalues_nonneg i

theorem det_re_le_of_posSemidef {Y : Matrix n n ℂ} (hY : Y.PosSemidef) :
    Y.det.re ≤ (Y.trace.re / Fintype.card n) ^ Fintype.card n := by
  rw [hY.isHermitian.det_eq_prod_eigenvalues, hY.isHermitian.trace_eq_sum_eigenvalues]
  simp only [ofReal_complex]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Complex.ofReal_sum, Complex.ofReal_re]
  set m := Fintype.card n
  by_cases hm : m = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 hm
    simp [hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hev := hY.eigenvalues_nonneg
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (m : ℝ)⁻¹)
    hY.isHermitian.eigenvalues (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hm'.ne')
    (fun i _ => hev i)
  have h2 := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev i) _) h m
  rw [← Finset.prod_pow] at h2
  simp only [Real.rpow_inv_natCast_pow (hev _) hm] at h2
  convert h2 using 2
  rw [← Finset.mul_sum, div_eq_inv_mul]

theorem det_re_le_one {X : Matrix n n ℂ} (hX : X.PosSemidef)
    (h : ∀ x, hermitianForm X x ≤ hermitianForm 1 x) : X.det.re ≤ 1 := by
  rw [hX.isHermitian.det_eq_prod_eigenvalues]
  simp only [ofReal_complex]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  refine Finset.prod_le_one₀ (fun i _ => hX.eigenvalues_nonneg i) fun i _ => ?_
  have h1 := h (WithLp.ofLp (hX.isHermitian.eigenvectorBasis i))
  rw [hermitianForm_one, WithLp.toLp_ofLp, hX.isHermitian.eigenvectorBasis.orthonormal.1 i,
    one_pow] at h1
  rw [hX.isHermitian.eigenvalues_eq i]
  exact h1

end B0073
