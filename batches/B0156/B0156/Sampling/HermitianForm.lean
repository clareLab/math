module

public import B0156.Spectrum.RaisingOperator

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]

noncomputable def hermitianForm (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re

lemma hermitianForm_add (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (A + B) x = hermitianForm A x + hermitianForm B x := by
  simp [hermitianForm, add_mulVec, dotProduct_add]

lemma hermitianForm_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (A - B) x = hermitianForm A x - hermitianForm B x := by
  simp [hermitianForm, sub_mulVec, dotProduct_sub]

lemma hermitianForm_neg (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (-A) x = -hermitianForm A x := by
  simp [hermitianForm, neg_mulVec, dotProduct_neg]

lemma hermitianForm_smul (c : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm ((c : ℂ) • A) x = c * hermitianForm A x := by
  simp [hermitianForm, Matrix.smul_mulVec, dotProduct_smul]

lemma hermitianForm_zero (x : ι → ℂ) : hermitianForm (0 : Matrix ι ι ℂ) x = 0 := by
  simp [hermitianForm]

lemma hermitianForm_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (∑ k ∈ s, A k) x = ∑ k ∈ s, hermitianForm (A k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianForm_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hermitianForm_add, ih]

lemma hermitianForm_one [DecidableEq ι] (x : ι → ℂ) :
    hermitianForm (1 : Matrix ι ι ℂ) x = sqNorm x := by
  rw [hermitianForm, one_mulVec, re_star_dotProduct_eq_sqNorm]

lemma star_dotProduct_mulVec_swap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x y : ι → ℂ) :
    star y ⬝ᵥ (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ y)) := by
  simp only [dotProduct, mulVec, mul_sum, star_sum, Pi.star_apply, star_mul', star_star]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : star (A i j) = A j i := by rw [← conjTranspose_apply, hA.eq]
  rw [h]
  ring

lemma im_star_dotProduct_mulVec_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have h := congrArg Complex.im (star_dotProduct_mulVec_swap hA x x)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

lemma hermitianForm_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ hermitianForm A x := by
  have h1 := (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg x)).1
  simpa [hermitianForm] using h1

lemma posSemidef_of_hermitianForm_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (h : ∀ x, 0 ≤ hermitianForm A x) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [Complex.nonneg_iff]
  exact ⟨h x, (im_star_dotProduct_mulVec_self hA x).symm⟩

lemma hermitianForm_mono {A B : Matrix ι ι ℂ} (h : A ≤ B) (x : ι → ℂ) :
    hermitianForm A x ≤ hermitianForm B x := by
  have := hermitianForm_nonneg (Matrix.le_iff.mp h) x
  rw [hermitianForm_sub] at this
  linarith

lemma le_of_hermitianForm_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x, hermitianForm A x ≤ hermitianForm B x) : A ≤ B := by
  rw [Matrix.le_iff]
  refine posSemidef_of_hermitianForm_nonneg (hB.sub hA) fun x => ?_
  rw [hermitianForm_sub]
  linarith [h x]

lemma hermitianForm_conj (C A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (Cᴴ * A * C) x = hermitianForm A (C *ᵥ x) := by
  unfold hermitianForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec]
  exact congrArg Complex.re (dotProduct_mulVec (star x) Cᴴ (A *ᵥ (C *ᵥ x)))

lemma hermitianForm_mul_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    hermitianForm (A * A) x = sqNorm (A *ᵥ x) := by
  unfold hermitianForm
  rw [← mulVec_mulVec, ← re_star_dotProduct_eq_sqNorm, star_mulVec, ← dotProduct_mulVec,
    hA.eq]

lemma normSq_le_mul_of_quadratic {p q N : ℝ} (hq : 0 ≤ q) (_hN : 0 ≤ N)
    (h : ∀ r : ℝ, 0 ≤ p - 2 * r * N + r ^ 2 * N * q) : N ≤ p * q := by
  rcases hq.lt_or_eq with hq | hq
  · have htq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq.ne'
    have h1 := h q⁻¹
    have h2 : q * (p - 2 * q⁻¹ * N + q⁻¹ ^ 2 * N * q) = p * q - N := by
      linear_combination (N * (q⁻¹ * q - 1)) * htq
    have := mul_nonneg hq.le h1
    linarith
  · rw [← hq] at h
    rw [← hq, mul_zero]
    by_contra hc
    push Not at hc
    have hs : (p + 1) / (2 * N) * (2 * N) = p + 1 := div_mul_cancel₀ _ (by positivity)
    have h1 := h ((p + 1) / (2 * N))
    have h2 : p - 2 * ((p + 1) / (2 * N)) * N + ((p + 1) / (2 * N)) ^ 2 * N * 0 = -1 := by
      linear_combination (-1 : ℝ) * hs
    linarith

lemma normSq_star_dotProduct_mulVec_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (a b : ι → ℂ) :
    Complex.normSq (star a ⬝ᵥ (A *ᵥ b)) ≤ hermitianForm A a * hermitianForm A b := by
  set c := star a ⬝ᵥ (A *ᵥ b) with hc
  have hsw : star b ⬝ᵥ (A *ᵥ a) = star c := star_dotProduct_mulVec_swap hA.isHermitian a b
  have hpa := im_star_dotProduct_mulVec_self hA.isHermitian a
  have hpb := im_star_dotProduct_mulVec_self hA.isHermitian b
  refine normSq_le_mul_of_quadratic (hermitianForm_nonneg hA b) (Complex.normSq_nonneg c)
    fun r => ?_
  have h0 := hermitianForm_nonneg hA (a + ((-(r : ℂ)) * star c) • b)
  have hexp : hermitianForm A (a + ((-(r : ℂ)) * star c) • b) =
      hermitianForm A a - 2 * r * Complex.normSq c + r ^ 2 * Complex.normSq c *
        hermitianForm A b := by
    unfold hermitianForm
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← hc, hsw]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, star_mul', star_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, hpb]
    ring
  rw [hexp] at h0
  exact h0

lemma sqNorm_mulVec_le {A : Matrix ι ι ℂ} [DecidableEq ι] (hA : A.PosSemidef) {b : ℝ}
    (hb : A ≤ (b : ℂ) • 1) (x : ι → ℂ) : sqNorm (A *ᵥ x) ≤ b * hermitianForm A x := by
  have hcs := normSq_star_dotProduct_mulVec_le hA (A *ᵥ x) x
  have hn : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ((sqNorm (A *ᵥ x) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [re_star_dotProduct_eq_sqNorm, Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      have := im_star_dotProduct_mulVec_self (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian)
        (A *ᵥ x)
      rwa [one_mulVec] at this
  rw [hn, Complex.normSq_ofReal] at hcs
  have h1 : hermitianForm A (A *ᵥ x) ≤ b * sqNorm (A *ᵥ x) := by
    have := hermitianForm_mono hb (A *ᵥ x)
    rwa [hermitianForm_smul, hermitianForm_one] at this
  have h2 := hermitianForm_nonneg hA x
  have h3 := sqNorm_nonneg (A *ᵥ x)
  rcases h3.lt_or_eq with h3 | h3
  · have : sqNorm (A *ᵥ x) * sqNorm (A *ᵥ x) ≤ b * sqNorm (A *ᵥ x) * hermitianForm A x := by
      calc _ ≤ hermitianForm A (A *ᵥ x) * hermitianForm A x := hcs
        _ ≤ b * sqNorm (A *ᵥ x) * hermitianForm A x := mul_le_mul_of_nonneg_right h1 h2
    nlinarith
  · rw [← h3]
    rcases le_or_gt 0 b with hb0 | hb0
    · exact mul_nonneg hb0 h2
    · have h5 := hermitianForm_mono hb x
      rw [hermitianForm_smul, hermitianForm_one] at h5
      have h6 : hermitianForm A x = 0 := le_antisymm (by nlinarith [sqNorm_nonneg x]) h2
      rw [h6, mul_zero]

end B0156
