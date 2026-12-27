module

public import B0149.Qutrit.Weyl
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0149

open Matrix

noncomputable section

def rowForm {ι : Type} (Γ : Finset ι) (p : ι → Fin 3 → ℂ) (r : Fin 3 → ℂ) : ℝ :=
  ∑ m ∈ Γ, ‖∑ j, r j * p m j‖ ^ 2

def pairForm (α δ x y : ℝ) (A B : ℂ) : ℝ :=
  α * ‖A‖ ^ 2 + δ * ‖B‖ ^ 2 + 2 * (x * (A * star B).re - y * (A * star B).im)

theorem rowForm_nonneg {ι : Type} (Γ : Finset ι) (p : ι → Fin 3 → ℂ) (r : Fin 3 → ℂ) :
    0 ≤ rowForm Γ p r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pairForm_neg (α δ x y : ℝ) (A B : ℂ) :
    pairForm (-α) (-δ) (-x) (-y) A B = -pairForm α δ x y A B := by
  unfold pairForm
  ring

theorem norm_mul_add_mul_sq (m₁ m₂ A B : ℂ) :
    ‖m₁ * A + m₂ * B‖ ^ 2 =
      ‖m₁‖ ^ 2 * ‖A‖ ^ 2 + ‖m₂‖ ^ 2 * ‖B‖ ^ 2 + 2 * (m₁ * star m₂ * (A * star B)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem norm_mul_add_mul_sq_of_factor {α δ x y t : ℝ} {m₁ m₂ : ℂ}
    (h₁ : ‖m₁‖ ^ 2 = 1 + t * α) (h₂ : ‖m₂‖ ^ 2 = 1 + t * δ)
    (h₁₂ : m₁ * star m₂ = (t : ℂ) * ⟨x, y⟩) (A B : ℂ) :
    ‖m₁ * A + m₂ * B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + t * pairForm α δ x y A B := by
  rw [norm_mul_add_mul_sq, h₁, h₂, h₁₂, pairForm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem pairForm_eq_re (α δ x y : ℝ) (A B : ℂ) :
    pairForm α δ x y A B =
      (star A * ((α : ℂ) * A + ⟨x, -y⟩ * B) + star B * (⟨x, y⟩ * A + (δ : ℂ) * B)).re := by
  unfold pairForm
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem kernel_of_pairForm_eq_zero {α δ x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ α * δ) {A B : ℂ} (h : pairForm α δ x y A B = 0) :
    (α : ℂ) * A + ⟨x, -y⟩ * B = 0 ∧ (⟨x, y⟩ : ℂ) * A + (δ : ℂ) * B = 0 := by
  have e1 : ‖(α : ℂ) * A + ⟨x, -y⟩ * B‖ ^ 2 =
      α * pairForm α δ x y A B - (α * δ - (x ^ 2 + y ^ 2)) * ‖B‖ ^ 2 := by
    unfold pairForm
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e2 : ‖(⟨x, y⟩ : ℂ) * A + (δ : ℂ) * B‖ ^ 2 =
      δ * pairForm α δ x y A B - (α * δ - (x ^ 2 + y ^ 2)) * ‖A‖ ^ 2 := by
    unfold pairForm
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h, mul_zero, zero_sub] at e1 e2
  have hB := sq_nonneg ‖B‖
  have hA := sq_nonneg ‖A‖
  have hd : 0 ≤ α * δ - (x ^ 2 + y ^ 2) := by linarith
  constructor
  · have h0 : ‖(α : ℂ) * A + ⟨x, -y⟩ * B‖ ^ 2 = 0 := by
      have := sq_nonneg ‖(α : ℂ) * A + ⟨x, -y⟩ * B‖
      nlinarith [mul_nonneg hd hB]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
  · have h0 : ‖(⟨x, y⟩ : ℂ) * A + (δ : ℂ) * B‖ ^ 2 = 0 := by
      have := sq_nonneg ‖(⟨x, y⟩ : ℂ) * A + (δ : ℂ) * B‖
      nlinarith [mul_nonneg hd hA]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

def pairRow (a b : Fin 3 → ℂ) (j : Fin 3) : Fin 4 → ℝ :=
  ![‖a j‖ ^ 2, ‖b j‖ ^ 2, 2 * (a j * star (b j)).re, -(2 * (a j * star (b j)).im)]

def pairMatrix (a b : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![pairRow a b 0, pairRow a b 1, pairRow a b 2, 0]

theorem pairForm_eq_pairMatrix (a b : Fin 3 → ℂ) (v : Fin 4 → ℝ) (j : Fin 3) :
    pairForm (v 0) (v 1) (v 2) (v 3) (a j) (b j) = (pairMatrix a b *ᵥ v) (Fin.castSucc j) := by
  have e : ∀ j : Fin 3, pairMatrix a b (Fin.castSucc j) = pairRow a b j := by
    intro j
    fin_cases j <;> rfl
  simp only [mulVec, dotProduct, e, Fin.sum_univ_four, pairRow, pairForm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem exists_pair_parameters (a b : Fin 3 → ℂ) :
    ∃ α δ x y : ℝ, ¬(α = 0 ∧ δ = 0 ∧ x = 0 ∧ y = 0) ∧
      ∀ j, pairForm α δ x y (a j) (b j) = 0 := by
  have hdet : (pairMatrix a b).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 3 fun k => by simp [pairMatrix]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v 0, v 1, v 2, v 3, fun h => hv0 ?_, fun j => ?_⟩
  · funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · rw [pairForm_eq_pairMatrix, hv, Pi.zero_apply]

theorem exists_shift_parameter (α δ x y S : ℝ) (hne : ¬(α = 0 ∧ δ = 0 ∧ x = 0 ∧ y = 0))
    (hS : 0 ≤ S) (hpsd : x ^ 2 + y ^ 2 ≤ α * δ → S = 0) :
    ∃ t : ℝ, 0 ≤ 1 + t * α ∧ 0 ≤ 1 + t * δ ∧
      (1 + t * α) * (1 + t * δ) = t ^ 2 * (x ^ 2 + y ^ 2) ∧ 0 ≤ t * S := by
  set R := Real.sqrt (((α - δ) / 2) ^ 2 + (x ^ 2 + y ^ 2)) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = ((α - δ) / 2) ^ 2 + (x ^ 2 + y ^ 2) := Real.sq_sqrt (by positivity)
  have hRb := abs_le_of_sq_le_sq' (show ((α - δ) / 2) ^ 2 ≤ R ^ 2 by
    rw [hR2]
    nlinarith [sq_nonneg x, sq_nonneg y]) hR0
  have hshift : ∀ h t : ℝ, t * h = -1 → (h - α) * (h - δ) = x ^ 2 + y ^ 2 →
      (1 + t * α) * (1 + t * δ) = t ^ 2 * (x ^ 2 + y ^ 2) ∧ 1 + t * α = t * (α - h) ∧
        1 + t * δ = t * (δ - h) := by
    intro h t hth hroot
    refine ⟨?_, by linear_combination hth, by linear_combination hth⟩
    linear_combination t ^ 2 * hroot + (1 - t * h + t * (α + δ)) * hth
  by_cases hneg : (α + δ) / 2 - R < 0
  · set h := (α + δ) / 2 - R with hh
    have hth : (-1 / h) * h = -1 := div_mul_cancel₀ (-1) hneg.ne
    have hroot : (h - α) * (h - δ) = x ^ 2 + y ^ 2 := by
      rw [hh]
      linear_combination hR2
    obtain ⟨e3, e1, e2⟩ := hshift h (-1 / h) hth hroot
    have ht : 0 ≤ -1 / h := div_nonneg_of_nonpos (by norm_num) hneg.le
    refine ⟨-1 / h, ?_, ?_, e3, mul_nonneg ht hS⟩
    · rw [e1]
      exact mul_nonneg ht (by linarith [hRb.1, hRb.2, hh])
    · rw [e2]
      exact mul_nonneg ht (by linarith [hRb.1, hRb.2, hh])
  · push Not at hneg
    have hm : R ≤ (α + δ) / 2 := by linarith
    have hxy : x ^ 2 + y ^ 2 ≤ α * δ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hm) (show 0 ≤ (α + δ) / 2 + R by linarith)]
    have hS0 := hpsd hxy
    have hpos : 0 < (α + δ) / 2 + R := by
      by_contra hc
      push Not at hc
      have hR' : R = 0 := by linarith
      have hsum : α + δ = 0 := by linarith
      rw [hR'] at hR2
      have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg ((α - δ) / 2)]
      have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg ((α - δ) / 2)]
      have hd2 : ((α - δ) / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg ((α - δ) / 2)]
      have hd : (α - δ) / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hd2
      exact hne ⟨by linarith, by linarith, pow_eq_zero_iff two_ne_zero |>.mp hx2,
        pow_eq_zero_iff two_ne_zero |>.mp hy2⟩
    set h := (α + δ) / 2 + R with hh
    have hth : (-1 / h) * h = -1 := div_mul_cancel₀ (-1) hpos.ne'
    have hroot : (h - α) * (h - δ) = x ^ 2 + y ^ 2 := by
      rw [hh]
      linear_combination hR2
    obtain ⟨e3, e1, e2⟩ := hshift h (-1 / h) hth hroot
    have ht : -1 / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le
    refine ⟨-1 / h, ?_, ?_, e3, by rw [hS0, mul_zero]⟩
    · rw [e1]
      exact mul_nonneg_of_nonpos_of_nonpos ht (by linarith [hRb.1, hRb.2, hh])
    · rw [e2]
      exact mul_nonneg_of_nonpos_of_nonpos ht (by linarith [hRb.1, hRb.2, hh])

theorem exists_factor {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) {z : ℂ} (hz : p * r = ‖z‖ ^ 2) :
    ∃ m₁ m₂ : ℂ, ‖m₁‖ ^ 2 = p ∧ ‖m₂‖ ^ 2 = r ∧ m₁ * star m₂ = z := by
  have hsq : ∀ s : ℝ, 0 ≤ s → ‖((Real.sqrt s : ℝ) : ℂ)‖ ^ 2 = s := by
    intro s hs
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  by_cases hp0 : p = 0
  · have hz0 : z = 0 := by
      rw [hp0, zero_mul] at hz
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz.symm)
    exact ⟨0, (Real.sqrt r : ℂ), by simp [hp0], hsq r hr, by rw [hz0, zero_mul]⟩
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨(Real.sqrt p : ℂ), star z * (((Real.sqrt p)⁻¹ : ℝ) : ℂ), hsq p hp, ?_, ?_⟩
    · rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt hp, ← hz]
      field_simp
    · rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
      rw [show ((Real.sqrt p : ℝ) : ℂ) * (z * (((Real.sqrt p)⁻¹ : ℝ) : ℂ)) =
          z * ((Real.sqrt p * (Real.sqrt p)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        mul_inv_cancel₀ hs, Complex.ofReal_one, mul_one]

theorem sum_mul_add_mul (m₁ m₂ : ℂ) (a b q : Fin 3 → ℂ) :
    ∑ j, (m₁ * a j + m₂ * b j) * q j = m₁ * ∑ j, a j * q j + m₂ * ∑ j, b j * q j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_linear_combination (c₁ c₂ : ℂ) (a b q : Fin 3 → ℂ) :
    c₁ * ∑ j, a j * q j + c₂ * ∑ j, b j * q j = ∑ j, (c₁ * a j + c₂ * b j) * q j :=
  (sum_mul_add_mul c₁ c₂ a b q).symm

theorem exists_merge {ι : Type} (Γ : Finset ι) (p : ι → Fin 3 → ℂ) (a b : Fin 3 → ℂ) :
    ∃ g : Fin 3 → ℂ, (∀ j, ‖g j‖ ^ 2 = ‖a j‖ ^ 2 + ‖b j‖ ^ 2) ∧
      rowForm Γ p a + rowForm Γ p b ≤ rowForm Γ p g := by
  obtain ⟨α₀, δ₀, x₀, y₀, hne₀, hc₀⟩ := exists_pair_parameters a b
  obtain ⟨α, δ, x, y, hne, hc, hS⟩ : ∃ α δ x y : ℝ, ¬(α = 0 ∧ δ = 0 ∧ x = 0 ∧ y = 0) ∧
      (∀ j, pairForm α δ x y (a j) (b j) = 0) ∧
      0 ≤ ∑ m ∈ Γ, pairForm α δ x y (∑ j, a j * p m j) (∑ j, b j * p m j) := by
    by_cases h : 0 ≤ ∑ m ∈ Γ, pairForm α₀ δ₀ x₀ y₀ (∑ j, a j * p m j) (∑ j, b j * p m j)
    · exact ⟨α₀, δ₀, x₀, y₀, hne₀, hc₀, h⟩
    · refine ⟨-α₀, -δ₀, -x₀, -y₀, fun h' => hne₀ ⟨?_, ?_, ?_, ?_⟩, fun j => ?_, ?_⟩
      · linarith [h'.1]
      · linarith [h'.2.1]
      · linarith [h'.2.2.1]
      · linarith [h'.2.2.2]
      · rw [pairForm_neg, hc₀ j, neg_zero]
      · simp only [pairForm_neg, Finset.sum_neg_distrib]
        linarith
  have hpsd : x ^ 2 + y ^ 2 ≤ α * δ →
      ∑ m ∈ Γ, pairForm α δ x y (∑ j, a j * p m j) (∑ j, b j * p m j) = 0 := by
    intro hxy
    refine Finset.sum_eq_zero fun m _ => ?_
    have hk : ∀ j, (α : ℂ) * a j + ⟨x, -y⟩ * b j = 0 ∧ (⟨x, y⟩ : ℂ) * a j + (δ : ℂ) * b j = 0 :=
      fun j => kernel_of_pairForm_eq_zero hxy (hc j)
    rw [pairForm_eq_re, sum_linear_combination, sum_linear_combination]
    simp only [(hk _).1, (hk _).2, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
      Complex.zero_re]
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := exists_shift_parameter α δ x y _ hne hS hpsd
  have hnorm : (1 + t * α) * (1 + t * δ) = ‖(t : ℂ) * ⟨x, y⟩‖ ^ 2 := by
    rw [h₃, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_mk]
    ring
  obtain ⟨m₁, m₂, hm₁, hm₂, hm₁₂⟩ := exists_factor h₁ h₂ hnorm
  refine ⟨fun j => m₁ * a j + m₂ * b j, fun j => ?_, ?_⟩
  · show ‖m₁ * a j + m₂ * b j‖ ^ 2 = _
    rw [norm_mul_add_mul_sq_of_factor hm₁ hm₂ hm₁₂, hc j, mul_zero, add_zero]
  · have e : rowForm Γ p (fun j => m₁ * a j + m₂ * b j) = rowForm Γ p a + rowForm Γ p b +
        t * ∑ m ∈ Γ, pairForm α δ x y (∑ j, a j * p m j) (∑ j, b j * p m j) := by
      simp only [rowForm, sum_mul_add_mul, norm_mul_add_mul_sq_of_factor hm₁ hm₂ hm₁₂]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    linarith

theorem exists_merge_finset {ι κ : Type} [DecidableEq κ] (Γ : Finset ι) (p : ι → Fin 3 → ℂ)
    (s : Finset κ) (r : κ → Fin 3 → ℂ) :
    ∃ g : Fin 3 → ℂ, (∀ j, ‖g j‖ ^ 2 = ∑ l ∈ s, ‖r l j‖ ^ 2) ∧
      ∑ l ∈ s, rowForm Γ p (r l) ≤ rowForm Γ p g := by
  refine Finset.induction_on s ?_ ?_
  · refine ⟨0, fun j => by simp, ?_⟩
    simp [rowForm]
  · intro l s hl ih
    obtain ⟨g, hg₁, hg₂⟩ := ih
    obtain ⟨g', hg'₁, hg'₂⟩ := exists_merge Γ p (r l) g
    refine ⟨g', fun j => by rw [hg'₁, hg₁, Finset.sum_insert hl], ?_⟩
    rw [Finset.sum_insert hl]
    linarith

theorem sum_rowForm_le {ι κ : Type} [DecidableEq κ] (Γ : Finset ι) (p : ι → Fin 3 → ℂ) (C : ℝ)
    (hC : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → rowForm Γ p z ≤ C) (s : Finset κ)
    (r : κ → Fin 3 → ℂ) (hcol : ∀ j, ∑ l ∈ s, ‖r l j‖ ^ 2 ≤ 1) :
    ∑ l ∈ s, rowForm Γ p (r l) ≤ C := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_merge_finset Γ p s r
  obtain ⟨g', hg'₁, hg'₂⟩ := exists_merge Γ p g fun j => (Real.sqrt (1 - ‖g j‖ ^ 2) : ℂ)
  have hz : ∀ j, ‖g' j‖ = 1 := by
    intro j
    have h := hg'₁ j
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith [hg₁ j, hcol j])] at h
    nlinarith [norm_nonneg (g' j)]
  have he := rowForm_nonneg Γ p fun j => (Real.sqrt (1 - ‖g j‖ ^ 2) : ℂ)
  have := hC g' hz
  linarith

end

end B0149
