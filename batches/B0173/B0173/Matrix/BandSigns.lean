module

public import B0173.Matrix.BandHalving
public import B0173.Matrix.RelativeHalving

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem re_star_dotProduct_comm (a b : m → ℂ) : (star b ⬝ᵥ a).re = (star a ⬝ᵥ b).re := by
  have h : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
    rw [← star_dotProduct_star, star_star]
  rw [h, Complex.star_def, Complex.conj_re]

omit [DecidableEq m] in
theorem two_mul_re_le (a b : m → ℂ) {t : ℝ} (ht : 0 < t) :
    2 * (star a ⬝ᵥ b).re ≤ t * (star a ⬝ᵥ a).re + t⁻¹ * (star b ⬝ᵥ b).re := by
  have h0 := re_star_dotProduct_self ((t : ℂ) • a - b)
  have hn : 0 ≤ (star ((t : ℂ) • a - b) ⬝ᵥ ((t : ℂ) • a - b)).re := by
    rw [h0]
    exact sum_nonneg fun c _ => Complex.normSq_nonneg _
  have e : (star ((t : ℂ) • a - b) ⬝ᵥ ((t : ℂ) • a - b)).re =
      t ^ 2 * (star a ⬝ᵥ a).re - 2 * t * (star a ⬝ᵥ b).re + (star b ⬝ᵥ b).re := by
    rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul]
    simp only [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    rw [re_star_dotProduct_comm a b]
    ring
  rw [e] at hn
  have h1 : 2 * t * (star a ⬝ᵥ b).re ≤ t * (t * (star a ⬝ᵥ a).re + t⁻¹ * (star b ⬝ᵥ b).re) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    nlinarith
  rw [show 2 * t * (star a ⬝ᵥ b).re = t * (2 * (star a ⬝ᵥ b).re) by ring] at h1
  exact le_of_mul_le_mul_left h1 ht

theorem re_dotProduct_spectral_le {Y : Matrix m m ℂ} (hY : Y.IsHermitian) {η : ℝ}
    (h : ∀ k, |hY.eigenvalues k| < η) (z : m → ℂ) :
    |(star z ⬝ᵥ (Y *ᵥ z)).re| ≤ η * (star z ⬝ᵥ z).re := by
  have e1 := dotProduct_mulVec_spectralFunction hY (fun t => t) z
  rw [spectralFunction_id] at e1
  rw [e1, Complex.ofReal_re, dotProduct_self_eq_sum hY, Complex.ofReal_re, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖eigenCoefficients hY z k‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (h k).le (by positivity)

theorem re_dotProduct_mulVec_self_le {Y : Matrix m m ℂ} (hY : Y.IsHermitian) {η : ℝ}
    (h : ∀ k, |hY.eigenvalues k| < η) (z : m → ℂ) :
    (star (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z)).re ≤ η ^ 2 * (star z ⬝ᵥ z).re := by
  have e0 : star (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = star z ⬝ᵥ ((Y * Y) *ᵥ z) := by
    rw [star_mulVec, ← dotProduct_mulVec, hY.eq, mulVec_mulVec]
  have e1 := dotProduct_mulVec_spectralFunction hY (fun t => t * t) z
  rw [← spectralFunction_mul, spectralFunction_id] at e1
  rw [e0, e1, Complex.ofReal_re, dotProduct_self_eq_sum hY, Complex.ofReal_re, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hk := h k
  have h2 : hY.eigenvalues k * hY.eigenvalues k ≤ η ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk.le 2
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

omit [DecidableEq m] in
theorem dotProduct_mulVec_hermitian {P : Matrix m m ℂ} (hP : Pᴴ = P) (x w : m → ℂ) :
    star x ⬝ᵥ (P *ᵥ w) = star (P *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, hP]

omit [DecidableEq m] in
theorem dotProduct_idempotent {P : Matrix m m ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (x w : m → ℂ) : star (P *ᵥ x) ⬝ᵥ (P *ᵥ w) = star (P *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec_hermitian hP, mulVec_mulVec, hPP]

theorem re_idempotent_le {P : Matrix m m ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (h1 : ((1 : Matrix m m ℂ) - P).PosSemidef) (x : m → ℂ) :
    (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  rw [dotProduct_idempotent hP hPP, ← dotProduct_mulVec_hermitian hP]
  have := re_dotProduct_nonneg h1 x
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at this
  linarith

omit [DecidableEq m] in
theorem band_mul_eq {P R Δ : Matrix m m ℂ} (hPP : P * P = P) (hPR : P * R = P) (hRP : R * P = P)
    (hRR : R * R = R) :
    P * (P * Δ * R + R * Δ * P - P * Δ * P) * R = P * Δ * R ∧
      P * (P * Δ * R + R * Δ * P - P * Δ * P) * P = P * Δ * P := by
  have hPP' : ∀ X : Matrix m m ℂ, P * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hPP]
  have hPR' : ∀ X : Matrix m m ℂ, P * (R * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hPR]
  have hRP' : ∀ X : Matrix m m ℂ, R * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hRP]
  have hRR' : ∀ X : Matrix m m ℂ, R * (R * X) = R * X := fun X => by
    rw [← Matrix.mul_assoc, hRR]
  constructor
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc,
      hRR, hPP', hPR', add_sub_cancel_right]
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc,
      hRP, hPP', hPR', add_sub_cancel_right]

omit [DecidableEq m] in
theorem dotProduct_mulVec_conjTranspose' (M : Matrix m m ℂ) (x y : m → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

theorem re_band_le {P R Δ : Matrix m m ℂ} (hP : Pᴴ = P) (hR : Rᴴ = R) (hΔ : Δᴴ = Δ)
    (hPP : P * P = P) (hPR : P * R = P) (hRP : R * P = P) (hRR : R * R = R)
    (hR1 : ((1 : Matrix m m ℂ) - R).PosSemidef)
    (hY : (P * Δ * R + R * Δ * P - P * Δ * P).IsHermitian) {η : ℝ}
    (hη : ∀ k, |hY.eigenvalues k| < η) (_hη0 : 0 ≤ η) {t : ℝ} (ht : 0 < t) (x : m → ℂ) :
    |(star x ⬝ᵥ ((P * Δ * R + R * Δ * P - P * Δ * P) *ᵥ x)).re| ≤
      (t + η) * (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re + t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re := by
  obtain ⟨e1, e2⟩ := band_mul_eq (Δ := Δ) hPP hPR hRP hRR
  set Y := P * Δ * R + R * Δ * P - P * Δ * P with hYdef
  have q1 : (star x ⬝ᵥ ((P * Δ * R) *ᵥ x)).re = (star (P *ᵥ x) ⬝ᵥ (Y *ᵥ (R *ᵥ x))).re := by
    rw [← e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_hermitian hP]
  have q2 : (star x ⬝ᵥ ((R * Δ * P) *ᵥ x)).re = (star x ⬝ᵥ ((P * Δ * R) *ᵥ x)).re := by
    have h : (R * Δ * P)ᴴ = P * Δ * R := by
      rw [conjTranspose_mul, conjTranspose_mul, hP, hR, hΔ, Matrix.mul_assoc]
    rw [dotProduct_mulVec_conjTranspose', h, re_star_dotProduct_comm]
  have q3 : (star x ⬝ᵥ ((P * Δ * P) *ᵥ x)).re = (star (P *ᵥ x) ⬝ᵥ (Y *ᵥ (P *ᵥ x))).re := by
    rw [← e2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_hermitian hP]
  have hsplit : (star x ⬝ᵥ (Y *ᵥ x)).re =
      2 * (star (P *ᵥ x) ⬝ᵥ (Y *ᵥ (R *ᵥ x))).re - (star (P *ᵥ x) ⬝ᵥ (Y *ᵥ (P *ᵥ x))).re := by
    rw [hYdef, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re,
      Complex.add_re, q2, q1, q3]
    ring
  have hRx := re_idempotent_le hR hRR hR1 x
  have hYR := re_dotProduct_mulVec_self_le hY hη (R *ᵥ x)
  have hYP := re_dotProduct_spectral_le hY hη (P *ᵥ x)
  have hu := two_mul_re_le (P *ᵥ x) (Y *ᵥ (R *ᵥ x)) ht
  have hl := two_mul_re_le (-(P *ᵥ x)) (Y *ᵥ (R *ᵥ x)) ht
  simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, Complex.neg_re] at hl

  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have h5 : t⁻¹ * (star (Y *ᵥ (R *ᵥ x)) ⬝ᵥ (Y *ᵥ (R *ᵥ x))).re ≤
      t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hYR.trans ?_) ht'
    exact mul_le_mul_of_nonneg_left hRx (sq_nonneg η)
  rw [abs_le] at hYP ⊢
  rw [hsplit]
  constructor <;> nlinarith

end

end B0173
