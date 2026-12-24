module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace B0088

open Matrix Finset
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

theorem posSemidef_of_quadratic {M : Matrix ι ι ℝ} (hs : ∀ a b, M a b = M b a)
    (h : ∀ c : ι → ℝ, 0 ≤ ∑ a, ∑ b, c a * M a b * c b) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simpa [conjTranspose_apply] using hs b a
  · have e : star x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ b, x a * M a b * x b := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc]
    rw [e]
    exact h x

theorem quadratic_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ι → ℝ) :
    0 ≤ ∑ a, ∑ b, c a * M a b * c b := by
  have h := hM.dotProduct_mulVec_nonneg c
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using h

omit [Fintype ι] in
theorem symm_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (a b : ι) : M a b = M b a := by
  simpa using hM.1.apply b a

omit [Fintype ι] in
theorem posSemidef_hadamardPow {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (n : ℕ) :
    (Matrix.of fun a b => Γ a b ^ n).PosSemidef := by
  induction n with
  | zero =>
    convert posSemidef_vecMulVec_self_star (1 : ι → ℝ) using 1
    ext a b
    simp [vecMulVec_apply]
  | succ n ih =>
    convert ih.hadamard hΓ using 1
    ext a b
    simp [pow_succ]

theorem posSemidef_map_exp {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    (Γ.map Real.exp).PosSemidef := by
  refine posSemidef_of_quadratic (fun a b => by simp [symm_of_posSemidef hΓ a b]) fun c => ?_
  have hs : ∀ a b, HasSum (fun n : ℕ => c a * (Γ a b ^ n / n.factorial) * c b)
      (c a * Real.exp (Γ a b) * c b) := by
    intro a b
    have e : Real.exp (Γ a b) = NormedSpace.exp (Γ a b) := by rw [Real.exp_eq_exp_ℝ]
    rw [e]
    exact ((NormedSpace.expSeries_div_hasSum_exp (Γ a b)).mul_left (c a)).mul_right (c b)
  have hsum := hasSum_sum fun a (_ : a ∈ univ) => hasSum_sum fun b (_ : b ∈ univ) => hs a b
  simp only [map_apply]
  refine hsum.nonneg fun n => ?_
  have hq := quadratic_nonneg_of_posSemidef (posSemidef_hadamardPow hΓ n) c
  have e : ∑ a, ∑ b, c a * (Γ a b ^ n / n.factorial) * c b =
      (∑ a, ∑ b, c a * (Matrix.of fun a b => Γ a b ^ n) a b * c b) / n.factorial := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun b _ => ?_
    simp only [of_apply]
    ring
  rw [e]
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem posSemidef_gram {κ : Type*} [Fintype κ] (x : ι → κ → E) :
    (Matrix.of fun a b => ∑ k, RCLike.re ⟪x a k, x b k⟫_ℂ).PosSemidef := by
  refine posSemidef_of_quadratic (fun a b => ?_) fun c => ?_
  · simp only [of_apply]
    exact sum_congr rfl fun k _ => inner_re_symm _ _
  · have key : ∀ k, RCLike.re ⟪∑ a, (c a : ℂ) • x a k, ∑ b, (c b : ℂ) • x b k⟫_ℂ =
        ∑ a, ∑ b, c a * c b * RCLike.re ⟪x a k, x b k⟫_ℂ := by
      intro k
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_sum,
        Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
        mul_assoc, mul_sum]
      conv_lhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring
    have e : ∑ a, ∑ b, c a * (Matrix.of fun a b => ∑ k, RCLike.re ⟪x a k, x b k⟫_ℂ) a b * c b =
        ∑ k, RCLike.re ⟪∑ a, (c a : ℂ) • x a k, ∑ b, (c b : ℂ) • x b k⟫_ℂ := by
      calc _ = ∑ a, ∑ b, ∑ k, c a * c b * RCLike.re ⟪x a k, x b k⟫_ℂ := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            rw [of_apply, mul_sum, sum_mul]
            exact sum_congr rfl fun k _ => by ring
        _ = ∑ a, ∑ k, ∑ b, c a * c b * RCLike.re ⟪x a k, x b k⟫_ℂ :=
            sum_congr rfl fun a _ => sum_comm
        _ = ∑ k, ∑ a, ∑ b, c a * c b * RCLike.re ⟪x a k, x b k⟫_ℂ := sum_comm
        _ = _ := sum_congr rfl fun k _ => (key k).symm
    rw [e]
    exact sum_nonneg fun k _ => inner_self_nonneg

theorem posSemidef_exp_neg_sum_norm_sq {κ : Type*} [Fintype κ] (x : ι → κ → E) {t : ℝ}
    (ht : 0 ≤ t) :
    (Matrix.of fun a b => Real.exp (-(t * ∑ k, ‖x b k - x a k‖ ^ 2))).PosSemidef := by
  have hE := posSemidef_map_exp ((posSemidef_gram x).smul (show (0 : ℝ) ≤ 2 * t by linarith))
  have e1 : ∀ a b, ∑ k, ‖x b k - x a k‖ ^ 2 =
      ∑ k, ‖x a k‖ ^ 2 + ∑ k, ‖x b k‖ ^ 2 - 2 * ∑ k, RCLike.re ⟪x a k, x b k⟫_ℂ := by
    intro a b
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ)]
    ring
  refine posSemidef_of_quadratic (fun a b => ?_) fun c => ?_
  · have h : ∀ k, ‖x b k - x a k‖ ^ 2 = ‖x a k - x b k‖ ^ 2 := fun k => by rw [norm_sub_rev]
    simp only [of_apply, h]
  · have hq := quadratic_nonneg_of_posSemidef hE
      (fun a => c a * Real.exp (-(t * ∑ k, ‖x a k‖ ^ 2)))
    convert hq using 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [map_apply, Matrix.smul_apply, of_apply, smul_eq_mul, e1 a b]
    have h3 : Real.exp (-(t * (∑ k, ‖x a k‖ ^ 2 + ∑ k, ‖x b k‖ ^ 2 -
        2 * ∑ k, RCLike.re ⟪x a k, x b k⟫_ℂ))) = Real.exp (-(t * ∑ k, ‖x a k‖ ^ 2)) *
        Real.exp (-(t * ∑ k, ‖x b k‖ ^ 2)) *
        Real.exp (2 * t * ∑ k, RCLike.re ⟪x a k, x b k⟫_ℂ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h3]
    ring

end B0088
