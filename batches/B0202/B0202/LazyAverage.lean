module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

namespace B0202

noncomputable section

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Powers

variable (T : Module.End ℂ E)

theorem pow_apply_comm (k : ℕ) (x : E) : (T ^ k) (T x) = T ((T ^ k) x) :=
  LinearMap.congr_fun (pow_mul_comm' T k) x

theorem inner_pow_apply (hT : ∀ x y, ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ) (k : ℕ) (x y : E) :
    ⟪x, (T ^ k) y⟫_ℂ = ⟪(T ^ k) x, y⟫_ℂ := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, hT, ← mul_apply_eq_comp, ← pow_succ', pow_succ]

theorem re_inner_self_nonneg (x : E) : 0 ≤ (⟪x, x⟫_ℂ).re := by
  have h := inner_self_nonneg (𝕜 := ℂ) (x := x)
  simpa using h

theorem re_inner_self (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa using h

theorem re_inner_pow_nonneg (hT : ∀ x y, ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ)
    (hp : ∀ y, 0 ≤ (⟪y, T y⟫_ℂ).re) (k : ℕ) (x : E) : 0 ≤ (⟪x, (T ^ k) x⟫_ℂ).re := by
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [two_mul, pow_add, mul_apply_eq_comp, inner_pow_apply T hT]
    exact re_inner_self_nonneg _
  · rw [pow_succ, two_mul, pow_add, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_pow_apply T hT, pow_apply_comm]
    exact hp _

theorem mul_re_inner_sub_pow_le (hT : ∀ x y, ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ)
    (hp : ∀ y, 0 ≤ (⟪y, T y⟫_ℂ).re) (x : E) (m : ℕ) :
    (2 * m + 1) * (⟪(T ^ m) x, (T ^ m) x - T ((T ^ m) x)⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  let a (k : ℕ) := (⟪x, (T ^ k) x⟫_ℂ).re
  let δ (k : ℕ) := (⟪x, (T ^ k) (x - T x)⟫_ℂ).re
  have hδ (k : ℕ) : δ k = a k - a (k + 1) := by
    simp only [δ, a, map_sub, inner_sub_right, Complex.sub_re]
    rw [pow_succ, mul_apply_eq_comp]
  have hd (k : ℕ) : δ (k + 1) ≤ δ k := by
    have h : δ k - δ (k + 1) = (⟪x - T x, (T ^ k) (x - T x)⟫_ℂ).re := by
      simp only [δ]
      rw [pow_succ', mul_apply_eq_comp, ← Complex.sub_re, ← inner_sub_right,
        inner_sub_right, hT x ((T ^ k) (x - T x)), ← inner_sub_left]
    linarith [re_inner_pow_nonneg T hT hp k (x - T x)]
  have ha : Antitone δ := antitone_nat_of_succ_le hd
  have hs : ∑ k ∈ Finset.range (2 * m + 1), δ k = a 0 - a (2 * m + 1) := by
    simp only [hδ]
    exact Finset.sum_range_sub' a _
  have hl : ∑ k ∈ Finset.range (2 * m + 1), δ (2 * m) ≤
      ∑ k ∈ Finset.range (2 * m + 1), δ k :=
    Finset.sum_le_sum fun k hk => ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h0 : a 0 = ‖x‖ ^ 2 := by simp only [a, pow_zero, one_apply_eq_self, re_inner_self]
  have hm : δ (2 * m) = (⟪(T ^ m) x, (T ^ m) x - T ((T ^ m) x)⟫_ℂ).re := by
    simp only [δ]
    rw [two_mul, pow_add, mul_apply_eq_comp, inner_pow_apply T hT, map_sub, pow_apply_comm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs, hm] at hl
  have hK := re_inner_pow_nonneg T hT hp (2 * m + 1) x
  push_cast at hl
  linarith

theorem re_inner_sub_pow_le_of_fixed (hT : ∀ x y, ⟪x, T y⟫_ℂ = ⟪T x, y⟫_ℂ)
    (hp : ∀ y, 0 ≤ (⟪y, T y⟫_ℂ).re) {y : E} (hy : T y = y) (x : E) (m : ℕ) :
    (⟪x, x - (T ^ m) x⟫_ℂ).re ≤ ‖x - y‖ ^ 2 := by
  have hm : (T ^ m) y = y := by
    rw [pow_apply_eq_iterate]
    exact Function.iterate_fixed hy m
  have he : x - (T ^ m) x = (x - y) - (T ^ m) (x - y) := by
    rw [map_sub, hm]
    abel
  have hz : ⟪y, (x - y) - (T ^ m) (x - y)⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_pow_apply T hT, hm, sub_self]
  have hx (z : E) : ⟪x, z⟫_ℂ = ⟪x - y, z⟫_ℂ + ⟪y, z⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  rw [he, hx, hz, add_zero, inner_sub_right, Complex.sub_re, re_inner_self]
  linarith [re_inner_pow_nonneg T hT hp m (x - y)]

theorem norm_pow_apply_le (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (k : ℕ) (x : E) : ‖(T ^ k) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hT _).trans ih

theorem norm_sub_pow_apply_le (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (m : ℕ) (y : E) :
    ‖y - (T ^ m) y‖ ≤ m * ‖y - T y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : y - (T ^ (m + 1)) y = (y - (T ^ m) y) + (T ^ m) (y - T y) := by
      rw [map_sub, pow_succ, mul_apply_eq_comp]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith [norm_pow_apply_le T hT m (y - T y)]

end Powers

variable {ι : Type*} [Fintype ι] (V : ι → E ≃ₗᵢ[ℂ] E)

def lazyAverage : Module.End ℂ E :=
  ((2⁻¹ : ℝ) : ℂ) • LinearMap.id + (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ j, ((V j).toLinearEquiv.toLinearMap + (V j).symm.toLinearEquiv.toLinearMap)

def lazyEnergy (x : E) : ℝ :=
  (∑ j, ‖V j x - x‖ ^ 2) / (4 * Fintype.card ι)

theorem lazyAverage_apply (x : E) :
    lazyAverage V x = ((2⁻¹ : ℝ) : ℂ) • x +
      (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, (V j x + (V j).symm x) := by
  simp only [lazyAverage, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]

theorem lazyEnergy_nonneg (x : E) : 0 ≤ lazyEnergy V x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem inner_lazyAverage (x y : E) :
    ⟪x, lazyAverage V y⟫_ℂ = ⟪lazyAverage V x, y⟫_ℂ := by
  simp only [lazyAverage_apply, inner_add_right, inner_add_left, inner_smul_right,
    inner_smul_left, inner_sum, sum_inner, Complex.conj_ofReal]
  congr 2
  refine Fintype.sum_congr _ _ fun j => ?_
  have h : ⟪x, V j y⟫_ℂ = ⟪(V j).symm x, y⟫_ℂ := by
    simpa using (LinearIsometryEquiv.inner_map_eq_flip (V j).symm x y).symm
  rw [h, ← LinearIsometryEquiv.inner_map_eq_flip, add_comm]

theorem re_inner_lazyAverage (x : E) :
    (⟪x, lazyAverage V x⟫_ℂ).re = 2⁻¹ * ‖x‖ ^ 2 +
      (2 * Fintype.card ι : ℝ)⁻¹ * ∑ j, (⟪V j x, x⟫_ℂ).re := by
  have h (j : ι) : (⟪x, V j x + (V j).symm x⟫_ℂ).re = 2 * (⟪V j x, x⟫_ℂ).re := by
    rw [inner_add_right, ← LinearIsometryEquiv.inner_map_eq_flip, Complex.add_re]
    have hs := inner_re_symm (𝕜 := ℂ) x (V j x)
    simp only [RCLike.re_to_complex] at hs
    rw [hs]
    ring
  rw [lazyAverage_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_sum,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, re_inner_self]
  simp only [h]
  rw [← Finset.mul_sum]
  ring

theorem re_inner_lazyAverage_nonneg [Nonempty ι] (x : E) :
    0 ≤ (⟪x, lazyAverage V x⟫_ℂ).re := by
  rw [re_inner_lazyAverage]
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb (j : ι) : -‖x‖ ^ 2 ≤ (⟪V j x, x⟫_ℂ).re := by
    have h := re_inner_le_norm (𝕜 := ℂ) (-(V j x)) x
    simp only [RCLike.re_to_complex, inner_neg_left, Complex.neg_re, norm_neg,
      LinearIsometryEquiv.norm_map] at h
    nlinarith
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hb j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hi : (2 * Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * -‖x‖ ^ 2) = -(2⁻¹ * ‖x‖ ^ 2) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ) ≤ ((2 * Fintype.card ι : ℝ))⁻¹)]

theorem re_inner_sub_lazyAverage [Nonempty ι] (x : E) :
    (⟪x, x - lazyAverage V x⟫_ℂ).re = lazyEnergy V x := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h (j : ι) : ‖V j x - x‖ ^ 2 = 2 * ‖x‖ ^ 2 - 2 * (⟪V j x, x⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, RCLike.re_to_complex]
    ring
  rw [inner_sub_right, Complex.sub_re, re_inner_self, re_inner_lazyAverage, lazyEnergy]
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

theorem norm_lazyAverage_le [Nonempty ι] (x : E) : ‖lazyAverage V x‖ ≤ ‖x‖ := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [lazyAverage_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (by norm_num), Real.norm_of_nonneg (by positivity)]
  have hs : ‖∑ j, (V j x + (V j).symm x)‖ ≤ 2 * Fintype.card ι * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hj (j : ι) : ‖V j x + (V j).symm x‖ ≤ 2 * ‖x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      linarith
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hi : (4 * Fintype.card ι : ℝ)⁻¹ * (2 * Fintype.card ι * ‖x‖) = 2⁻¹ * ‖x‖ := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ) ≤ ((4 * Fintype.card ι : ℝ))⁻¹)]

theorem self_eq_lazyAverage_sum [Nonempty ι] (x : E) :
    x = ((2⁻¹ : ℝ) : ℂ) • x + (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • ∑ _j : ι, (x + x) := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← two_smul ℂ x, smul_smul, ← add_smul]
  conv_lhs => rw [← one_smul ℂ x]
  congr 1
  push_cast
  field_simp
  ring

theorem norm_sub_lazyAverage_le [Nonempty ι] (x : E) :
    ‖x - lazyAverage V x‖ ≤ (2 * Fintype.card ι : ℝ)⁻¹ * ∑ j, ‖V j x - x‖ := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : x - lazyAverage V x = (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ j, ((x - V j x) + (x - (V j).symm x)) := by
    conv_lhs => enter [1]; rw [self_eq_lazyAverage_sum (ι := ι) x]
    rw [lazyAverage_apply, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Fintype.sum_congr _ _ fun j => ?_
    abel
  rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hj (j : ι) : ‖(x - V j x) + (x - (V j).symm x)‖ ≤ 2 * ‖V j x - x‖ := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖x - (V j).symm x‖ = ‖V j x - x‖ := by
      rw [← LinearIsometryEquiv.norm_map (V j), map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, norm_sub_rev]
    linarith
  have hs := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j)
  rw [← Finset.mul_sum] at hs
  have hi : (4 * Fintype.card ι : ℝ)⁻¹ * (2 * ∑ j, ‖V j x - x‖) =
      (2 * Fintype.card ι : ℝ)⁻¹ * ∑ j, ‖V j x - x‖ := by
    field_simp
    ring
  rw [← hi]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem lazyAverage_fixed [Nonempty ι] {y : E} (hy : ∀ j, V j y = y) : lazyAverage V y = y := by
  have hy' (j : ι) : (V j).symm y = y := by
    conv_lhs => rw [← hy j]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  rw [lazyAverage_apply]
  simp only [hy, hy']
  exact (self_eq_lazyAverage_sum (ι := ι) y).symm

end

end B0202
