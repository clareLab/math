module

public import B0207.Block.Model
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

theorem inner_toLTwo_left {f : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) (g : LTwo) :
    ⟪toLTwo f, g⟫ = ∫ z, f z * g z := by
  rw [toLTwo_of_memLp hf, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, Real.inner_apply]

theorem toLTwo_coeFn (g : LTwo) : toLTwo g = g := by
  rw [toLTwo_of_memLp (Lp.memLp g), Lp.toLp_coeFn]

theorem norm_toLTwo_abs {f : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖toLTwo |f|‖ = ‖toLTwo f‖ := by
  have h1 := inner_toLTwo hf.abs hf.abs
  have h2 := inner_toLTwo hf hf
  rw [real_inner_self_eq_norm_sq] at h1 h2
  have h3 : ∫ w, |f| w * |f| w = ∫ w, f w * f w := by
    congr 1
    funext w
    simp only [Pi.abs_apply, abs_mul_abs_self]
  rw [h3, ← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem abs_integral_mul_le_of_le {f g g' : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg' : MemLp g' 2 volume) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, |f z * g z| ≤ C * (|f z| * |g' z|)) :
    |∫ z, f z * g z| ≤ C * (‖toLTwo f‖ * ‖toLTwo g'‖) := by
  have hint : Integrable fun z => |f z| * |g' z| := by
    have := L2.integrable_inner (𝕜 := ℝ) (toLTwo |f|) (toLTwo |g'|)
    refine this.congr ?_
    rw [toLTwo_of_memLp hf.abs, toLTwo_of_memLp hg'.abs]
    filter_upwards [hf.abs.coeFn_toLp, hg'.abs.coeFn_toLp] with z h1 h2
    rw [h1, h2, Real.inner_apply]
    rfl
  calc |∫ z, f z * g z| ≤ ∫ z, |f z * g z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, C * (|f z| * |g' z|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hint.const_mul C) (Eventually.of_forall h)
    _ = C * ⟪toLTwo |f|, toLTwo |g'|⟫ := by
        rw [integral_const_mul, inner_toLTwo hf.abs hg'.abs]
        rfl
    _ ≤ C * (‖toLTwo f‖ * ‖toLTwo g'‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← norm_toLTwo_abs hf, ← norm_toLTwo_abs hg']
        exact real_inner_le_norm _ _

theorem lTwoNorm_mollifier : lTwoNorm mollifier = 1 := by
  rw [lTwoNorm, show (∫ w, mollifier w * mollifier w) = 1 by
    simpa only [sq] using integral_mollifier_sq, Real.sqrt_one]

def scaleFunctional (D : ℝ) (e : ℕ) (g : LTwo) (x : ℝ × ℝ × ℝ) : ℝ :=
  D⁻¹ * ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), g⟫

theorem abs_scaleFunctional_le {D : ℝ} (hD : 0 < D) (e : ℕ) (g : LTwo) (x : ℝ × ℝ × ℝ) :
    |scaleFunctional D e g x| ≤ D⁻¹ * ‖g‖ := by
  rw [scaleFunctional, abs_mul, abs_of_pos (inv_pos.mpr hD)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hD).le
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_toLTwo_scaledTranslate (by positivity) x isTestFunction_mollifier, lTwoNorm_mollifier,
    one_mul]

theorem abs_scaleFunctional_sub_le {D : ℝ} (hD : 0 < D) (e : ℕ) (g : LTwo)
    (x y : ℝ × ℝ × ℝ) :
    |scaleFunctional D e g y - scaleFunctional D e g x| ≤
      D⁻¹ * (horizontalEnergy mollifier * ‖g‖) * (heisenbergDist x y / 2 ^ e) := by
  rw [scaleFunctional, scaleFunctional, ← mul_sub, ← inner_sub_left, abs_mul,
    abs_of_pos (inv_pos.mpr hD), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hD).le
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := norm_toLTwo_scaledTranslate_sub_le (r := 2 ^ e) (by positivity)
    isTestFunction_mollifier x y
  calc _ ≤ horizontalEnergy mollifier / 2 ^ e * heisenbergDist x y * ‖g‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg g)
    _ = horizontalEnergy mollifier * ‖g‖ * (heisenbergDist x y / 2 ^ e) := by ring

theorem tendsto_heisenbergDist (x : ℝ × ℝ × ℝ) :
    Tendsto (fun z => heisenbergDist x z) (𝓝 x) (𝓝 0) := by
  have hc : Continuous fun z => 10 * homogeneousNorm (heisenbergMul (heisenbergInv x) z) := by
    unfold homogeneousNorm heisenbergMul heisenbergInv
    fun_prop
  have h0 : 10 * homogeneousNorm (heisenbergMul (heisenbergInv x) x) = 0 := by
    rw [heisenbergInv_mul]
    simp [homogeneousNorm]
  have ht := hc.tendsto x
  rw [h0] at ht
  exact squeeze_zero (fun z => heisenbergDist_nonneg x z)
    (fun z => heisenbergDist_le_homogeneousNorm x z) ht

theorem continuous_of_le_mul_heisenbergDist {f : ℝ × ℝ × ℝ → ℝ} {L : ℝ}
    (h : ∀ x y, |f y - f x| ≤ L * heisenbergDist x y) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_heisenbergDist x).const_mul L
  rw [mul_zero] at ht
  exact squeeze_zero (fun z => norm_nonneg _) (fun z => by
    rw [Real.norm_eq_abs]
    exact h x z) ht

theorem continuous_scaleFunctional {D : ℝ} (hD : 0 < D) (e : ℕ) (g : LTwo) :
    Continuous (scaleFunctional D e g) :=
  continuous_of_le_mul_heisenbergDist (L := D⁻¹ * (horizontalEnergy mollifier * ‖g‖) / 2 ^ e)
    fun x y => (abs_scaleFunctional_sub_le hD e g x y).trans_eq (by ring)

theorem abs_taylor_two_le {n : ℕ} {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₂ : ℝ}
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ Γ) v‖ ≤ γ₂) (y u : Fin n → ℝ) :
    |Γ (y + u) - Γ y - fderiv ℝ Γ y u| ≤ γ₂ * ‖u‖ ^ 2 := by
  have hd1 : Differentiable ℝ Γ := hΓ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ Γ) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hγ : 0 ≤ γ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Γ) 0)).trans (h₂ 0)
  have hlip : ∀ a b, ‖fderiv ℝ Γ b - fderiv ℝ Γ a‖ ≤ γ₂ * ‖b - a‖ := fun a b =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd2 x) (fun x _ => h₂ x)
      convex_univ (mem_univ a) (mem_univ b)
  set G : (Fin n → ℝ) → ℝ := fun v => Γ v - fderiv ℝ Γ y v
  have hG : ∀ v, HasFDerivAt G (fderiv ℝ Γ v - fderiv ℝ Γ y) v := fun v =>
    (hd1 v).hasFDerivAt.sub (fderiv ℝ Γ y).hasFDerivAt
  have hseg : ∀ v ∈ segment ℝ y (y + u), ‖fderiv ℝ Γ v - fderiv ℝ Γ y‖ ≤ γ₂ * ‖u‖ := by
    intro v hv
    refine (hlip y v).trans (mul_le_mul_of_nonneg_left ?_ hγ)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
    have : a • y + b • (y + u) - y = b • u := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have key := (convex_segment y (y + u)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ => (hG v).hasFDerivWithinAt) hseg (left_mem_segment ℝ y (y + u))
    (right_mem_segment ℝ y (y + u))
  simp only [G, map_add, add_sub_cancel_left, Real.norm_eq_abs] at key
  have e : Γ (y + u) - Γ y - fderiv ℝ Γ y u =
      Γ (y + u) - (fderiv ℝ Γ y y + fderiv ℝ Γ y u) - (Γ y - fderiv ℝ Γ y y) := by ring
  rw [e]
  calc _ ≤ γ₂ * ‖u‖ * ‖u‖ := key
    _ = γ₂ * ‖u‖ ^ 2 := by ring

theorem sum_Ico_two_pow_div_le (e N : ℕ) :
    ∑ e' ∈ Finset.Ico (e + 1) N, (2 : ℝ) ^ e / 2 ^ e' ≤ 1 := by
  have key : ∀ M : ℕ,
      ∑ e' ∈ Finset.Ico (e + 1) (e + 1 + M), (2 : ℝ) ^ e / 2 ^ e' = 1 - 1 / 2 ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, pow_add, pow_succ, pow_succ]
      field_simp
      ring
  rcases le_or_gt (e + 1) N with h | h
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [key M]
    have : (0 : ℝ) ≤ 1 / 2 ^ M := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    norm_num

theorem sum_range_two_pow_div_le (e' : ℕ) :
    ∑ e ∈ Finset.range e', (2 : ℝ) ^ e / 2 ^ e' ≤ 1 := by
  rw [← Finset.sum_div, div_le_one (by positivity)]
  have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) e'
  rw [h]
  have : (0 : ℝ) < 2 ^ e' := by positivity
  linarith [show ((2 : ℝ) ^ e' - 1) / (2 - 1) = 2 ^ e' - 1 by norm_num]

theorem sum_sum_two_pow_div_mul_le (σ : ℕ → ℝ) (N : ℕ) :
    ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N, (2 : ℝ) ^ e / 2 ^ e' * (σ e * σ e') ≤
      ∑ e ∈ Finset.range N, σ e ^ 2 := by
  have hterm : ∀ e e', (2 : ℝ) ^ e / 2 ^ e' * (σ e * σ e') ≤
      (2 : ℝ) ^ e / 2 ^ e' * (σ e ^ 2 / 2) + (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2) := by
    intro e e'
    have hw : (0 : ℝ) ≤ 2 ^ e / 2 ^ e' := by positivity
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    nlinarith [sq_nonneg (σ e - σ e')]
  have h1 : ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N,
      (2 : ℝ) ^ e / 2 ^ e' * (σ e ^ 2 / 2) ≤ ∑ e ∈ Finset.range N, σ e ^ 2 / 2 := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (sum_Ico_two_pow_div_le e N)
  have hswap : ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N,
      (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2) =
      ∑ e' ∈ Finset.range N, ∑ e ∈ Finset.range e', (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2) := by
    refine Finset.sum_comm' fun e e' => ?_
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have h2 : ∑ e' ∈ Finset.range N, ∑ e ∈ Finset.range e',
      (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2) ≤ ∑ e' ∈ Finset.range N, σ e' ^ 2 / 2 := by
    refine Finset.sum_le_sum fun e' _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (sum_range_two_pow_div_le e')
  calc _ ≤ ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N,
        ((2 : ℝ) ^ e / 2 ^ e' * (σ e ^ 2 / 2) + (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hterm e e'
    _ = ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N,
          (2 : ℝ) ^ e / 2 ^ e' * (σ e ^ 2 / 2) +
        ∑ e ∈ Finset.range N, ∑ e' ∈ Finset.Ico (e + 1) N,
          (2 : ℝ) ^ e / 2 ^ e' * (σ e' ^ 2 / 2) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ e ∈ Finset.range N, σ e ^ 2 / 2 + ∑ e' ∈ Finset.range N, σ e' ^ 2 / 2 := by
        rw [hswap]
        exact add_le_add h1 h2
    _ = ∑ e ∈ Finset.range N, σ e ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring

end

end B0207
