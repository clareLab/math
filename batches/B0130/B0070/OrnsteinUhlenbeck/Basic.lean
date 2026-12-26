module

public import B0070.Gaussian.Mehler
public import B0070.Statements.Main

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

def LinearGrowth (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable g ∧ ∃ C, ∀ x, |g x| ≤ C * (1 + ‖x‖)

theorem integrable_one_add_norm_pow (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ k)
      (γ[n]) := by
  simpa using integrable_mul_exp_norm (n := n) k 0

theorem integrable_prod_one_add_norm_pow (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k)
      ((γ[n]).prod (γ[n])) :=
  (integrable_one_add_norm_pow k).mul_prod (integrable_one_add_norm_pow k)

theorem LinearGrowth.integrable {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g) :
    Integrable g (γ[n]) := by
  obtain ⟨hm, C, hC⟩ := hg
  refine ((integrable_one_add_norm_pow 1).const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simpa using hC x

theorem LinearGrowth.integrable_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) :
    Integrable (fun x ↦ f x * g x) (γ[n]) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ((integrable_one_add_norm_pow 2).const_mul (C * D)).mono'
    (hfm.mul hgm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hC x
  have h2 := hD x
  have h3 : 0 ≤ |f x| := abs_nonneg _
  have h4 : 0 ≤ |g x| := abs_nonneg _
  calc |f x| * |g x| ≤ (C * (1 + ‖x‖)) * (D * (1 + ‖x‖)) := mul_le_mul h1 h2 h4 (h3.trans h1)
    _ = C * D * (1 + ‖x‖) ^ 2 := by ring

theorem linearGrowth_indicator {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    LinearGrowth (B.indicator 1) := by
  refine ⟨measurable_one.indicator hB, 1, fun x ↦ ?_⟩
  have : |B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ B <;> simp [hx]
  have := norm_nonneg x
  linarith

theorem linearGrowth_inner (v : EuclideanSpace ℝ (Fin n)) :
    LinearGrowth (fun x ↦ ⟪v, x⟫) := by
  refine ⟨by fun_prop, ‖v‖, fun x ↦ ?_⟩
  have := abs_real_inner_le_norm v x
  have := norm_nonneg v
  nlinarith

theorem linearGrowth_const (c : ℝ) : LinearGrowth (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  refine ⟨measurable_const, |c|, fun x ↦ ?_⟩
  have := norm_nonneg x
  have := abs_nonneg c
  nlinarith

theorem LinearGrowth.add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) : LinearGrowth (fun x ↦ f x + g x) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.add hgm, C + D, fun x ↦ ?_⟩
  have := abs_add_le (f x) (g x)
  linarith [hC x, hD x]

theorem LinearGrowth.const_mul {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g)
    (c : ℝ) : LinearGrowth (fun x ↦ c * g x) := by
  obtain ⟨hgm, C, hC⟩ := hg
  refine ⟨hgm.const_mul c, |c| * C, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

theorem LinearGrowth.sub {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) : LinearGrowth (fun x ↦ f x - g x) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

theorem LinearGrowth.comp_affine {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g)
    (a c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    LinearGrowth (fun y ↦ g (a • x + c • y)) := by
  obtain ⟨hgm, C, hC⟩ := hg
  refine ⟨hgm.comp (by fun_prop), |C| * (1 + |a| * ‖x‖ + |c|), fun y ↦ ?_⟩
  have h1 := hC (a • x + c • y)
  have h2 : ‖a • x + c • y‖ ≤ |a| * ‖x‖ + |c| * ‖y‖ := by
    calc ‖a • x + c • y‖ ≤ ‖a • x‖ + ‖c • y‖ := norm_add_le _ _
      _ = |a| * ‖x‖ + |c| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have ha := abs_nonneg a
  have hc := abs_nonneg c
  have hC' : C ≤ |C| := le_abs_self C
  have h3 : C * (1 + ‖a • x + c • y‖) ≤ |C| * (1 + |a| * ‖x‖ + |c| * ‖y‖) := by
    have : 0 ≤ 1 + ‖a • x + c • y‖ := by positivity
    calc C * (1 + ‖a • x + c • y‖) ≤ |C| * (1 + ‖a • x + c • y‖) := by gcongr
      _ ≤ |C| * (1 + |a| * ‖x‖ + |c| * ‖y‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have h4 : |C| * (1 + |a| * ‖x‖ + |c| * ‖y‖) ≤ |C| * (1 + |a| * ‖x‖ + |c|) * (1 + ‖y‖) := by
    have : 0 ≤ |C| := abs_nonneg C
    have : 1 + |a| * ‖x‖ + |c| * ‖y‖ ≤ (1 + |a| * ‖x‖ + |c|) * (1 + ‖y‖) := by
      nlinarith [mul_nonneg (mul_nonneg ha hx) hy]
    calc |C| * (1 + |a| * ‖x‖ + |c| * ‖y‖) ≤ |C| * ((1 + |a| * ‖x‖ + |c|) * (1 + ‖y‖)) := by
          gcongr
      _ = _ := by ring
  linarith

theorem measurable_ornsteinUhlenbeck {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g)
    (ρ : ℝ) : Measurable (ornsteinUhlenbeck ρ g) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) := (hg.comp (by fun_prop)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem ornsteinUhlenbeck_one (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ornsteinUhlenbeck 1 g = g := by
  ext x
  simp [ornsteinUhlenbeck]

theorem ornsteinUhlenbeck_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck 0 g x = ∫ y, g y ∂γ[n] := by
  simp [ornsteinUhlenbeck]

theorem ornsteinUhlenbeck_const (ρ c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun _ ↦ c) x = c := by
  simp [ornsteinUhlenbeck]

theorem integrable_comp_affine {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g)
    (a c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ g (a • x + c • y)) (γ[n]) :=
  (hg.comp_affine a c x).integrable

theorem ornsteinUhlenbeck_inner (ρ : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun y ↦ ⟪v, y⟫) x = ρ * ⟪v, x⟫ := by
  unfold ornsteinUhlenbeck
  simp_rw [inner_add_right, inner_smul_right]
  rw [integral_add (integrable_const _) ((integrable_inner_stdGaussian v).const_mul _),
    integral_const, integral_const_mul, integral_inner_stdGaussian]
  simp

theorem ornsteinUhlenbeck_add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun y ↦ f y + g y) x =
      ornsteinUhlenbeck ρ f x + ornsteinUhlenbeck ρ g x :=
  integral_add (integrable_comp_affine hf _ _ x) (integrable_comp_affine hg _ _ x)

theorem ornsteinUhlenbeck_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun y ↦ f y - g y) x =
      ornsteinUhlenbeck ρ f x - ornsteinUhlenbeck ρ g x :=
  integral_sub (integrable_comp_affine hf _ _ x) (integrable_comp_affine hg _ _ x)

theorem ornsteinUhlenbeck_const_mul (g : EuclideanSpace ℝ (Fin n) → ℝ) (ρ c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun y ↦ c * g y) x = c * ornsteinUhlenbeck ρ g x :=
  integral_const_mul c _

theorem ornsteinUhlenbeck_nonneg {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ornsteinUhlenbeck ρ g x :=
  integral_nonneg fun _ ↦ hg _

theorem ornsteinUhlenbeck_mono {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) (hfg : ∀ x, f x ≤ g x) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ f x ≤ ornsteinUhlenbeck ρ g x :=
  integral_mono (integrable_comp_affine hf _ _ x) (integrable_comp_affine hg _ _ x)
    fun _ ↦ hfg _

theorem ornsteinUhlenbeck_indicator_mem_Icc {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (B.indicator 1) x ∈ Icc 0 1 := by
  have h1 : ∀ y, (0 : ℝ) ≤ B.indicator 1 y := fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
  have h2 : ∀ y, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ B <;> simp [hy]
  refine ⟨ornsteinUhlenbeck_nonneg h1 ρ x, ?_⟩
  have := ornsteinUhlenbeck_mono (linearGrowth_indicator hB) (linearGrowth_const 1) h2 ρ x
  rwa [ornsteinUhlenbeck_const] at this

theorem linearGrowth_ornsteinUhlenbeck {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LinearGrowth g) {ρ : ℝ} (hρ : |ρ| ≤ 1) : LinearGrowth (ornsteinUhlenbeck ρ g) := by
  refine ⟨measurable_ornsteinUhlenbeck hg.1 ρ, ?_⟩
  obtain ⟨hgm, C, hC⟩ := hg
  set M := ∫ y, ‖y‖ ∂γ[n]
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hc : √(1 - ρ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ρ]
  have hc0 : 0 ≤ √(1 - ρ ^ 2) := Real.sqrt_nonneg _
  have hnorm : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (γ[n]) := IsGaussian.integrable_id.norm
  refine ⟨|C| * (1 + M), fun x ↦ ?_⟩
  have hb : ∀ y, |g (ρ • x + √(1 - ρ ^ 2) • y)| ≤ |C| * (1 + ‖x‖ + ‖y‖) := by
    intro y
    have h1 := hC (ρ • x + √(1 - ρ ^ 2) • y)
    have h2 : ‖ρ • x + √(1 - ρ ^ 2) • y‖ ≤ ‖x‖ + ‖y‖ := by
      calc ‖ρ • x + √(1 - ρ ^ 2) • y‖ ≤ ‖ρ • x‖ + ‖√(1 - ρ ^ 2) • y‖ := norm_add_le _ _
        _ = |ρ| * ‖x‖ + √(1 - ρ ^ 2) * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0]
        _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
        _ = ‖x‖ + ‖y‖ := by ring
    have : 0 ≤ 1 + ‖ρ • x + √(1 - ρ ^ 2) • y‖ := by positivity
    calc |g (ρ • x + √(1 - ρ ^ 2) • y)| ≤ |C| * (1 + ‖ρ • x + √(1 - ρ ^ 2) • y‖) :=
          h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) this)
      _ ≤ |C| * (1 + ‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  calc |ornsteinUhlenbeck ρ g x| ≤ ∫ y, |g (ρ • x + √(1 - ρ ^ 2) • y)|
        ∂γ[n] := abs_integral_le_integral_abs
    _ ≤ ∫ y, |C| * (1 + ‖x‖ + ‖y‖) ∂γ[n] := by
        refine integral_mono ?_ ?_ hb
        · exact (integrable_comp_affine ⟨hgm, C, hC⟩ _ _ x).abs
        · exact (((integrable_const _).add hnorm).const_mul _)
    _ = |C| * (1 + ‖x‖ + M) := by
        rw [integral_const_mul, integral_add (integrable_const _) hnorm, integral_const]
        simp [M]
    _ ≤ |C| * (1 + M) * (1 + ‖x‖) := by
        have := abs_nonneg C
        have := norm_nonneg x
        nlinarith [mul_nonneg this hM]

theorem ornsteinUhlenbeck_congr_ae {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[γ[n]] g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ f x = ornsteinUhlenbeck ρ g x := by
  unfold ornsteinUhlenbeck
  rw [integral_comp_eq_integral_mul_mehlerKernel hρ, integral_comp_eq_integral_mul_mehlerKernel hρ]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

end B0070
