module

public import B0070.OrnsteinUhlenbeck.SpectralGap
public import B0070.OrnsteinUhlenbeck.Bilinear
public import B0070.Robust.Deficit

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

variable {n : ℕ}

theorem integral_inner_mul_indicator_sub_const {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ * (A.indicator 1 x - c) ∂γ[n] = ⟪v, ∫ x in A, x ∂γ[n]⟫ := by
  simp_rw [mul_sub]
  rw [integral_sub ((linearGrowth_inner v).integrable_mul (linearGrowth_indicator hA))
    ((linearGrowth_inner v).integrable_mul (linearGrowth_const c)),
    integral_inner_mul_indicator hA, integral_mul_const, integral_inner_stdGaussian, zero_mul,
    sub_zero]

theorem noiseStability_mem_Icc {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (γ[n]).real A ^ 2 + r * ‖∫ x in A, x ∂γ[n]‖ ^ 2 ≤ noiseStability r A ∧
      noiseStability r A ≤ (γ[n]).real A ^ 2 + r * ‖∫ x in A, x ∂γ[n]‖ ^ 2 +
        r ^ 2 * ((γ[n]).real A - (γ[n]).real A ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2) := by
  set a := (γ[n]).real A
  set m := ∫ x in A, x ∂γ[n]
  have hr : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hra : |r| ≤ 1 := abs_le.2 hr
  have hF := linearGrowth_indicator hA
  have hG : LinearGrowth (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) := linearGrowth_const a
  have hl : LinearGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪m, x⟫) := linearGrowth_inner m
  have hA1 : ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ∂γ[n] = a :=
    integral_indicator_one hA
  have hmm : ⟪m, m⟫ = ‖m‖ ^ 2 := real_inner_self_eq_norm_sq m
  have hS : noiseStability r A = a ^ 2 + ∫ x, (A.indicator 1 x - a) *
      ornsteinUhlenbeck r (fun y ↦ A.indicator 1 y - a) x ∂γ[n] := by
    have e := integral_sub_mul_ornsteinUhlenbeck_sub hF hG hr
    have e1 : ∫ x, a * ornsteinUhlenbeck r (A.indicator 1) x ∂γ[n] = a * a := by
      have := integral_mul_ornsteinUhlenbeck_comm hG hF hr
      beta_reduce at this
      rw [this]
      simp only [ornsteinUhlenbeck_const]
      rw [integral_mul_const, hA1]
    have e2 : ∫ x, a * ornsteinUhlenbeck r (fun _ ↦ a) x ∂γ[n] = a * a := by
      simp [ornsteinUhlenbeck_const]
    beta_reduce at e
    rw [e1, e2] at e
    rw [e]
    unfold noiseStability
    ring
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.indicator 1 x - a with hfdef
  have hf : LinearGrowth f := hF.sub hG
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - ⟪m, x⟫ with hhdef
  have hh : LinearGrowth h := hf.sub hl
  have hT : ∀ x, ornsteinUhlenbeck r f x = ornsteinUhlenbeck r h x + r * ⟪m, x⟫ := by
    intro x
    have hfe : f = fun y ↦ h y + ⟪m, y⟫ := by
      funext y
      simp only [hhdef]
      ring
    rw [hfe, ornsteinUhlenbeck_add hh hl, ornsteinUhlenbeck_inner]
  have hsplit : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, LinearGrowth g →
      ∫ x, g x * ornsteinUhlenbeck r f x ∂γ[n] =
        ∫ x, g x * ornsteinUhlenbeck r h x ∂γ[n] + r * ∫ x, ⟪m, x⟫ * g x ∂γ[n] := by
    intro g hg
    simp_rw [hT, mul_add]
    rw [integral_add (hg.integrable_mul (linearGrowth_ornsteinUhlenbeck hh hra))
      (hg.integrable_mul (hl.const_mul r)), ← integral_const_mul]
    congr 1
    congr 1
    funext x
    ring
  have hlf : ∫ x, ⟪m, x⟫ * f x ∂γ[n] = ‖m‖ ^ 2 := by
    rw [← hmm]
    exact integral_inner_mul_indicator_sub_const hA a m
  have hvh : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0 := by
    intro v
    simp only [hhdef, mul_sub]
    rw [integral_sub ((linearGrowth_inner v).integrable_mul hf)
      ((linearGrowth_inner v).integrable_mul hl), integral_inner_mul_inner_stdGaussian]
    simp only [hfdef]
    rw [integral_inner_mul_indicator_sub_const hA a v, sub_self]
  have hh0 : ∫ x, h x ∂γ[n] = 0 := by
    simp only [hhdef, hfdef]
    rw [integral_sub hf.integrable hl.integrable, integral_sub hF.integrable hG.integrable,
      hA1, integral_inner_stdGaussian]
    simp
  have hff : ∫ x, f x * ornsteinUhlenbeck r f x ∂γ[n] =
      ∫ x, h x * ornsteinUhlenbeck r h x ∂γ[n] + r * ‖m‖ ^ 2 := by
    rw [hsplit f hf, hlf, integral_mul_ornsteinUhlenbeck_comm hf hh hr, hsplit h hh, hvh m]
    ring
  have hfsq : ∫ x, f x * f x ∂γ[n] = a - a ^ 2 := by
    have hp : ∀ x, f x * f x = A.indicator 1 x * (1 - 2 * a) + a ^ 2 := by
      intro x
      simp only [hfdef]
      by_cases hx : x ∈ A <;> simp [hx] <;> ring
    simp_rw [hp]
    rw [integral_add (hF.integrable.mul_const _) (integrable_const _), integral_mul_const, hA1]
    simp
    ring
  have hhsq : ∫ x, h x ^ 2 ∂γ[n] = a - a ^ 2 - ‖m‖ ^ 2 := by
    have hp : ∀ x, h x ^ 2 = f x * f x - ⟪m, x⟫ * f x - ⟪m, x⟫ * h x := by
      intro x
      simp only [hhdef]
      ring
    simp_rw [hp]
    have i1 : Integrable (fun x ↦ f x * f x - ⟪m, x⟫ * f x) (γ[n]) :=
      (hf.integrable_mul hf).sub (hl.integrable_mul hf)
    rw [integral_sub i1 (hl.integrable_mul hh),
      integral_sub (hf.integrable_mul hf) (hl.integrable_mul hf), hfsq, hlf, hvh m]
    ring
  have hlo := integral_mul_ornsteinUhlenbeck_nonneg hh ⟨hr0, hr1⟩
  have hup := integral_mul_ornsteinUhlenbeck_le_of_orthogonal hh hh0 hvh ⟨hr0, hr1⟩
  rw [hhsq] at hup
  have hS' : noiseStability r A = a ^ 2 + ∫ x, f x * ornsteinUhlenbeck r f x ∂γ[n] := hS
  rw [hS', hff]
  constructor <;> linarith

theorem abs_deficit_sub_le {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |(noiseStability r (halfSpace u b) - noiseStability r A) -
        r * (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2)| ≤
      r ^ 2 * ((γ[n]).real A - (γ[n]).real A ^ 2) := by
  have hH := noiseStability_mem_Icc (measurableSet_halfSpace u b) hr0 hr1
  have hA' := noiseStability_mem_Icc hA hr0 hr1
  rw [hb] at hH
  have e1 := mul_nonneg (sq_nonneg r) (sq_nonneg ‖∫ x in halfSpace u b, x ∂γ[n]‖)
  have e2 := mul_nonneg (sq_nonneg r) (sq_nonneg ‖∫ x in A, x ∂γ[n]‖)
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2, hA'.1, hA'.2]

theorem tendsto_deficit_div {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) :
    Tendsto (fun r ↦ (noiseStability r (halfSpace u b) - noiseStability r A) / r) (𝓝[>] 0)
      (𝓝 (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2)) := by
  set ε := ‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2
  set C := (γ[n]).real A - (γ[n]).real A ^ 2
  have hlo : Tendsto (fun r : ℝ ↦ ε - r * C) (𝓝[>] 0) (𝓝 ε) := by
    have : Tendsto (fun r : ℝ ↦ ε - r * C) (𝓝 0) (𝓝 (ε - 0 * C)) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun r : ℝ ↦ ε + r * C) (𝓝[>] 0) (𝓝 ε) := by
    have : Tendsto (fun r : ℝ ↦ ε + r * C) (𝓝 0) (𝓝 (ε + 0 * C)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with r hr
    have h := abs_le.1 (abs_deficit_sub_le hA hb hr.1.le hr.2.le)
    rw [le_div_iff₀ hr.1]
    nlinarith [h.1]
  · filter_upwards [hev] with r hr
    have h := abs_le.1 (abs_deficit_sub_le hA hb hr.1.le hr.2.le)
    rw [div_le_iff₀ hr.1]
    nlinarith [h.2]

theorem noiseStability_sub_le_two_mul {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    noiseStability ρ C - noiseStability ρ B ≤ 2 * (γ[n]).real (B ∆ C) := by
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  rw [noiseStability_sub_noiseStability hB hC hρ]
  have hf := (linearGrowth_indicator hC).sub (linearGrowth_indicator hB)
  have h2 := integral_mul_ornsteinUhlenbeck_nonneg hf ⟨hρ0, hρ1⟩
  beta_reduce at h2
  have h1 : ∫ x, (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x
      ∂γ[n] ≤ (γ[n]).real (B ∆ C) := by
    rw [← integral_indicator_one (hB.symmDiff hC)]
    refine integral_mono (hf.integrable_mul (linearGrowth_ornsteinUhlenbeck
      (linearGrowth_indicator hC) (abs_le.2 hρ))) (linearGrowth_indicator
        (hB.symmDiff hC)).integrable fun x ↦ ?_
    have hT := ornsteinUhlenbeck_indicator_mem_Icc hC ρ x
    rw [← abs_indicator_sub_indicator]
    calc (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x
        ≤ |C.indicator 1 x - B.indicator 1 x| * ornsteinUhlenbeck ρ (C.indicator 1) x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hT.1
      _ ≤ |C.indicator 1 x - B.indicator 1 x| * 1 :=
          mul_le_mul_of_nonneg_left hT.2 (abs_nonneg _)
      _ = _ := mul_one _
  linarith

end B0130
