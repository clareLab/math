module

public import B0070.OrnsteinUhlenbeck.HalfSpace

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integral_sub_mul_ornsteinUhlenbeck_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, (f x - g x) * ornsteinUhlenbeck ρ (fun y ↦ f y - g y) x
        ∂γ[n] =
      ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ[n] -
        2 * ∫ x, g x * ornsteinUhlenbeck ρ f x ∂γ[n] +
        ∫ x, g x * ornsteinUhlenbeck ρ g x ∂γ[n] := by
  have ha : |ρ| ≤ 1 := abs_le.2 hρ
  have hTf := linearGrowth_ornsteinUhlenbeck hf ha
  have hTg := linearGrowth_ornsteinUhlenbeck hg ha
  have i1 := hf.integrable_mul hTf
  have i2 := hg.integrable_mul hTf
  have i3 := hg.integrable_mul hTg
  have i4 := hf.integrable_mul hTg
  simp_rw [ornsteinUhlenbeck_sub hf hg]
  calc ∫ x, (f x - g x) * (ornsteinUhlenbeck ρ f x - ornsteinUhlenbeck ρ g x)
        ∂γ[n] =
      ∫ x, ((f x * ornsteinUhlenbeck ρ f x - 2 * (g x * ornsteinUhlenbeck ρ f x)) +
        g x * ornsteinUhlenbeck ρ g x) +
          (g x * ornsteinUhlenbeck ρ f x - f x * ornsteinUhlenbeck ρ g x)
        ∂γ[n] := by
        congr 1
        funext x
        ring
    _ = _ := by
        have j1 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x -
            2 * (g x * ornsteinUhlenbeck ρ f x)) (γ[n]) :=
          i1.sub (i2.const_mul 2)
        have j2 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x -
            2 * (g x * ornsteinUhlenbeck ρ f x) + g x * ornsteinUhlenbeck ρ g x)
            (γ[n]) := j1.add i3
        have j3 : Integrable (fun x ↦ g x * ornsteinUhlenbeck ρ f x -
            f x * ornsteinUhlenbeck ρ g x) (γ[n]) := i2.sub i4
        rw [integral_add j2 j3, integral_add j1 i3, integral_sub i1 (i2.const_mul 2),
          integral_sub i2 i4, integral_const_mul, integral_mul_ornsteinUhlenbeck_comm hf hg hρ]
        ring

theorem integral_add_mul_ornsteinUhlenbeck_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, (f x + g x) * ornsteinUhlenbeck ρ (fun y ↦ f y + g y) x
        ∂γ[n] =
      ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ[n] +
        2 * ∫ x, g x * ornsteinUhlenbeck ρ f x ∂γ[n] +
        ∫ x, g x * ornsteinUhlenbeck ρ g x ∂γ[n] := by
  have ha : |ρ| ≤ 1 := abs_le.2 hρ
  have hTf := linearGrowth_ornsteinUhlenbeck hf ha
  have hTg := linearGrowth_ornsteinUhlenbeck hg ha
  have i1 := hf.integrable_mul hTf
  have i2 := hg.integrable_mul hTf
  have i3 := hg.integrable_mul hTg
  have i4 := hf.integrable_mul hTg
  simp_rw [ornsteinUhlenbeck_add hf hg]
  calc ∫ x, (f x + g x) * (ornsteinUhlenbeck ρ f x + ornsteinUhlenbeck ρ g x)
        ∂γ[n] =
      ∫ x, ((f x * ornsteinUhlenbeck ρ f x + 2 * (g x * ornsteinUhlenbeck ρ f x)) +
        g x * ornsteinUhlenbeck ρ g x) +
          (f x * ornsteinUhlenbeck ρ g x - g x * ornsteinUhlenbeck ρ f x)
        ∂γ[n] := by
        congr 1
        funext x
        ring
    _ = _ := by
        have j1 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x +
            2 * (g x * ornsteinUhlenbeck ρ f x)) (γ[n]) :=
          i1.add (i2.const_mul 2)
        have j2 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ f x +
            2 * (g x * ornsteinUhlenbeck ρ f x) + g x * ornsteinUhlenbeck ρ g x)
            (γ[n]) := j1.add i3
        have j3 : Integrable (fun x ↦ f x * ornsteinUhlenbeck ρ g x -
            g x * ornsteinUhlenbeck ρ f x) (γ[n]) := i4.sub i2
        rw [integral_add j2 j3, integral_add j1 i3, integral_add i1 (i2.const_mul 2),
          integral_sub i4 i2, integral_const_mul, integral_mul_ornsteinUhlenbeck_comm hf hg hρ]
        ring

theorem integral_add_mul_ornsteinUhlenbeck_add_le {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∫ x, (f x + g x) * ornsteinUhlenbeck ρ (fun y ↦ f y + g y) x
        ∂γ[n] ≤
      2 * ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ[n] +
        2 * ∫ x, g x * ornsteinUhlenbeck ρ g x ∂γ[n] := by
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have h1 := integral_add_mul_ornsteinUhlenbeck_add hf hg hρ'
  have h2 := integral_sub_mul_ornsteinUhlenbeck_sub hf hg hρ'
  have h3 := integral_mul_ornsteinUhlenbeck_nonneg (hf.sub hg) hρ
  rw [h2] at h3
  rw [h1]
  linarith

theorem noiseStability_sub_noiseStability {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    noiseStability ρ C - noiseStability ρ B =
      2 * ∫ x, (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x
          ∂γ[n] -
        ∫ x, (C.indicator 1 x - B.indicator 1 x) *
          ornsteinUhlenbeck ρ (fun y ↦ C.indicator 1 y - B.indicator 1 y) x
          ∂γ[n] := by
  have hf := (linearGrowth_indicator hC).sub (linearGrowth_indicator hB)
  have e := integral_sub_mul_ornsteinUhlenbeck_sub (linearGrowth_indicator hC) hf hρ
  have hfun : (fun y ↦ C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y -
      (C.indicator 1 y - B.indicator 1 y)) = B.indicator 1 := by
    funext y
    ring
  rw [hfun] at e
  have e2 : ∫ x, (C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      (C.indicator 1 x - B.indicator 1 x)) * ornsteinUhlenbeck ρ (B.indicator 1) x
        ∂γ[n] = noiseStability ρ B := by
    unfold noiseStability
    congr 1
    funext x
    ring
  rw [e2] at e
  unfold noiseStability at e ⊢
  linarith

theorem indicator_compl_eq_one_sub (B : Set (EuclideanSpace ℝ (Fin n))) :
    Bᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) = fun y ↦ 1 - B.indicator 1 y := by
  funext y
  by_cases hy : y ∈ B <;> simp [hy]

theorem noiseStability_compl {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    noiseStability ρ Bᶜ =
      1 - 2 * (γ[n]).real B + noiseStability ρ B := by
  unfold noiseStability
  rw [indicator_compl_eq_one_sub,
    integral_sub_mul_ornsteinUhlenbeck_sub (linearGrowth_const 1) (linearGrowth_indicator hB) hρ]
  simp only [ornsteinUhlenbeck_const, mul_one]
  rw [integral_const, integral_indicator_one hB]
  simp

theorem noiseStability_congr_ae {B C : Set (EuclideanSpace ℝ (Fin n))}
    (h : B =ᵐ[γ[n]] C) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ B = noiseStability ρ C := by
  have hi : B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[γ[n]] C.indicator 1 :=
    indicator_ae_eq_of_ae_eq_set h
  unfold noiseStability
  refine integral_congr_ae ?_
  filter_upwards [hi] with x hx
  rw [hx, ornsteinUhlenbeck_congr_ae hρ hi]

theorem noiseStability_le_measureReal {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    noiseStability ρ B ≤ (γ[n]).real B := by
  unfold noiseStability
  rw [← integral_indicator_one hB]
  refine integral_mono ((linearGrowth_indicator hB).integrable_mul
    (linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hB) (abs_le.2 hρ)))
    (linearGrowth_indicator hB).integrable fun x ↦ ?_
  have h := ornsteinUhlenbeck_indicator_mem_Icc hB ρ x
  by_cases hx : x ∈ B <;> simp [hx, h.2]

end B0070
