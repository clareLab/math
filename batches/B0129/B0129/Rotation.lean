module

public import B0129.Sheppard

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped RealInnerProductSpace
open B0070

variable {n : ℕ}

theorem integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hb x)

theorem map_prod_rotation_stdGaussian (θ : ℝ) :
    ((γ[n]).prod (γ[n])).map
      (fun p ↦ (cos θ • p.1 + sin θ • p.2, -sin θ • p.1 + cos θ • p.2)) =
      (γ[n]).prod (γ[n]) :=
  IsGaussian.map_rotation_eq_self (by simp only [id_eq]; exact integral_id_stdGaussian) θ

theorem map_prod_neg_snd_stdGaussian :
    ((γ[n]).prod (γ[n])).map (Prod.map id (fun x ↦ -x)) = (γ[n]).prod (γ[n]) := by
  rw [← Measure.map_prod_map (γ[n]) (γ[n]) measurable_id measurable_neg, Measure.map_id,
    stdGaussian_map_neg]

theorem integral_comp_rotation {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (θ : ℝ) :
    ∫ p, F (cos θ • p.1 + sin θ • p.2, -sin θ • p.1 + cos θ • p.2) ∂(γ[n]).prod (γ[n]) =
      ∫ p, F p ∂(γ[n]).prod (γ[n]) := by
  have h := integral_map (μ := (γ[n]).prod (γ[n]))
    (φ := fun p ↦ (cos θ • p.1 + sin θ • p.2, -sin θ • p.1 + cos θ • p.2))
    (by fun_prop) (f := F) hF.aestronglyMeasurable
  rw [map_prod_rotation_stdGaussian] at h
  exact h.symm

theorem integral_comp_neg_snd {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) :
    ∫ p, F (p.1, -p.2) ∂(γ[n]).prod (γ[n]) = ∫ p, F p ∂(γ[n]).prod (γ[n]) := by
  have h := integral_map (μ := (γ[n]).prod (γ[n])) (φ := Prod.map id (fun x ↦ -x))
    (by fun_prop) (f := F) hF.aestronglyMeasurable
  rw [map_prod_neg_snd_stdGaussian] at h
  exact h.symm

theorem integral_comp_abs_smul {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (c s : ℝ) :
    ∫ p, F (p.1, c • p.1 + s • p.2) ∂(γ[n]).prod (γ[n]) =
      ∫ p, F (p.1, c • p.1 + |s| • p.2) ∂(γ[n]).prod (γ[n]) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs]
    have hG : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        F (p.1, c • p.1 + -s • p.2) := hF.comp (by fun_prop)
    rw [← integral_comp_neg_snd hG]
    simp only [neg_smul, smul_neg, neg_neg]

theorem integral_comp_angle {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (α β : ℝ) :
    ∫ p, F (cos α • p.1 + sin α • p.2, cos β • p.1 + sin β • p.2) ∂(γ[n]).prod (γ[n]) =
      ∫ p, F (p.1, cos (β - α) • p.1 + √(1 - cos (β - α) ^ 2) • p.2)
        ∂(γ[n]).prod (γ[n]) := by
  set g := β - α
  have hG : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      F (p.1, cos g • p.1 + sin g • p.2) := hF.comp (by fun_prop)
  rw [← abs_sin_eq_sqrt_one_sub_cos_sq, ← integral_comp_abs_smul hF, ← integral_comp_rotation hG α]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hβ : β = α + g := by simp [g]
  have hc : cos β = cos g * cos α - sin g * sin α := by rw [hβ, cos_add]; ring
  have hs : sin β = cos g * sin α + sin g * cos α := by rw [hβ, sin_add]; ring
  simp only [hc, hs]
  congr 2
  simp only [smul_add, smul_smul, sub_smul, add_smul, neg_smul, smul_neg]
  abel

theorem integral_abs_indicator_sub {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, |A.indicator 1 p.1 - A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)|
        ∂(γ[n]).prod (γ[n]) =
      2 * (γ[n]).real A - 2 * noiseStability ρ A := by
  have hI := linearGrowth_indicator hA
  have h1 := linearGrowth_const (n := n) 1
  have i1 := integrable_mul_comp_prod_add hI h1 hρ
  have i2 := integrable_mul_comp_prod_add h1 hI hρ
  have i3 := integrable_mul_comp_prod_add hI hI hρ
  have k1 := integral_mul_ornsteinUhlenbeck_eq hI h1 hρ
  have k2 := integral_mul_ornsteinUhlenbeck_eq h1 hI hρ
  have k3 := integral_mul_ornsteinUhlenbeck_eq hI hI hρ
  simp only [ornsteinUhlenbeck_const, mul_one, one_mul] at i1 i2 k1 k2
  have i12 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) p.1 +
        A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) ((γ[n]).prod (γ[n])) := i1.add i2
  have i3' : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      2 * (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) p.1 *
        A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2))) ((γ[n]).prod (γ[n])) := i3.const_mul 2
  have e : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) p.1 -
        A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)| =
      A.indicator 1 p.1 + A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        2 * (A.indicator 1 p.1 * A.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) := by
    intro p
    by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : ρ • p.1 + √(1 - ρ ^ 2) • p.2 ∈ A <;>
      simp [h₁, h₂]
    norm_num
  rw [integral_congr_ae (ae_of_all _ e), integral_sub i12 i3', integral_add i1 i2,
    integral_const_mul, ← k1, ← k2, ← k3, integral_ornsteinUhlenbeck hI hρ,
    integral_indicator_one hA]
  unfold noiseStability
  ring

theorem integral_abs_indicator_angle {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (α β : ℝ) :
    ∫ p, |A.indicator 1 (cos α • p.1 + sin α • p.2) - A.indicator 1 (cos β • p.1 + sin β • p.2)|
        ∂(γ[n]).prod (γ[n]) =
      2 * (γ[n]).real A - 2 * noiseStability (cos (β - α)) A := by
  have hF : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) q.1 - A.indicator 1 q.2| :=
    continuous_abs.measurable.comp (((measurable_const.indicator hA).comp measurable_fst).sub
      ((measurable_const.indicator hA).comp measurable_snd))
  rw [integral_comp_angle hF α β]
  exact integral_abs_indicator_sub hA ⟨neg_one_le_cos _, cos_le_one _⟩

theorem measureReal_sub_noiseStability_cos_mul_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (g : ℝ) (k : ℕ) :
    (γ[n]).real A - noiseStability (cos (k * g)) A ≤
      k * ((γ[n]).real A - noiseStability (cos g) A) := by
  set Z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun j p ↦
    A.indicator 1 (cos (j * g) • p.1 + sin (j * g) • p.2)
  have hm : ∀ j, Measurable (Z j) := fun j ↦
    (measurable_const.indicator hA).comp (by fun_prop)
  have hint : ∀ i j, Integrable (fun p ↦ |Z i p - Z j p|) ((γ[n]).prod (γ[n])) := by
    intro i j
    refine integrable_of_abs_le_one
      (continuous_abs.measurable.comp ((hm i).sub (hm j))).aestronglyMeasurable fun p ↦ ?_
    rw [abs_abs]
    simp only [Z]
    by_cases h₁ : cos (i * g) • p.1 + sin (i * g) • p.2 ∈ A <;>
      by_cases h₂ : cos (j * g) • p.1 + sin (j * g) • p.2 ∈ A <;> simp [h₁, h₂]
  have hle : ∀ p, |Z 0 p - Z k p| ≤ ∑ j ∈ range k, |Z j p - Z (j + 1) p| := by
    intro p
    have := Finset.sum_range_sub (fun j ↦ Z j p) k
    have h' : ∑ j ∈ range k, (Z j p - Z (j + 1) p) =
        -∑ j ∈ range k, (Z (j + 1) p - Z j p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc |Z 0 p - Z k p| = |∑ j ∈ range k, (Z j p - Z (j + 1) p)| := by
          rw [h', this, neg_sub]
      _ ≤ ∑ j ∈ range k, |Z j p - Z (j + 1) p| := Finset.abs_sum_le_sum_abs _ _
  have hI := integral_mono (hint 0 k) (integrable_finsetSum _ fun j _ ↦ hint j (j + 1)) hle
  rw [integral_finsetSum _ fun j _ ↦ hint j (j + 1)] at hI
  have e : ∀ i j : ℕ, ∫ p, |Z i p - Z j p| ∂(γ[n]).prod (γ[n]) =
      2 * (γ[n]).real A - 2 * noiseStability (cos (j * g - i * g)) A := fun i j ↦
    integral_abs_indicator_angle hA _ _
  simp_rw [e] at hI
  have e1 : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * g - j * g = g := fun j ↦ by push_cast; ring
  simp_rw [e1] at hI
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hI
  simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at hI
  linarith

theorem noiseStability_deficit_cos_mul_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b g : ℝ} {k : ℕ}
    (hA2 : (γ[n]).real A = 1 / 2) (hH2 : (γ[n]).real (halfSpace u b) = 1 / 2) (hg : 0 ≤ g)
    (hkg : k * g ≤ π) :
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
  obtain rfl := eq_zero_of_stdGaussian_real_halfSpace hu hH2
  have h1 := measureReal_sub_noiseStability_cos_mul_le hA g k
  rw [hA2] at h1
  have h2 := half_sub_noiseStability_cos hu (mul_nonneg (Nat.cast_nonneg k) hg) hkg
  have h3 : (k : ℝ) * (1 / 2 - noiseStability (cos g) (halfSpace u 0)) = k * g / (2 * π) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have hgπ : g ≤ π := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      rw [half_sub_noiseStability_cos hu hg hgπ]
      ring
  nlinarith

theorem noiseStability_le_halfSpace_of_mem_Icc {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    noiseStability τ A ≤ noiseStability τ (halfSpace u b) := by
  rcases eq_or_lt_of_le hτ.2 with h | h
  · rw [h, noiseStability_one hA, noiseStability_one (measurableSet_halfSpace u b), hb]
  · exact borell_noise_stability hA hu hb ⟨hτ.1, h⟩

theorem noiseStability_halfSpace_le_of_nonpos {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hA2 : (γ[n]).real A = 1 / 2) (hH2 : (γ[n]).real (halfSpace u b) = 1 / 2) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 0) :
    noiseStability σ (halfSpace u b) ≤ noiseStability σ A := by
  obtain rfl := eq_zero_of_stdGaussian_real_halfSpace hu hH2
  obtain ⟨τ, rfl⟩ : ∃ τ, σ = -τ := ⟨-σ, (neg_neg σ).symm⟩
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hτ' : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
  set B : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ -x) ⁻¹' A
  have hB : MeasurableSet B := measurable_neg hA
  have hBi : ∀ x, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = A.indicator 1 (-x) :=
    fun x ↦ rfl
  have hB2 : (γ[n]).real B = 1 / 2 := by
    rw [← hA2, ← integral_indicator_one hB, ← integral_indicator_one hA,
      ← integral_comp_neg_stdGaussian]
    simp only [hBi, neg_neg]
  have hAc2 : (γ[n]).real Aᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub hA, hA2]
    norm_num
  have lA := linearGrowth_indicator hA
  have lB := linearGrowth_indicator hB
  have lAc := linearGrowth_indicator hA.compl
  have h1 : noiseStability (-τ) A =
      ∫ x, B.indicator 1 x * ornsteinUhlenbeck τ (A.indicator 1) x ∂γ[n] := by
    unfold noiseStability
    simp_rw [ornsteinUhlenbeck_neg]
    rw [← integral_comp_neg_stdGaussian]
    simp only [neg_neg, hBi]
  have h2 : ∫ x, B.indicator 1 x * ornsteinUhlenbeck τ (Aᶜ.indicator 1) x ∂γ[n] =
      1 / 2 - noiseStability (-τ) A := by
    rw [h1, ← hB2, ← integral_indicator_one hB,
      ← integral_sub lB.integrable (lB.integrable_mul
        (linearGrowth_ornsteinUhlenbeck lA (abs_le.2 hτ')))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [indicator_compl_eq_one_sub, ornsteinUhlenbeck_sub (linearGrowth_const 1) lA,
      ornsteinUhlenbeck_const]
    ring
  have h3 := integral_mul_ornsteinUhlenbeck_nonneg (lAc.sub lB) hτ
  rw [integral_sub_mul_ornsteinUhlenbeck_sub lAc lB hτ', h2] at h3
  have h4 : noiseStability τ Aᶜ ≤ noiseStability τ (halfSpace u 0) :=
    noiseStability_le_halfSpace_of_mem_Icc hA.compl hu (hH2.trans hAc2.symm) hτ
  have h5 : noiseStability τ B ≤ noiseStability τ (halfSpace u 0) :=
    noiseStability_le_halfSpace_of_mem_Icc hB hu (hH2.trans hB2.symm) hτ
  rw [noiseStability_neg_halfSpace_zero hu hτ, hH2]
  unfold noiseStability at h4 h5 ⊢
  unfold noiseStability at h3
  linarith

theorem noiseStability_deficit_cos_mul_le_of_nonpos {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b g : ℝ} {k : ℕ}
    (hA2 : (γ[n]).real A = 1 / 2) (hH2 : (γ[n]).real (halfSpace u b) = 1 / 2)
    (hg : 0 ≤ cos g) (hkg : cos (k * g) ≤ 0) :
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
  have h1 := noiseStability_halfSpace_le_of_nonpos hA hu hA2 hH2 ⟨neg_one_le_cos _, hkg⟩
  have h2 := noiseStability_le_halfSpace_of_mem_Icc hA hu (hH2.trans hA2.symm)
    ⟨hg, cos_le_one g⟩
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.2 h2)
  linarith

end B0129
