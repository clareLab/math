module

public import B0197.Kernel.AuxiliaryInvariance
public import B0197.Kernel.EnergyComparison
public import B0197.Embedding.Lift
public import B0197.Measure.Separable

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

def coordinateMap (x : Heis k) (m : ℤ) : Heis k ≃ₜ Heis k :=
  affineHomeomorph x⁻¹ (zpow_ne_zero (-m) (two_ne_zero : (2 : ℝ) ≠ 0))

theorem coordinateMap_apply (x : Heis k) (m : ℤ) (y : Heis k) :
    coordinateMap x m y = dilation ((2 : ℝ) ^ (-m)) (x⁻¹ * y) := rfl

def EnergyVanishes (hk : 0 < k) (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ J : Finset ℤ, layerEnergy hk J (Λ n) ≤ ε

def IsProfile (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (c : ℕ → Heis k × ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) : Prop :=
  ∀ G, Tendsto (fun n => pushforward (coordinateMap (c n).1 (c n).2) (Λ n) G) atTop (𝓝 (L G))

theorem EnergyVanishes.comp {hk : 0 < k} {Λ : ℕ → StrongDual ℝ (HorizontalFields k)}
    (hE : EnergyVanishes hk Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : EnergyVanishes hk (Λ ∘ φ) :=
  fun ε hε => hφ.tendsto_atTop.eventually (hE ε hε)

theorem IsProfile.comp {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {c : ℕ → Heis k × ℤ}
    {L : StrongDual ℝ (HorizontalFields k)} (hP : IsProfile Λ c L) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsProfile (Λ ∘ φ) (c ∘ φ) L :=
  fun G => (hP G).comp hφ.tendsto_atTop

theorem norm_le_of_tendsto_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Λ : ℕ → StrongDual ℝ V} {L : StrongDual ℝ V} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᶠ n in atTop, ‖Λ n‖ ≤ M) (hL : ∀ G, Tendsto (fun n => Λ n G) atTop (𝓝 (L G))) :
    ‖L‖ ≤ M := by
  refine L.opNorm_le_bound hM0 fun G => ?_
  refine le_of_tendsto ((continuous_norm.tendsto _).comp (hL G)) ?_
  filter_upwards [hM] with n hn
  exact ((Λ n).le_opNorm G).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg G))

theorem IsProfile.norm_le {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {c : ℕ → Heis k × ℤ}
    {L : StrongDual ℝ (HorizontalFields k)} (hP : IsProfile Λ c L) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n, ‖Λ n‖ ≤ M) : ‖L‖ ≤ M :=
  norm_le_of_tendsto_apply hM0 (Eventually.of_forall fun n =>
    (norm_pushforward_le _ _).trans (hM n)) hP

theorem tendsto_norm_layerTransform {hk : 0 < k} {Λ : ℕ → StrongDual ℝ (HorizontalFields k)}
    (hE : EnergyVanishes hk Λ) (i : ℕ → ℤ) :
    Tendsto (fun n => ‖layerTransform hk (i n) (Λ n)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hE (ε ^ 2 / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn {i n}
  rw [layerEnergy, Finset.sum_singleton] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hc
  have h1 : ε ^ 2 ≤ ‖layerTransform hk (i n) (Λ n)‖ ^ 2 :=
    pow_le_pow_left₀ hε.le (not_lt.1 hc) 2
  nlinarith

theorem norm_layerTransform_coordinateMap (hk : 0 < k) (j : ℤ) (x : Heis k) (m : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    ‖layerTransform hk j (pushforward (coordinateMap x m) Λ)‖ =
      ‖layerTransform hk (j + -m) Λ‖ := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨σ, -, -, hrep⟩ := exists_representation Λ
  have h := norm_layerTransform_pushforward_sq hk j (-m) x⁻¹ hrep
  rw [← Real.sqrt_sq (norm_nonneg (layerTransform hk j _)), coordinateMap, h,
    Real.sqrt_sq (norm_nonneg _)]

theorem norm_auxiliaryTransform_coordinateMap (hk : 0 < k) (j : ℤ) (x : Heis k) (m : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    ‖auxiliaryTransform hk j (pushforward (coordinateMap x m) Λ)‖ =
      ‖auxiliaryTransform hk (j + -m) Λ‖ := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨σ, -, -, hrep⟩ := exists_representation Λ
  have h := norm_auxiliaryTransform_pushforward_sq hk j (-m) x⁻¹ hrep
  rw [← Real.sqrt_sq (norm_nonneg (auxiliaryTransform hk j _)), coordinateMap, h,
    Real.sqrt_sq (norm_nonneg _)]

theorem layerEnergy_coordinateMap (hk : 0 < k) (J : Finset ℤ) (x : Heis k) (m : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    layerEnergy hk J (pushforward (coordinateMap x m) Λ) =
      layerEnergy hk (J.map (addRightEmbedding (-m))) Λ := by
  rw [layerEnergy, layerEnergy, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => by
    rw [norm_layerTransform_coordinateMap]
    rfl

theorem auxiliaryEnergy_coordinateMap (hk : 0 < k) (J : Finset ℤ) (x : Heis k) (m : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    auxiliaryEnergy hk J (pushforward (coordinateMap x m) Λ) =
      auxiliaryEnergy hk (J.map (addRightEmbedding (-m))) Λ := by
  rw [auxiliaryEnergy, auxiliaryEnergy, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => by
    rw [norm_auxiliaryTransform_coordinateMap]
    rfl

theorem layerTransform_eq_zero_of_isProfile (hk : 0 < k)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {c : ℕ → Heis k × ℤ}
    {L : StrongDual ℝ (HorizontalFields k)} (hE : EnergyVanishes hk Λ) (hP : IsProfile Λ c L)
    (j : ℤ) : layerTransform hk j L = 0 := by
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_layerTransform, inner_zero_left]
  have ht : Tendsto (fun n => pushforward (coordinateMap (c n).1 (c n).2) (Λ n)
      (layerField hk j b)) atTop (𝓝 0) := by
    have h0 := (tendsto_norm_layerTransform hE fun n => j + -(c n).2).mul_const ‖b‖
    rw [zero_mul] at h0
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [← inner_layerTransform, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_layerTransform_coordinateMap]
  exact tendsto_nhds_unique (hP _) ht

theorem layerEnergy_eq_zero_of_isProfile (hk : 0 < k)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {c : ℕ → Heis k × ℤ}
    {L : StrongDual ℝ (HorizontalFields k)} (hE : EnergyVanishes hk Λ) (hP : IsProfile Λ c L)
    (J : Finset ℤ) : layerEnergy hk J L = 0 := by
  rw [layerEnergy]
  exact Finset.sum_eq_zero fun j _ => by
    rw [layerTransform_eq_zero_of_isProfile hk hE hP j, norm_zero]
    ring

theorem exists_auxiliaryEnergy_le (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : Finset ℤ) (Λ : StrongDual ℝ (HorizontalFields k)),
      auxiliaryEnergy hk J Λ ≤ layerEnergy hk J Λ + C * ‖Λ‖ ^ 2 := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨C, hC0, hC⟩ := abs_auxiliaryEnergy_sub_layerEnergy_le hk
  refine ⟨C, hC0, fun J Λ => ?_⟩
  obtain ⟨σ, -, hσ1, hrep⟩ := exists_representation Λ
  have h := hC J Λ σ (variationMeasure Λ) inferInstance hrep hσ1
  have hm := variationMeasure_real_univ_le Λ
  have hm0 : 0 ≤ (variationMeasure Λ).real Set.univ := measureReal_nonneg
  have h2 : (variationMeasure Λ).real Set.univ ^ 2 ≤ ‖Λ‖ ^ 2 := pow_le_pow_left₀ hm0 hm 2
  have h3 := (abs_le.1 h).2
  nlinarith

theorem exists_auxiliaryEnergy_profile_le (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (c : ℕ → Heis k × ℤ)
      (L : StrongDual ℝ (HorizontalFields k)), EnergyVanishes hk Λ → IsProfile Λ c L →
      ∀ J : Finset ℤ, auxiliaryEnergy hk J L ≤ C * ‖L‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_auxiliaryEnergy_le hk
  refine ⟨C, hC0, fun Λ c L hE hP J => ?_⟩
  have h := hC J L
  rwa [layerEnergy_eq_zero_of_isProfile hk hE hP, zero_add] at h

end

end B0197
