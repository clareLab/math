module

public import B0129.QuadraticExpansion
public import B0129.Statements.Main

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff Interval
open B0070

theorem integrable_intervalIntegral_comp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hf1 : ∀ x t, |f x t| ≤ 1) (b : ℝ) {h : α → ℝ}
    (hh : Continuous h) (h3 : Integrable (fun x ↦ |h x| ^ 3) μ) :
    Integrable (fun x ↦ ∫ t in b..b + h x, f x t) μ :=
  (integrable_abs_of_integrable_abs_pow_three hh.measurable h3).mono'
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
      (by fun_prop)).measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      have := abs_intervalIntegral_le (hf1 x) b (b + h x)
      rwa [add_sub_cancel_left] at this)

theorem existsUnique_shift {b ε : ℝ} (hε : 0 < ε)
    (hε₀ : ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2)) :
    (∃! c : ℝ, ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
      1 - normalCdf b) ∧
    ∀ c : ℝ, ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
      1 - normalCdf b → |c| < (1 + |b|) * ε ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ,
      M = fun c ↦ ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have key : ∀ c, ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 = M c :=
    fun c ↦ by rw [hM]
  have hanti : StrictAnti M := hM ▸ gaussianMeasure_strictAnti b ε
  have hcont : Continuous M := hM ▸ continuous_gaussianMeasure b ε
  have hMc : ∀ c, M c = 1 - normalCdf b -
      ∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b) ∂gaussianReal 0 1 :=
    fun c ↦ by rw [← key]; exact gaussianMeasure_eq_sub b ε c
  have s1 := integral_normalCdf_quadratic_sub_sign hε hε₀ (σ := 1) (by norm_num)
  have s2 := integral_normalCdf_quadratic_sub_sign hε hε₀ (σ := -1) (by norm_num)
  simp only [one_mul] at s1
  simp only [neg_one_mul] at s2
  have hC0 : 0 < (1 + |b|) * ε ^ 2 := by positivity
  have hlt : M ((1 + |b|) * ε ^ 2) < 1 - normalCdf b := by rw [hMc]; linarith
  have hgt : 1 - normalCdf b < M (-((1 + |b|) * ε ^ 2)) := by rw [hMc]; linarith
  obtain ⟨c, -, hcM⟩ := intermediate_value_Icc' (show -((1 + |b|) * ε ^ 2) ≤ (1 + |b|) * ε ^ 2
    by linarith) hcont.continuousOn ⟨hlt.le, hgt.le⟩
  have hbound : ∀ c', M c' = 1 - normalCdf b → |c'| < (1 + |b|) * ε ^ 2 := by
    intro c' h'
    rw [abs_lt]
    constructor
    · by_contra hn
      rw [not_lt] at hn
      have := hanti.antitone hn
      linarith
    · by_contra hn
      rw [not_lt] at hn
      have := hanti.antitone hn
      linarith
  refine ⟨⟨c, (key c).trans hcM, fun c' h' ↦ hanti.injective ?_⟩, fun c' h' ↦ hbound c' ?_⟩
  · rw [← key, h', ← hcM, ← key]
  · rw [← key]; exact h'

theorem setIntegral_quadratic_epigraph (b ε c : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∫ x in {x : EuclideanSpace ℝ (Fin 2) | b + ε * (x 1 ^ 2 - 1) + c ≤ x 0}, x ∂γ[2] =
        τ • EuclideanSpace.single 0 1 := by
  have hp : Continuous fun y : ℝ ↦ b + ε * (y ^ 2 - 1) + c := by fun_prop
  have h0 : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | b + ε * (x 1 ^ 2 - 1) + c ≤ x 0}, x 0 ∂γ[2] =
      ∫ y, phi (b + ε * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 :=
    setIntegral_epigraph_coord_zero hp
  have h1 : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | b + ε * (x 1 ^ 2 - 1) + c ≤ x 0}, x 1 ∂γ[2] =
      ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) * y ∂gaussianReal 0 1 :=
    setIntegral_epigraph_coord_one hp
  have hodd : ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) * y ∂gaussianReal 0 1 = 0 :=
    integral_eq_zero_of_odd fun t ↦ by rw [neg_sq]; ring
  refine ⟨∫ y, phi (b + ε * (y ^ 2 - 1) + c) ∂gaussianReal 0 1,
    integral_pos_of_forall_pos ?_ fun y ↦ phi_pos _, ?_⟩
  · exact integrable_of_abs_le_one (continuous_phi.comp hp).measurable.aestronglyMeasurable
      fun y ↦ by rw [abs_of_pos (phi_pos _)]; exact phi_le_one _
  · rw [eq_coord_smul_two (∫ x in _, x ∂γ[2]), setIntegral_coord, setIntegral_coord, h0, h1, hodd,
      zero_smul, add_zero]

theorem orthantProbability_identity {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (b h₁ h₂ : ℝ) :
    orthantProbability ρ b b - orthantProbability ρ (b + h₁) (b + h₂) =
      (∫ t in b..b + h₁, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) +
        (∫ t in b..b + h₂, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) -
        ∫ t in b..b + h₂, (normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) -
          normalCdf ((ρ * t - (b + h₁)) / √(1 - ρ ^ 2))) * phi t := by
  have e1 := orthantProbability_sub_left ρ b (b + h₁) b
  have e2 := orthantProbability_sub_left ρ b (b + h₂) (b + h₁)
  have c1 := orthantProbability_comm hρ (b + h₁) b
  have c2 := orthantProbability_comm hρ (b + h₁) (b + h₂)
  have e3 : ∫ t in b..b + h₂, (normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) -
      normalCdf ((ρ * t - (b + h₁)) / √(1 - ρ ^ 2))) * phi t =
      (∫ t in b..b + h₂, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) -
        ∫ t in b..b + h₂, normalCdf ((ρ * t - (b + h₁)) / √(1 - ρ ^ 2)) * phi t := by
    rw [← intervalIntegral.integral_sub
      ((integrable_normalCdf_affine_mul_phi ρ b).intervalIntegrable)
      ((integrable_normalCdf_affine_mul_phi ρ (b + h₁)).intervalIntegrable)]
    congr 1
    funext t
    ring
  linarith

theorem deficit_epigraph_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (b : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) (h3 : Integrable (fun y ↦ |h y| ^ 3) (gaussianReal 0 1)) :
    noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 2) | b + h (x 1) ≤ x 0} =
      2 * ∫ y, (∫ t in b..b + h y, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t)
          ∂gaussianReal 0 1 -
        ∫ q, (∫ t in b..b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2),
          (normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) -
            normalCdf ((ρ * t - (b + h q.1)) / √(1 - ρ ^ 2))) * phi t)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ,
      k = fun u ↦ ∫ t in b..u, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ → ℝ → ℝ, n = fun h₁ h₂ ↦ ∫ t in b..b + h₂,
      (normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) -
        normalCdf ((ρ * t - (b + h₁)) / √(1 - ρ ^ 2))) * phi t := ⟨_, rfl⟩
  have hf : Continuous (Function.uncurry fun (_ : ℝ) t ↦
      normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) :=
    (continuous_normalCdf.comp (by fun_prop)).mul (continuous_phi.comp continuous_snd)
  have hkc : Continuous fun y ↦ k (b + h y) := by
    rw [hk]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
      (by fun_prop)
  have hk1 : Integrable (fun y ↦ k (b + h y)) (gaussianReal 0 1) := by
    rw [hk]
    exact integrable_intervalIntegral_comp hf
      (fun _ t ↦ abs_normalCdf_mul_phi_le_one _ t) b hh h3
  have eH : halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b =
      {x : EuclideanSpace ℝ (Fin 2) | b ≤ x 0} := by
    ext x
    simp [halfSpace, inner_single_one]
  have hSH : noiseStability ρ {x : EuclideanSpace ℝ (Fin 2) | b ≤ x 0} =
      ∫ _q, orthantProbability ρ b b ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
    noiseStability_epigraph (p := fun _ : ℝ ↦ b) continuous_const hρ
  have hSA : noiseStability ρ {x : EuclideanSpace ℝ (Fin 2) | b + h (x 1) ≤ x 0} =
      ∫ q, orthantProbability ρ (b + h q.1) (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
    noiseStability_epigraph (p := fun y ↦ b + h y) (by fun_prop) hρ
  have hpt : ∀ q : ℝ × ℝ, orthantProbability ρ b b -
      orthantProbability ρ (b + h q.1) (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)) =
      k (b + h q.1) + k (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)) -
        n (h q.1) (h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)) := by
    intro q
    rw [hk, hn]
    exact orthantProbability_identity hρ b _ _
  have hl : Continuous fun q : ℝ × ℝ ↦ ρ * q.1 + √(1 - ρ ^ 2) * q.2 := by fun_prop
  have hU : Integrable (fun q : ℝ × ℝ ↦ orthantProbability ρ (b + h q.1)
      (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_of_abs_le_one ((measurable_orthantProbability ρ).comp
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ b + h q.1).measurable.prodMk
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)).measurable)).aestronglyMeasurable
      (fun q ↦ abs_orthantProbability_le _ _ _)
  have hA : Integrable (fun q : ℝ × ℝ ↦ k (b + h q.1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hk1.comp_fst _
  have hB : Integrable (fun q : ℝ × ℝ ↦ k (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_prod_add_gaussianReal hρI (F := fun y ↦ k (b + h y)) hkc.measurable hk1
  have hN : Integrable (fun q : ℝ × ℝ ↦ n (h q.1) (h (ρ * q.1 + √(1 - ρ ^ 2) * q.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ((hA.add hB).sub ((integrable_const (orthantProbability ρ b b)).sub hU)).congr
      (ae_of_all _ fun q ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [hpt q]
  have hAi : ∫ q, k (b + h q.1) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      ∫ y, k (b + h y) ∂gaussianReal 0 1 := by
    have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun y ↦ k (b + h y))
    simpa using this
  have hBi : ∫ q, k (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = ∫ y, k (b + h y) ∂gaussianReal 0 1 :=
    integral_prod_add_gaussianReal hρI (F := fun y ↦ k (b + h y)) hkc.measurable
  have hAB : Integrable (fun q : ℝ × ℝ ↦ k (b + h q.1) +
      k (b + h (ρ * q.1 + √(1 - ρ ^ 2) * q.2))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hA.add hB
  have main : noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b) -
      noiseStability ρ {x : EuclideanSpace ℝ (Fin 2) | b + h (x 1) ≤ x 0} =
      2 * ∫ y, k (b + h y) ∂gaussianReal 0 1 -
        ∫ q, n (h q.1) (h (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [eH, hSH, hSA, ← integral_sub (integrable_const _) hU,
      integral_congr_ae (ae_of_all _ hpt), integral_sub hAB hN, integral_add hA hB, hAi,
      hBi]
    ring
  rw [hk, hn] at main
  exact main

end B0129
