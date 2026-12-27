module

public import B0142.Expansion.Sharpness
public import B0142.Limit.Divergence
public import B0142.Limit.Model
public import B0142.Sharp.Hilbert

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

theorem varianceCondExp_le_hilbert {η : ℝ} (hη : 0 < η) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H),
      Measurable X → Measurable G → StronglyMeasurable V → (∀ ω, ‖V ω‖ ≤ 1) →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (X ω, V ω)) P →
      Integrable (fun y ↦ ψ (marginalDensity P X y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ δ →
      varianceCondExp P V (X + G) ≤
        2 * √(∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
          covarianceHSNorm P V +
        η * √(∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨δ, hδ, hδ'⟩ := varianceCondExp_le_euclidean hη hψm hψ1 hψ2 hψ3
  refine ⟨δ, hδ, ?_⟩
  intro d H _ _ _ _ _ Ω _ P _ X G V hX hG hV hV1 hGlaw hind hψi hJ
  set J := ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) with hJdef
  have hT : Measurable fun ω ↦ (X ω, V ω) := hX.prodMk hV.measurable
  have hYm : Measurable (X + G) := hX.add hG
  have hUs : StronglyMeasurable fun ω ↦
      P[V | MeasurableSpace.comap (X + G) inferInstance] ω - ∫ x, V x ∂P :=
    (stronglyMeasurable_condExp.mono hYm.comap_le).sub stronglyMeasurable_const
  unfold varianceCondExp
  refine integral_norm_sq_le_of_orthonormal hUs fun k e he ↦ ?_
  refine (le_of_eq (varianceCondExp_orthonormalCoordinates_eq he hV hV1 hYm).symm).trans ?_
  set f : EuclideanSpace ℝ (Fin d) × H → EuclideanSpace ℝ (Fin k) := fun τ ↦
    if ‖τ.2‖ ≤ 1 then orthonormalCoordinates e τ.2 else 0 with hf
  have hfm : Measurable f := Measurable.ite (measurableSet_le measurable_snd.norm
    measurable_const) ((orthonormalCoordinates e).continuous.measurable.comp measurable_snd)
    measurable_const
  have hf1 : ∀ τ, ‖f τ‖ ≤ 1 := fun τ ↦ by
    simp only [hf]
    split_ifs with h
    · exact (norm_orthonormalCoordinates_le he _).trans h
    · simp
  have hfT : (fun ω ↦ f (X ω, V ω)) = fun ω ↦ orthonormalCoordinates e (V ω) := by
    funext ω
    simp [hf, hV1 ω]
  have h : varianceCondExp P (fun ω ↦ f (X ω, V ω)) (X + G) ≤
      2 * √J * covarianceHSNorm P (fun ω ↦ f (X ω, V ω)) + η * √J :=
    hδ' d k Ω (EuclideanSpace ℝ (Fin d) × H) P (fun ω ↦ (X ω, V ω)) G Prod.fst f hT hG
      measurable_fst hfm hGlaw hind hf1 hψi hJ
  rw [hfT] at h
  have hc := covarianceHSNorm_orthonormalCoordinates_le (P := P) he hV hV1
  have h2 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * √J)
  linarith

theorem sharp_recovery_bound : Statements.SharpRecoveryBound := by
  refine ⟨fun η hη ↦ ?_, fun d Ω _ P _ V G hV hG hV1 hGlaw hind hpos ↦
    sharp_recovery_attained d Ω P V G hV hG hV1 hGlaw hind hpos⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := varianceCondExp_le_hilbert hη measurable_klFun
    (fun s hs hs2 ↦ sq_sub_one_div_four_le_klFun hs hs2) (fun s hs ↦ div_eight_le_klFun hs)
    (fun s hs ↦ abs_klFun_sub_le hs)
  obtain ⟨δ₂, hδ₂, h₂⟩ := varianceCondExp_le_hilbert (ψ := fun s ↦ s - 1 - log s) hη
    ((measurable_id.sub_const 1).sub Real.measurable_log)
    (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
    (fun s hs ↦ div_eight_le_of_two_le hs)
    (fun s hs ↦ (abs_sub_one_sub_log_sub_le hs).trans (by
      nlinarith [pow_nonneg (abs_nonneg (s - 1)) 3]))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro d H _ _ _ _ _ Ω _ P _ X G V hX hG hV hV1 hGlaw hind J hJ0 hJδ hkl
  have hT : Measurable fun ω ↦ (X ω, V ω) := hX.prodMk hV.measurable
  obtain ⟨hk1, hk2⟩ : klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, ENNReal.ofReal (klFun (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) =
      ∫⁻ y, ENNReal.ofReal (marginalDensity P X y - 1 - log (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    klDiv_map_add_eq (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG measurable_fst hGlaw hind
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  rcases hkl with h | h
  · rw [hk2] at h
    obtain ⟨hi, hJeq⟩ := integrable_of_lintegral_eq
      (f := fun y ↦ marginalDensity P X y - 1 - log (marginalDensity P X y))
      ((hSm.sub_const 1).sub (Real.measurable_log.comp hSm))
      (fun y ↦ nonneg_of_divergence_bounds (ψ := fun s ↦ s - 1 - log s)
        (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
        (fun s hs ↦ div_eight_le_of_two_le hs) (hSpos y)) hJ0 h
    have hb : varianceCondExp P V (X + G) ≤
        2 * √(∫ y, (marginalDensity P X y - 1 - log (marginalDensity P X y))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) * covarianceHSNorm P V +
        η * √(∫ y, (marginalDensity P X y - 1 - log (marginalDensity P X y))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      h₂ d H Ω P X G V hX hG hV hV1 hGlaw hind hi
        (hJeq.le.trans (hJδ.trans (min_le_right _ _)))
    rwa [hJeq] at hb
  · rw [hk1] at h
    obtain ⟨hi, hJeq⟩ := integrable_of_lintegral_eq
      (f := fun y ↦ klFun (marginalDensity P X y)) (measurable_klFun.comp hSm)
      (fun y ↦ klFun_nonneg (hSpos y).le) hJ0 h
    have hb : varianceCondExp P V (X + G) ≤
        2 * √(∫ y, klFun (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
          covarianceHSNorm P V +
        η * √(∫ y, klFun (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      h₁ d H Ω P X G V hX hG hV hV1 hGlaw hind hi
        (hJeq.le.trans (hJδ.trans (min_le_left _ _)))
    rwa [hJeq] at hb

end B0142
