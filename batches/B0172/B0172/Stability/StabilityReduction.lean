module

public import B0172.Stability.NearPropellerStability
public import B0172.Stability.NoiseExpansion
public import B0172.Stability.Truncation
public import B0172.Propeller.Value

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {d k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin d))

theorem nonempty_orthonormal_pair (hd : 2 ≤ d) :
    Nonempty {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) //
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0} := by
  have ho := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  exact ⟨⟨(EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩,
    EuclideanSpace.basisFun (Fin d) ℝ ⟨1, by omega⟩), ho.1 _, ho.1 _,
      ho.2 (by simp [Fin.ext_iff])⟩⟩

theorem propellerDistance_nonneg (hd : 2 ≤ d) (hk : 3 ≤ k)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ propellerDistance A := by
  have := nonempty_orthonormal_pair hd
  have : Nonempty (Fin 3 ↪ Fin k) := ⟨Fin.castLEEmb hk⟩
  exact le_ciInf fun p ↦ le_ciInf fun σ ↦ Finset.sum_nonneg fun i _ ↦ measureReal_nonneg

theorem propellerDistance_le_one {A : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPartition A) {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) : propellerDistance A ≤ 1 := by
  have : Nonempty (Fin 3 ↪ Fin k) := ⟨σ⟩
  have hb : ∀ p : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) //
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}, 0 ≤ ⨅ σ' : Fin 3 ↪ Fin k,
        ∑ i, (γ).real (A i \ propeller p.1.1 p.1.2 σ' i) :=
    fun p ↦ le_ciInf fun σ' ↦ Finset.sum_nonneg fun i _ ↦ measureReal_nonneg
  refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hb p⟩ ⟨(u, v), hu, hv, huv⟩).trans ?_
  refine (ciInf_le ⟨0, by rintro _ ⟨σ', rfl⟩; exact Finset.sum_nonneg fun i _ ↦
    measureReal_nonneg⟩ σ).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ measureReal_mono Set.sdiff_subset).trans
    (sum_measureReal_eq_one hA).le

theorem massOutsideThreeLargest_nonneg (hk : 3 ≤ k)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ massOutsideThreeLargest A := by
  have : Nonempty {J : Finset (Fin k) // J.card = 3} :=
    ⟨⟨Finset.univ.map (Fin.castLEEmb hk), by simp⟩⟩
  exact le_ciInf fun J ↦ Finset.sum_nonneg fun i _ ↦ measureReal_nonneg

theorem massOutsideThreeLargest_le_one {A : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPartition A) (hk : 3 ≤ k) : massOutsideThreeLargest A ≤ 1 := by
  refine (ciInf_le ⟨0, by rintro _ ⟨J, rfl⟩; exact Finset.sum_nonneg fun i _ ↦
    measureReal_nonneg⟩ ⟨Finset.univ.map (Fin.castLEEmb hk), by simp⟩).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
    measureReal_nonneg).trans (sum_measureReal_eq_one hA).le

theorem propellerStability_of_near (h : NearPropellerStability) :
    Statements.PropellerStability := by
  obtain ⟨δ, c, ρ₁, hδ, hc, hρ₁, h⟩ := h
  refine ⟨min c (δ / 4), min ρ₁ (min (δ / 4) (1 / 2)), lt_min hc (by positivity),
    lt_min hρ₁ (lt_min (by positivity) (by norm_num)), ?_⟩
  intro d k A hd hk hA
  refine ⟨?_, fun _ hρ ↦ abs_noiseStabilitySlope_sub_le hA hρ,
    fun σ h0 ↦ exists_propeller_near_of_null hd hA σ h0⟩
  intro ρ u v σ hρ hu hv huv
  have hρ1 := hρ.trans (min_le_left _ _)
  have hρ4 : |ρ| ≤ δ / 4 := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρh : |ρ| ≤ 1 := hρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (by norm_num)))
  have hD0 := propellerDistance_nonneg hd hk A
  have hD1 := propellerDistance_le_one hA hu hv huv σ
  have hα0 := massOutsideThreeLargest_nonneg hk A
  have hα1 := massOutsideThreeLargest_le_one hA hk
  have hpow0 : 0 ≤ massOutsideThreeLargest A ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hα0 _
  have hpow1 : massOutsideThreeLargest A ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hα0 hα1 (by norm_num)
  have hS0 : 0 ≤ propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2) := by
    positivity
  have hS2 : propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2) ≤ 2 := by
    nlinarith
  obtain ⟨hP, hFP⟩ := propeller_partition_value hu hv huv σ
  by_cases hF : 9 / (8 * π) - δ < ∑ i, ‖moment (A i)‖ ^ 2
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0).trans
      (h d k ρ A u v σ hd hk hρ1 hA hu hv huv hF)
  · push Not at hF
    have h1 := abs_le.1 (abs_noiseStabilitySlope_sub_le hP hρh)
    have h2 := abs_le.1 (abs_noiseStabilitySlope_sub_le hA hρh)
    rw [hFP] at h1
    have h3 := mul_le_mul (min_le_right c (δ / 4)) hS2 hS0 (by positivity)
    linarith [h1.1, h2.2]

end B0172
