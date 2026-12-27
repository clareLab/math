module

public import B0172.Propeller.Optimality
public import B0172.Stability.LossConsequences
public import B0172.Stability.StabilityReduction
public import B0172.Propeller.NoiseStabilityValue

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace symmDiff

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem le_of_noise_gap {L Λ p p₂ q r e Q τ : ℝ} (_hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (h1 : p ≤ p₂)
    (h2 : p₂ ≤ (1 + 1 / 2 ^ 26) * r + (1 + 2 ^ 26) * e)
    (h3 : p ≤ (1 + 1 / 2 ^ 26) * q + (1 + 2 ^ 26) * e) (h4 : r ≤ 2 ^ 25 * (2 * Λ - q))
    (h5 : Λ * (1 - τ) ≤ L) (hτ : τ ≤ 1 / (2 ^ 26 + 2) / 2) (_hτ0 : 0 ≤ τ)
    (he : (1 + 2 ^ 26) * e ≤ 1 / (2 ^ 26 + 2) / 4 * L) (hQ : |Q| ≤ 1 / (2 ^ 26 + 2) / 4 * L) :
    1 / (2 ^ 26 + 2) / 2 * L ≤ 2 * L - p - Q := by
  have hp : p ≤ 2 * ((2 ^ 26 + 1) / (2 ^ 26 + 2)) * Λ + (1 + 2 ^ 26) * e := by linarith
  have h6 : (1 - 1 / (2 ^ 26 + 2) / 2) * (1 - 1 / (2 ^ 26 + 2) / 2) ≤
      (1 - 1 / (2 ^ 26 + 2) / 2) * (1 - τ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have h7 : (2 ^ 26 + 1) / (2 ^ 26 + 2) ≤
      (1 - 1 / (2 ^ 26 + 2) / 2) * (1 - 1 / (2 ^ 26 + 2) / 2 : ℝ) := by norm_num
  have h8 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 - 1 / (2 ^ 26 + 2) / 2 by norm_num)
  have h9 := mul_le_mul_of_nonneg_right (h7.trans h6) hΛ
  have hθ : (2 ^ 26 + 1) / (2 ^ 26 + 2) * Λ ≤ (1 - 1 / (2 ^ 26 + 2) / 2) * L := by
    nlinarith
  have hQ' := le_abs_self Q
  linarith

theorem mul_le_of_cube_le {α L κ τ : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (hκ : 0 < κ) (hτ : 0 < τ)
    (hα₁ : τ ^ 4 * κ ^ 4 / (1600 * 161280) ≤ 1) (hcube : α ^ 3 ≤ 40 * (L / κ) ^ 2)
    (hL₁ : L ≤ κ * (τ ^ 4 * κ ^ 4 / (1600 * 161280)) ^ 2 / 7) :
    √(√(161280 * α ^ 3)) * α ≤ τ * L := by
  obtain ⟨a, ha⟩ : ∃ a, a = τ ^ 4 * κ ^ 4 / (1600 * 161280) := ⟨_, rfl⟩
  rw [← ha] at hα₁ hL₁
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hLκ : L / κ ≤ a ^ 2 / 7 := by
    rw [div_le_iff₀ hκ]
    linarith
  have hLκ0 : 0 ≤ L / κ := div_nonneg hL hκ.le
  have hαa : α ≤ a := by
    rw [← pow_le_pow_iff_left₀ hα ha0 (by norm_num : (3 : ℕ) ≠ 0)]
    have h1 : (L / κ) ^ 2 ≤ (a ^ 2 / 7) ^ 2 := pow_le_pow_left₀ hLκ0 hLκ 2
    have h2 : a ^ 4 ≤ a ^ 3 := by nlinarith [pow_nonneg ha0 3]
    nlinarith
  set w := √(√(161280 * α ^ 3)) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw4 : w ^ 4 = 161280 * α ^ 3 := by
    have e1 : w ^ 2 = √(161280 * α ^ 3) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : √(161280 * α ^ 3) ^ 2 = 161280 * α ^ 3 :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (pow_nonneg hα 3))
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = 161280 * α ^ 3 := by rw [e1, e2]
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hw0 hα) (mul_nonneg hτ.le hL)
    (by norm_num : (4 : ℕ) ≠ 0)]
  have hc2 : (α ^ 3) ^ 2 ≤ (40 * (L / κ) ^ 2) ^ 2 := pow_le_pow_left₀ (pow_nonneg hα 3) hcube 2
  have hτa : 161280 * a * 1600 = τ ^ 4 * κ ^ 4 := by
    rw [ha]
    ring
  have hL4 : (L / κ) ^ 4 * κ ^ 4 = L ^ 4 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 hκ.ne')]
  calc (w * α) ^ 4 = 161280 * α * (α ^ 3) ^ 2 := by rw [mul_pow, hw4]; ring
    _ ≤ 161280 * a * (40 * (L / κ) ^ 2) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hαa (by norm_num)) hc2 (by positivity)
          (mul_nonneg (by norm_num) ha0)
    _ = 161280 * a * 1600 * (L / κ) ^ 4 := by ring
    _ = τ ^ 4 * ((L / κ) ^ 4 * κ ^ 4) := by rw [hτa]; ring
    _ = (τ * L) ^ 4 := by rw [hL4]; ring

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem exists_propeller_near_truncation (hn : 2 ≤ n) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) {ρ R : ℝ} (hρ : |ρ| ≤ 1 / 2) (hR : 0 ≤ R)
    (hρR : |ρ| * R ≤ 1) {G : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G)
    (hGU : G ⊆ ⋃ j, A (σ j)) (hGR : ∀ x ∈ G, planeNormSq u v x ≤ R ^ 2) :
    ∃ u' v' : EuclideanSpace ℝ (Fin n), ‖u'‖ = 1 ∧ ‖v'‖ = 1 ∧ ⟪u', v'⟫ = 0 ∧
      ∑ m, ‖moment (G.ite (A m) (propeller u v σ m)) - moment (propeller u' v' σ m)‖ ^ 2 ≤
        2 ^ 25 * (2 * ∫ x, propellerLoss 0 u v σ (fun m ↦ G.ite (A m) (propeller u v σ m)) x ∂γ -
          ∑ m, ‖moment (G.ite (A m) (propeller u v σ m)) - moment (propeller u v σ m)‖ ^ 2) ∧
      (∫ x, propellerLoss 0 u v σ (fun m ↦ G.ite (A m) (propeller u v σ m)) x ∂γ) *
        (1 - 16 * (|ρ| * R) / phi 0) ≤ ∫ x, propellerLoss ρ u v σ A x ∂γ := by
  have hP := (propeller_partition_value hu hv huv σ).1
  have hB := isPartition_ite hA hP hG
  have h0 : ∀ m, (∀ j, σ j ≠ m) → γ (G.ite (A m) (propeller u v σ m)) = 0 :=
    fun m hm ↦ measure_ite_eq_zero hA u v σ hGU hm
  obtain ⟨u', v', hu', hv', huv', hr⟩ := exists_propeller_near_of_null hn hB σ h0
  refine ⟨u', v', hu', hv', huv', ?_, ?_⟩
  · have hid := noiseStabilitySlope_propeller_sub hu hv huv hB.1 σ (ρ := 0) (by simp)
    simp only [noiseStabilitySlope, noiseStabilityRemainder, ↓reduceIte, sub_zero] at hid
    rw [(propeller_partition_value hu hv huv σ).2] at hid
    linarith
  · have hint0 := integrable_propellerLoss hu hv huv hB.1 σ (ρ := 0) (by simp)
    rw [← integral_mul_const]
    refine integral_mono_ae (hint0.mul_const _)
      (integrable_propellerLoss hu hv huv hA.1 σ (by linarith)) ?_
    filter_upwards [ae_propellerLoss_local hu hv huv hA σ hρ hR hρR,
      ae_propellerLoss_bounds hu hv huv hA σ hρ] with x hloc hb
    rw [propellerLoss_ite]
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hGU hx)
      exact hloc ⟨j, hj⟩ (hGR x hx)
    · rw [indicator_of_notMem hx, zero_mul]
      exact hb.1

theorem gap_of_nearest (hn : 2 ≤ n) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k)
    (hmin : ∀ (u' v' : EuclideanSpace ℝ (Fin n)) (σ' : Fin 3 ↪ Fin k), ‖u'‖ = 1 → ‖v'‖ = 1 →
      ⟪u', v'⟫ = 0 → ∑ m, ‖moment (A m) - moment (propeller u v σ m)‖ ^ 2 ≤
        ∑ m, ‖moment (A m) - moment (propeller u' v' σ' m)‖ ^ 2)
    {ρ R w : ℝ} (hρ : |ρ| ≤ 1 / 16) (hR : 0 ≤ R) (hρR : |ρ| * R ≤ 1)
    (hτ : 16 * (|ρ| * R) / phi 0 ≤ 1 / (2 ^ 26 + 2) / 2) (hw : 0 ≤ w)
    (hwE : 161280 * (γ).real (⋃ j, A (σ j))ᶜ ^ 3 ≤ w ^ 4)
    (hE : (1 + 2 ^ 26) * (8 * (w * (γ).real (⋃ j, A (σ j))ᶜ)) ≤
      1 / (2 ^ 26 + 2) / 8 * ∫ x, propellerLoss ρ u v σ A x ∂γ)
    (hexp : (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)) *
      (63 / (exp (-5) / (4 * π) / 8)))) ≤ 1 / (2 ^ 26 + 2) / 8)
    (hQ : 2 * |ρ| / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8))) ≤
      1 / (2 ^ 26 + 2) / 4) :
    1 / (2 ^ 26 + 2) / 2 * ∫ x, propellerLoss ρ u v σ A x ∂γ ≤
      noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A := by
  have hρ2 : |ρ| ≤ 1 / 2 := by linarith
  have hρ1 : |ρ| ≤ 1 := by linarith
  have hP := (propeller_partition_value hu hv huv σ).1
  have hpl := measurable_planeNormSq (u := u) (v := v)
  have hG : MeasurableSet ({x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j)) :=
    (measurableSet_le hpl measurable_const).inter (MeasurableSet.iUnion fun j ↦ hA.1 (σ j))
  obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, hr, hloc⟩ := exists_propeller_near_truncation hu hv huv hn hA
    σ hρ2 hR hρR hG inter_subset_right fun x hx ↦ hx.1
  have hid := noiseStabilitySlope_propeller_sub hu hv huv hA.1 σ hρ1
  have he := sum_norm_moment_sub_ite_le hu hv huv hA σ R hw hwE
  have hm := integral_weightedSliceMass_symmDiff_sq_le hu hv huv hA σ hρ
  have hQb := abs_noiseStabilityRemainder_le_loss hu hv huv hA σ hρ
  have hL0 : 0 ≤ ∫ x, propellerLoss ρ u v σ A x ∂γ :=
    integral_nonneg_of_ae ((ae_propellerLoss_bounds hu hv huv hA σ hρ2).mono fun x hx ↦ hx.1)
  have hB := isPartition_ite hA hP hG
  have hΛ0 : 0 ≤ ∫ x, propellerLoss 0 u v σ (fun m ↦ ({x | planeNormSq u v x ≤ R ^ 2} ∩
      ⋃ j, A (σ j)).ite (A m) (propeller u v σ m)) x ∂γ :=
    integral_nonneg_of_ae ((ae_propellerLoss_bounds hu hv huv hB σ (by norm_num)).mono
      fun x hx ↦ hx.1)
  have hv1 := sum_norm_sub_sq_le_add (fun m ↦ moment (A m))
    (fun m ↦ moment (({x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j)).ite (A m)
      (propeller u v σ m))) (fun m ↦ moment (propeller u₂ v₂ σ m))
  have hv2 := sum_norm_sub_sq_le_add (fun m ↦ moment (A m))
    (fun m ↦ moment (({x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j)).ite (A m)
      (propeller u v σ m))) (fun m ↦ moment (propeller u v σ m))
  beta_reduce at hv1 hv2
  have h1 := hmin u₂ v₂ σ hu₂ hv₂ huv₂
  have hK0 : (0 : ℝ) ≤ 1 + 2 ^ 26 := by norm_num
  have a1 := mul_le_mul_of_nonneg_left he hK0
  have a2 : (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)) *
      ∫ x, weightedSliceMass u v (⋃ m, A m ∆ propeller u v σ m) (8 / 255) x ^ 2 ∂γ)) ≤
      (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)) *
        (63 / (exp (-5) / (4 * π) / 8)))) * ∫ x, propellerLoss ρ u v σ A x ∂γ := by
    have := mul_le_mul_of_nonneg_left hm
      (show (0 : ℝ) ≤ (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)))) by positivity)
    nlinarith
  have a3 := mul_le_mul_of_nonneg_right hexp hL0
  have he' : (1 + 2 ^ 26) * ∑ m, ‖moment (A m) - moment (({x | planeNormSq u v x ≤ R ^ 2} ∩
      ⋃ j, A (σ j)).ite (A m) (propeller u v σ m))‖ ^ 2 ≤
      1 / (2 ^ 26 + 2) / 4 * ∫ x, propellerLoss ρ u v σ A x ∂γ := by
    nlinarith
  have hQ' : |noiseStabilityRemainder ρ A (propeller u v σ)| ≤
      1 / (2 ^ 26 + 2) / 4 * ∫ x, propellerLoss ρ u v σ A x ∂γ :=
    hQb.trans (mul_le_mul_of_nonneg_right hQ hL0)
  have hτ0 : 0 ≤ 16 * (|ρ| * R) / phi 0 :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg ρ) hR)) (phi_pos 0).le
  have key := le_of_noise_gap hL0 hΛ0 h1 hv1 hv2 hr hloc hτ hτ0 he' hQ'
  rw [hid]
  exact key

theorem propellerDistance_le_measureReal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) :
    propellerDistance A ≤ (γ).real (⋃ m, A m ∆ propeller u v σ m) := by
  have : Nonempty (Fin 3 ↪ Fin k) := ⟨σ⟩
  have hb : ∀ p : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}, 0 ≤ ⨅ σ' : Fin 3 ↪ Fin k,
        ∑ i, (γ).real (A i \ propeller p.1.1 p.1.2 σ' i) :=
    fun p ↦ le_ciInf fun σ' ↦ Finset.sum_nonneg fun i _ ↦ measureReal_nonneg
  refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hb p⟩ ⟨(u, v), hu, hv, huv⟩).trans ?_
  refine (ciInf_le ⟨0, by rintro _ ⟨σ', rfl⟩; exact Finset.sum_nonneg fun i _ ↦
    measureReal_nonneg⟩ σ).trans ?_
  have hP := (propeller_partition_value hu hv huv σ).1
  exact sum_measureReal_le_of_ae (fun i ↦ (hA.1 i).diff (hP.1 i))
    (MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m))
    (ae_sum_indicator_le_of_subset hA fun i x hx ↦
      ⟨hx.1, mem_iUnion.2 ⟨i, Set.mem_symmDiff.2 (Or.inl hx)⟩⟩)

end Orthonormal

theorem massOutsideThreeLargest_le_measureReal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) :
    massOutsideThreeLargest A ≤ (γ).real (⋃ j, A (σ j))ᶜ := by
  refine (ciInf_le ⟨0, by rintro _ ⟨J, rfl⟩; exact Finset.sum_nonneg fun i _ ↦
    measureReal_nonneg⟩ ⟨Finset.univ.map σ, by simp⟩).trans ?_
  have hE : MeasurableSet (⋃ j, A (σ j))ᶜ := (MeasurableSet.iUnion fun j ↦ hA.1 (σ j)).compl
  refine sum_measureReal_le_of_ae hA.1 hE ?_
  filter_upwards [hA.2] with x hx
  obtain ⟨a, ha, hau⟩ := hx
  have hle : ∑ i ∈ (Finset.univ.map σ)ᶜ, (A i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      ∑ i ∈ (Finset.univ.map σ)ᶜ, if i = a then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : x ∈ A i
      · rw [indicator_of_mem hi, ite_eq_left (hau i hi), Pi.one_apply]
      · rw [indicator_of_notMem hi]
        split_ifs <;> norm_num
  refine hle.trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with has
  · have hxE : x ∈ (⋃ j, A (σ j))ᶜ := by
      intro hU
      obtain ⟨j, hj⟩ := mem_iUnion.1 hU
      exact (Finset.mem_compl.1 has) (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hau _ hj⟩)
    rw [indicator_of_mem hxE, Pi.one_apply]
  · exact indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem rpow_three_halves_le {α y : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y)
    (h : α ^ 3 ≤ 40 * y ^ 2) : α ^ ((3 : ℝ) / 2) ≤ 7 * y := by
  have hs0 : 0 ≤ α ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hα _
  have hsq : (α ^ ((3 : ℝ) / 2)) ^ 2 = α ^ 3 := by
    rw [← Real.rpow_natCast (α ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hα,
      show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hs0 (mul_nonneg (by norm_num) hy) two_ne_zero, hsq]
  nlinarith [sq_nonneg y]

theorem nearPropellerStability_of (hP : PropellerEquality) :
    NearPropellerStability := by
  have hπ := pi_gt_three
  have hκM : 0 < exp (-5) / (4 * π) / 8 := by positivity
  have hκE : 0 < exp (-5) / (4 * π) / 4 := by positivity
  have hκE1 : exp (-5) / (4 * π) / 4 ≤ 1 := by
    have : exp (-5) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    rw [div_div, div_le_one (by positivity)]
    nlinarith
  obtain ⟨hφl, hφu⟩ := phi_zero_bounds
  have hφ0 := phi_pos 0
  obtain ⟨τE, hτE⟩ : ∃ τ : ℝ, τ = 1 / (2 ^ 26 + 2) / (64 * (1 + 2 ^ 26)) := ⟨_, rfl⟩
  have hτE0 : 0 < τE := by rw [hτE]; positivity
  have hτE1 : τE ≤ 1 := by rw [hτE]; norm_num
  obtain ⟨α₁, hα₁⟩ : ∃ a : ℝ,
      a = τE ^ 4 * (exp (-5) / (4 * π) / 4) ^ 4 / (1600 * 161280) := ⟨_, rfl⟩
  have hα₁0 : 0 < α₁ := by
    rw [hα₁]
    exact div_pos (mul_pos (pow_pos hτE0 4) (pow_pos hκE 4)) (by norm_num)
  have hα₁1 : α₁ ≤ 1 := by
    rw [hα₁, div_le_one (by norm_num)]
    have h1 : τE ^ 4 ≤ 1 := pow_le_one₀ hτE0.le hτE1
    have h2 : (exp (-5) / (4 * π) / 4) ^ 4 ≤ 1 := pow_le_one₀ hκE.le hκE1
    have := (mul_le_of_le_one_left (pow_nonneg hκE.le 4) h1).trans h2
    linarith
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℝ, L = exp (-5) / (4 * π) / 4 * α₁ ^ 2 / 7 := ⟨_, rfl⟩
  have hL₁0 : 0 < L₁ := by
    rw [hL₁]
    exact div_pos (mul_pos hκE (pow_pos hα₁0 2)) (by norm_num)
  have hL₁3 : 0 < L₁ / 3 := div_pos hL₁0 (by norm_num)
  obtain ⟨δK, hδK, hK⟩ := exists_propeller_near_of_near_maximal hP hL₁3
  obtain ⟨εR, hεR⟩ : ∃ ε : ℝ, ε = 1 / (2 ^ 26 + 2) * (exp (-5) / (4 * π) / 8) /
      (8 * (1 + 2 ^ 26) * 32 * 25 * 63) := ⟨_, rfl⟩
  have hεR0 : 0 < εR := by rw [hεR]; positivity
  have hεRne := hεR0.ne'
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = √(255 / (8 * εR)) := ⟨_, rfl⟩
  have hεR8 : 0 < 255 / (8 * εR) := div_pos (by norm_num) (mul_pos (by norm_num) hεR0)
  have hR0 : 0 < R := by rw [hR]; exact Real.sqrt_pos.2 hεR8
  have hRne := hR0.ne'
  have hR2 : R ^ 2 = 255 / (8 * εR) := by rw [hR]; exact Real.sq_sqrt hεR8.le
  have hexp : (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)) *
      (63 / (exp (-5) / (4 * π) / 8)))) ≤ 1 / (2 ^ 26 + 2) / 8 := by
    have e1 : 8 / 255 * R ^ 2 = εR⁻¹ := by
      rw [hR2]
      ring
    have h1 : exp (-(8 / 255 * R ^ 2)) ≤ εR := by
      rw [e1, exp_neg, inv_le_comm₀ (exp_pos _) hεR0]
      have := add_one_le_exp εR⁻¹
      linarith
    have hκMne := hκM.ne'
    have h2 : (1 + 2 ^ 26) * (32 * (25 * εR * (63 / (exp (-5) / (4 * π) / 8)))) =
        1 / (2 ^ 26 + 2) / 8 := by
      rw [hεR]
      field_simp
    calc (1 + 2 ^ 26) * (32 * (25 * exp (-(8 / 255 * R ^ 2)) *
          (63 / (exp (-5) / (4 * π) / 8)))) ≤
        (1 + 2 ^ 26) * (32 * (25 * εR * (63 / (exp (-5) / (4 * π) / 8)))) := by gcongr
      _ = 1 / (2 ^ 26 + 2) / 8 := h2
  obtain ⟨CQ, hCQ⟩ : ∃ C : ℝ,
      C = 2 / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8))) := ⟨_, rfl⟩
  have hCQ0 : 0 < CQ := by rw [hCQ]; positivity
  obtain ⟨ρ₁, hρ₁⟩ : ∃ r : ℝ, r = min (1 / 16) (min (L₁ / 6) (min (1 / (2 ^ 26 + 2) / (4 * CQ))
      (1 / (2 ^ 26 + 2) * phi 0 / (32 * R)))) := ⟨_, rfl⟩
  have hρ₁0 : 0 < ρ₁ := by
    rw [hρ₁]
    exact lt_min (by norm_num) (lt_min (div_pos hL₁0 (by norm_num))
      (lt_min (div_pos (by norm_num) (mul_pos (by norm_num) hCQ0))
        (div_pos (mul_pos (by norm_num) hφ0) (mul_pos (by norm_num) hR0))))
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = 63 / (exp (-5) / (4 * π) / 8) + 7 / (exp (-5) / (4 * π) / 4) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨min δK (L₁ / 3), 1 / (2 ^ 26 + 2) / 2 / X, ρ₁, lt_min hδK hL₁3,
    div_pos (by norm_num) hX0, hρ₁0, ?_⟩
  intro d k ρ A u v σ hd hk hρ hA hu hv huv hF
  have hρa : |ρ| ≤ 1 / 16 := hρ.trans (by rw [hρ₁]; exact min_le_left _ _)
  have hρb : |ρ| ≤ L₁ / 6 :=
    hρ.trans (by rw [hρ₁]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hρc : |ρ| ≤ 1 / (2 ^ 26 + 2) / (4 * CQ) := hρ.trans (by
    rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρd : |ρ| ≤ 1 / (2 ^ 26 + 2) * phi 0 / (32 * R) := hρ.trans (by
    rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ1 : |ρ| ≤ 1 := by linarith
  have hρR' : |ρ| * R ≤ 1 / (2 ^ 26 + 2) * phi 0 / 32 := by
    calc |ρ| * R ≤ 1 / (2 ^ 26 + 2) * phi 0 / (32 * R) * R :=
          mul_le_mul_of_nonneg_right hρd hR0.le
      _ = 1 / (2 ^ 26 + 2) * phi 0 / 32 := by
          field_simp
  have hρR : |ρ| * R ≤ 1 := by
    have : 1 / (2 ^ 26 + 2) * phi 0 ≤ phi 0 := mul_le_of_le_one_left hφ0.le (by norm_num)
    linarith
  have hτ : 16 * (|ρ| * R) / phi 0 ≤ 1 / (2 ^ 26 + 2) / 2 := by
    rw [div_le_iff₀ hφ0]
    linarith
  have hQ : 2 * |ρ| / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8))) ≤
      1 / (2 ^ 26 + 2) / 4 := by
    have e : 2 * |ρ| / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8))) =
        CQ * |ρ| := by
      rw [hCQ]
      ring
    rw [e]
    have h := mul_le_mul_of_nonneg_left hρc hCQ0.le
    have e2 : CQ * (1 / (2 ^ 26 + 2) / (4 * CQ)) = 1 / (2 ^ 26 + 2) / 4 := by
      have := hCQ0.ne'
      field_simp
    linarith
  have hFle : 9 / (8 * π) - δK ≤ ∑ l, ‖moment (A l)‖ ^ 2 := by
    have := min_le_left δK (L₁ / 3)
    linarith
  have hδL : 9 / (8 * π) - L₁ / 3 < ∑ l, ‖moment (A l)‖ ^ 2 := by
    have := min_le_right δK (L₁ / 3)
    linarith
  obtain ⟨u', v', σ', hu', hv', huv', hmin⟩ :=
    exists_nearest_propeller hd hk (fun m ↦ moment (A m))
  obtain ⟨u₀, v₀, σ₀, hu₀, hv₀, huv₀, hp₀⟩ := hK d k A hA hd hFle
  have hp : ∑ m, ‖moment (A m) - moment (propeller u' v' σ' m)‖ ^ 2 ≤ L₁ / 3 :=
    (hmin u₀ v₀ σ₀ hu₀ hv₀ huv₀).trans hp₀
  have hid := noiseStabilitySlope_propeller_sub hu' hv' huv' hA.1 σ' hρ1
  have hQb := abs_noiseStabilityRemainder_le_loss hu' hv' huv' hA σ' hρa
  have hL0 : 0 ≤ ∫ x, propellerLoss ρ u' v' σ' A x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_nonneg_of_ae ((ae_propellerLoss_bounds hu' hv' huv' hA σ'
      (by linarith)).mono fun x hx ↦ hx.1)
  have hQ' := hQb.trans (mul_le_mul_of_nonneg_right hQ hL0)
  have hJ1 := abs_le.1 (abs_noiseStabilitySlope_sub_le
    (propeller_partition_value hu' hv' huv' σ').1 hρ1)
  rw [(propeller_partition_value hu' hv' huv' σ').2] at hJ1
  have hJ2 := abs_le.1 (abs_noiseStabilitySlope_sub_le hA hρ1)
  have hLL : ∫ x, propellerLoss ρ u' v' σ' A x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ L₁ := by
    have := le_abs_self (noiseStabilityRemainder ρ A (propeller u' v' σ'))
    have hc4 : 1 / (2 ^ 26 + 2) / 4 * ∫ x, propellerLoss ρ u' v' σ' A x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        ∫ x, propellerLoss ρ u' v' σ' A x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
      mul_le_of_le_one_left hL0 (by norm_num)
    linarith [hJ1.2, hJ2.1]
  have hcube := measureReal_compl_cube_le hu' hv' huv' hA σ' hρa
  have hα0 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ :=
    measureReal_nonneg
  have hwα := mul_le_of_cube_le hα0 hL0 hκE hτE0 (by rw [← hα₁]; exact hα₁1) hcube
    (by rw [← hα₁, ← hL₁]; exact hLL)
  have hw0 : 0 ≤ √(√(161280 *
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3)) :=
    Real.sqrt_nonneg _
  have hwE : 161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3 ≤
      √(√(161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3)) ^ 4 := by
    have e1 := Real.sq_sqrt (Real.sqrt_nonneg
      (161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3))
    have e2 := Real.sq_sqrt (show (0 : ℝ) ≤
      161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3 from
        mul_nonneg (by norm_num) (pow_nonneg hα0 3))
    refine le_of_eq ?_
    calc 161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3 =
        (√(√(161280 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          (⋃ j, A (σ' j))ᶜ ^ 3)) ^ 2) ^ 2 := by rw [e1, e2]
      _ = _ := by ring
  have hτK : (1 + 2 ^ 26) * 8 * τE = 1 / (2 ^ 26 + 2) / 8 := by
    rw [hτE]
    norm_num
  have hE : (1 + 2 ^ 26) * (8 * (√(√(161280 *
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ ^ 3)) *
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (⋃ j, A (σ' j))ᶜ)) ≤
      1 / (2 ^ 26 + 2) / 8 * ∫ x, propellerLoss ρ u' v' σ' A x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    calc _ ≤ (1 + 2 ^ 26) * (8 * (τE * ∫ x, propellerLoss ρ u' v' σ' A x
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwα (by norm_num)) (by norm_num)
      _ = ((1 + 2 ^ 26) * 8 * τE) * ∫ x, propellerLoss ρ u' v' σ' A x
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by ring
      _ = _ := by rw [hτK]
  have hgap := gap_of_nearest hu' hv' huv' hd hA σ' hmin hρa hR0.le hρR hτ hw0 hwE hE hexp hQ
  rw [noiseStabilitySlope_propeller_eq hu hv huv hu' hv' huv' σ σ' ρ]
  have hD0 := propellerDistance_nonneg hd hk A
  have hD := propellerDistance_le_measureReal hu' hv' huv' hA σ'
  have hM2 := measureReal_symmDiff_sq_le hu' hv' huv' hA σ' hρa
  have hD2 := (pow_le_pow_left₀ hD0 hD 2).trans hM2
  have hpow := (Real.rpow_le_rpow (massOutsideThreeLargest_nonneg hk A)
    (massOutsideThreeLargest_le_measureReal hA σ') (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans
    (rpow_three_halves_le hα0 (div_nonneg hL0 hκE.le) hcube)
  have hsum : propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2) ≤
      X * ∫ x, propellerLoss ρ u' v' σ' A x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    calc _ ≤ 63 / (exp (-5) / (4 * π) / 8) * ∫ x, propellerLoss ρ u' v' σ' A x
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) + 7 * ((∫ x, propellerLoss ρ u' v' σ' A x
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / (exp (-5) / (4 * π) / 4)) :=
          add_le_add hD2 hpow
      _ = _ := by rw [hX]; ring
  calc 1 / (2 ^ 26 + 2) / 2 / X *
        (propellerDistance A ^ 2 + massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) ≤
      1 / (2 ^ 26 + 2) / 2 / X * (X * ∫ x, propellerLoss ρ u' v' σ' A x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        mul_le_mul_of_nonneg_left hsum (div_pos (by norm_num) hX0).le
    _ = 1 / (2 ^ 26 + 2) / 2 * ∫ x, propellerLoss ρ u' v' σ' A x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hX0.ne']
    _ ≤ _ := hgap

theorem propellerStability_of (hP : PropellerEquality) :
    Statements.PropellerStability :=
  propellerStability_of_near (nearPropellerStability_of hP)

end B0172
