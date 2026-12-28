module

public import B0175.Entropy.FreeGroupValues

@[expose] public section

namespace B0175

open B0080 MeasureTheory Lueck

variable (S : Lueck.Setting) {Γ : Type} [Group Γ] [Countable Γ]

theorem haar_entropy_sums_of_comap {θ : ExtendedGroup S →* Γ} (hθ : Function.Injective θ)
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range) :
    RealizesHaarEntropySums S.p Γ := by
  refine ⟨_, levelWeight S, finrank_pos S, levelWeight_pos S, tendsto_levelWeight S,
    not_summable_levelWeight S, fun m hm' => ?_⟩
  set n := m * Module.finrank (ZMod S.p) S.F with hn_def
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (limitSubshift S hθ)
    (isClosed_limitSubshift S hθ)
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
  have hcoe : ((limitSubshift S hθ).map (truncation Γ n) : Set (Γ → Fin n → ZMod S.p)) =
      firstCoordinates n '' (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) := by
    rw [AddSubgroup.coe_map]
    rfl
  have hn : Module.finrank (ZMod S.p) S.F ≤ n := Nat.le_mul_of_pos_left _ hm'
  refine ⟨(limitSubshift S hθ).map (truncation Γ n), μ.map (firstCoordinates n),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact ((isClosed_limitSubshift S hθ).isCompact.image
      (continuous_firstCoordinates n)).isClosed
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, shift_mem_limitSubshift S hθ g hx, rfl⟩
  · exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · have : IsProbabilityMeasure (μ.map (firstCoordinates n)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    rw [hcoe]
    refine le_antisymm prob_le_one ?_
    rw [← hμX]
    exact (measure_mono (Set.subset_preimage_image _ _)).trans
      (Measure.le_map_apply hm.aemeasurable _)
  · rintro _ ⟨y, hy, rfl⟩
    have hadd : Measurable fun x : Γ → Fin n → ZMod S.p => x + truncation Γ n y :=
      (continuous_add_const _).measurable
    have hadd' : Measurable fun x : Γ → ℕ → ZMod S.p => x + y :=
      (continuous_add_const _).measurable
    rw [Measure.map_map hadd hm]
    have e : (fun x => x + truncation Γ n y) ∘ firstCoordinates n =
        firstCoordinates n ∘ fun x => x + y := rfl
    rw [e, ← Measure.map_map hm hadd', hinv y hy]
  · intro g hg
    have hpre : firstCoordinates n ⁻¹' {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
        (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun h h' i => congrFun (h h') i, fun h h' => funext (h h')⟩
    have hmeas : MeasurableSet {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} := by
      have e : {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
          ⋂ h, ⋂ i : Fin n, {x | x (g⁻¹ * h) i = x h i} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun hx h i => congrFun (hx h) i, fun hx h => funext (hx h)⟩
      rw [e]
      exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply _))
          ((measurable_pi_apply i).comp (measurable_pi_apply _))
    rw [Measure.map_apply hm hmeas, hpre]
    exact measure_eq_zero_of_relIndex_eq_zero hinv
      (measurableSet_coordinateShiftFixedPoints S g n)
      (relIndex_coordinateShiftFixedPoints S hθ hg hn)
  · intro T
    obtain ⟨c, hc, hcp, h₁, h₂⟩ := soficEntropy_firstCoordinates_of_comap S hθ hchain hμX hinv T m
    refine ⟨c, hc, hcp, h₁, ?_⟩
    rw [hcoe]
    exact h₂

theorem haar_entropy_sums_of_free {θ : Γ →* ExtendedGroup S} (hθ : Function.Injective θ)
    (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) :
    RealizesHaarEntropySums S.p Γ := by
  refine ⟨_, fun k => Real.log S.q * solutionDensity S (levelIndex S k),
    transversalRank_pos S, ?_, tendsto_log_q_mul_solutionDensity S,
    not_summable_log_q_mul_solutionDensity S, fun m hm' => ?_⟩
  · intro k
    exact mul_pos (log_q_pos S)
      ((div_pos one_pos (index_K_pos S _)).trans_le (inv_index_le_solutionDensity S _))
  set n := m * transversalRank S with hn_def
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (freeLimitSubshift hθ hpos)
    (isClosed_freeLimitSubshift hθ hpos)
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
  have hcoe : ((freeLimitSubshift hθ hpos).map (truncation Γ n) :
      Set (Γ → Fin n → ZMod S.p)) =
        firstCoordinates n '' (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) := by
    rw [AddSubgroup.coe_map]
    rfl
  have hn : transversalRank S ≤ n := Nat.le_mul_of_pos_left _ hm'
  refine ⟨(freeLimitSubshift hθ hpos).map (truncation Γ n), μ.map (firstCoordinates n),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact ((isClosed_freeLimitSubshift hθ hpos).isCompact.image
      (continuous_firstCoordinates n)).isClosed
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, shift_mem_freeLimitSubshift hθ hpos g hx, rfl⟩
  · exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · have : IsProbabilityMeasure (μ.map (firstCoordinates n)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    rw [hcoe]
    refine le_antisymm prob_le_one ?_
    rw [← hμX]
    exact (measure_mono (Set.subset_preimage_image _ _)).trans
      (Measure.le_map_apply hm.aemeasurable _)
  · rintro _ ⟨y, hy, rfl⟩
    have hadd : Measurable fun x : Γ → Fin n → ZMod S.p => x + truncation Γ n y :=
      (continuous_add_const _).measurable
    have hadd' : Measurable fun x : Γ → ℕ → ZMod S.p => x + y :=
      (continuous_add_const _).measurable
    rw [Measure.map_map hadd hm]
    have e : (fun x => x + truncation Γ n y) ∘ firstCoordinates n =
        firstCoordinates n ∘ fun x => x + y := rfl
    rw [e, ← Measure.map_map hm hadd', hinv y hy]
  · intro g hg
    have hpre : firstCoordinates n ⁻¹' {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
        (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun h h' i => congrFun (h h') i, fun h h' => funext (h h')⟩
    have hmeas : MeasurableSet {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} := by
      have e : {x : Γ → Fin n → ZMod S.p | ∀ h, x (g⁻¹ * h) = x h} =
          ⋂ h, ⋂ i : Fin n, {x | x (g⁻¹ * h) i = x h i} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun hx h i => congrFun (hx h) i, fun hx h => funext (hx h)⟩
      rw [e]
      exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply _))
          ((measurable_pi_apply i).comp (measurable_pi_apply _))
    obtain ⟨c, hc⟩ := exists_conj_notMem_freePosition hθ hpos hE g hg
    have := infinite_freeLimitFactor hθ hpos 0
    have h0 := relIndex_coordinateShiftFixedPoints_productSubshift (A := ZMod S.p)
      (d := transversalRank S) (L := freePosition hθ hpos) (Y := freeLimitFactor hθ hpos)
      (fun l₀ y hy => shift_mem_recodedLimitFactor (positionLift_injective hθ hpos 0) _ _ l₀ hy)
      hc (n := n) hn
    rw [Measure.map_apply hm hmeas, hpre]
    exact measure_eq_zero_of_relIndex_eq_zero hinv
      (measurableSet_coordinateShiftFixedPoints S g n) h0
  · intro T
    have h := soficEntropy_firstCoordinates_freeLimitSubshift_eq hθ hpos hE hH T m hμX hinv
    refine ⟨_, isResidualChain_comap_depthChain hθ T, hasPowerIndex_comap_depthChain T, h.1, ?_⟩
    rw [hcoe]
    exact h.2

theorem haar_entropy_sums : Statements.HaarEntropySums := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let D := Lueck.Setting.ofPrime p
  constructor
  · obtain ⟨G, _, θ, hFG, hT, hθ, hchain⟩ := kazhdan_embedding p hp (ExtendedGroup D)
    have : Countable G := countable_of_fg
    exact ⟨G, inferInstance, hFG, hT, haar_entropy_sums_of_comap D hθ hchain⟩
  · have : Countable (FreeGroup (Fin (schreierRank D))) := countable_of_fg
    exact ⟨schreierRank D, haar_entropy_sums_of_free D (freeSchreierMap_injective D)
      (positionEmbedding_mem_range_freeSchreierMap D) (inr_mem_range_freeSchreierMap D)
      (baseProjection_freeSchreierMap_mem D)⟩

end B0175
