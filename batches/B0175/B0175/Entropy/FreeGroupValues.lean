module

public import B0175.Entropy.FreeEveryValue
public import B0175.Entropy.ThreeValues

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

variable (S : Lueck.Setting)

theorem recodedWeight_pos {T : Set ℕ} {k : ℕ} (hk : k ∈ T) : 0 < recodedWeight S T k := by
  simp only [recodedWeight, ite_eq_left hk]
  exact mul_pos (log_q_pos S)
    ((div_pos one_pos (index_K_pos S _)).trans_le (inv_index_le_solutionDensity S _))

theorem recodedWeight_of_notMem {T : Set ℕ} {k : ℕ} (hk : k ∉ T) : recodedWeight S T k = 0 := by
  simp [recodedWeight, hk]

theorem recodedWeight_of_mem {T T' : Set ℕ} {k : ℕ} (hk : k ∈ T) (hk' : k ∈ T') :
    recodedWeight S T k = recodedWeight S T' k := by
  simp [recodedWeight, hk, hk']

noncomputable abbrev schreierRank : ℕ := Nat.card (SchreierBasis S)

noncomputable def schreierBasisEquiv :
    FreeGroup (Fin (schreierRank S)) ≃* FreeGroup (SchreierBasis S) :=
  FreeGroup.freeGroupCongr (Finite.equivFin (SchreierBasis S)).symm

noncomputable def freeSchreierMap : FreeGroup (Fin (schreierRank S)) →* ExtendedGroup S :=
  (schreierMap S).comp (schreierBasisEquiv S).toMonoidHom

theorem freeSchreierMap_injective : Function.Injective (freeSchreierMap S) :=
  (schreierMap_injective S).comp (schreierBasisEquiv S).injective

theorem mem_range_freeSchreierMap {x : ExtendedGroup S} (hx : x ∈ (schreierMap S).range) :
    x ∈ (freeSchreierMap S).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(schreierBasisEquiv S).symm y, ?_⟩
  simp only [freeSchreierMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]

theorem positionEmbedding_mem_range_freeSchreierMap (s : FreeGroup (Fin 2)) (h : S.G)
    (hh : h ∈ S.H) : positionEmbedding S s h ∈ (freeSchreierMap S).range :=
  mem_range_freeSchreierMap S (positionEmbedding_mem_range_schreierMap S s hh)

theorem inr_mem_range_freeSchreierMap (e : FreeGroup (Fin 2)) :
    (Monoid.Coprod.inr e : ExtendedGroup S) ∈ (freeSchreierMap S).range :=
  mem_range_freeSchreierMap S (inr_mem_range_schreierMap S e)

theorem baseProjection_freeSchreierMap_mem (g : FreeGroup (Fin (schreierRank S))) :
    baseProjection S (freeSchreierMap S g) ∈ S.H :=
  baseProjection_schreierMap_mem S _

variable {S} {Γ : Type*} [Group Γ] {θ : Γ →* ExtendedGroup S} (hθ : Function.Injective θ)
  (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)

theorem tendsto_lower_recodedWeight (T : Set ℕ) (k : ℕ) :
    Tendsto (fun j => Real.log (Nat.card (recodedLowerApproximant
      (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
      (positionLift_injective hθ hpos k) (transversalCoordinates S) (levelIndex S k) j)) /
        (((depthChain S (subseriesDepth S T) j).comap θ).subgroupOf
          (freePosition hθ hpos k)).index) atTop (𝓝 (recodedWeight S T k)) := by
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).Normal :=
    fun j => (depthChain_normal S _ j).comap θ
  have hδf := isDepthFunction_subseriesDepth S T
  have hc := comap_positionLift_depthChain hθ hpos T k
  by_cases hk : k ∈ T
  · simp only [recodedWeight, ite_eq_left hk]
    exact tendsto_lower_recoded_of_eventually_eq (positionLift_injective hθ hpos k) _ hc
      (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
      (tendsto_solutionDensity S _)
  · simp only [recodedWeight, ite_eq_right hk]
    exact tendsto_lower_recoded_of_tendsto_atTop (positionLift_injective hθ hpos k) _ hc _
      (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))

theorem tendsto_upper_recodedWeight (T : Set ℕ) (k : ℕ) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints (freePosition hθ hpos k)
      ((depthChain S (subseriesDepth S T) j).comap θ)
      (finiteTypeSubshift (freePosition hθ hpos k)
        (recodedGridWindow (positionLift_injective hθ hpos k))
        (recodedGridPattern (positionLift_injective hθ hpos k) (transversalCoordinates S))))) /
        (((depthChain S (subseriesDepth S T) j).comap θ).subgroupOf
          (freePosition hθ hpos k)).index) atTop (𝓝 (recodedWeight S T k)) := by
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).Normal :=
    fun j => (depthChain_normal S _ j).comap θ
  have hδf := isDepthFunction_subseriesDepth S T
  have hc := comap_positionLift_depthChain hθ hpos T k
  by_cases hk : k ∈ T
  · simp only [recodedWeight, ite_eq_left hk]
    exact tendsto_upper_recoded_of_eventually_eq (positionLift_injective hθ hpos k) _ hc
      (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
      (tendsto_solutionDensity S _)
  · simp only [recodedWeight, ite_eq_right hk]
    exact tendsto_upper_recoded_of_tendsto_atTop (positionLift_injective hθ hpos k) _ hc
      (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))

theorem soficEntropy_firstCoordinates_freeLimitSubshift_eq
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) (T : Set ℕ) (K : ℕ)
    {μ : Measure (Γ → ℕ → ZMod S.p)} [IsProbabilityMeasure μ]
    (hμX : μ (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) = 1)
    (hinv : ∀ y ∈ freeLimitSubshift hθ hpos, μ.map (· + y) = μ) :
    soficMeasureEntropy (μ.map (firstCoordinates (K * transversalRank S)))
        (fun j => (depthChain S (subseriesDepth S T) j).comap θ) =
        ((∑ k : Fin K, recodedWeight S T k : ℝ) : EReal) ∧
      soficTopologicalEntropy (firstCoordinates (K * transversalRank S) ''
        (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)))
        (fun j => (depthChain S (subseriesDepth S T) j).comap θ) =
        ((∑ k : Fin K, recodedWeight S T k : ℝ) : EReal) := by
  have : ∀ k, Infinite (Γ ⧸ freePosition hθ hpos k) := infinite_quotient_freePosition hθ hpos hE
  have hres := isResidualChain_comap_depthChain hθ T
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).Normal := hres.1
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).FiniteIndex := hres.2.1
  have hφ := positionLift_injective hθ hpos
  have hc := comap_positionLift_depthChain hθ hpos T
  have h1 : ((∑ k : Fin K, recodedWeight S T k : ℝ) : EReal) ≤
      soficMeasureEntropy (μ.map (firstCoordinates (K * transversalRank S)))
        (fun j => (depthChain S (subseriesDepth S T) j).comap θ) := by
    refine sum_le_soficMeasureEntropy_productSubshift (transversalRank_pos S)
      (L := freePosition hθ hpos) (Y := freeLimitFactor hθ hpos) ?_ ?_
      (fun j k => recodedLowerApproximant
        (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
        (hφ k) (transversalCoordinates S) (levelIndex S k) j)
      ?_ ?_ ?_ ?_ ?_ (recodedWeight S T) ?_ K
    · exact fun k l₀ y hy => shift_mem_recodedLimitFactor (hφ k) _ _ l₀ hy
    · exact fun k g hg => eventually_notMem_freePosition_sup hθ hpos hH T k hg
    · exact fun j k l₀ y hy => shift_mem_recodedLowerApproximant (hφ k) _ _ j l₀ hy
    · exact fun j k y hy m hm l =>
        periodic_of_mem_recodedLowerApproximant (hφ k) _ (fun j => hc k j) _ j hy m hm l
    · exact fun k F => image_restrict_recodedLowerApproximant_eventually (hφ k) _
        (eventually_levelIndex_le_chainDepth S T k) F
    · exact hμX
    · exact hinv
    · exact fun k => tendsto_lower_recodedWeight hθ hpos T k
  have h2 : soficTopologicalEntropy (firstCoordinates (K * transversalRank S) ''
      (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)))
        (fun j => (depthChain S (subseriesDepth S T) j).comap θ) ≤
        ((∑ k : Fin K, recodedWeight S T k : ℝ) : EReal) := by
    refine soficTopologicalEntropy_productSubshift_le (transversalRank_pos S)
      (freePosition hθ hpos) (fun k => recodedGridWindow (hφ k))
      (fun k => recodedGridPattern (hφ k) (transversalCoordinates S))
      (freeLimitFactor hθ hpos) ?_ _ (recodedWeight S T) ?_ K
    · exact fun k => recodedLimitFactor_subset_finiteTypeSubshift (hφ k) _ _
    · exact fun k => tendsto_upper_recodedWeight hθ hpos T k
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) (K * transversalRank S)
  have : IsProbabilityMeasure (μ.map (firstCoordinates (K * transversalRank S))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hX' : (μ.map (firstCoordinates (K * transversalRank S)))
      (firstCoordinates (K * transversalRank S) ''
        (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hμX]
    exact (measure_mono (Set.subset_preimage_image _ _)).trans
      (Measure.le_map_apply hm.aemeasurable _)
  have h3 := soficMeasureEntropy_le_soficTopologicalEntropy hX'
    (c := fun j => (depthChain S (subseriesDepth S T) j).comap θ) fun j => inferInstance
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

theorem recodedWeight_sum_two (T : Set ℕ) :
    ∑ k : Fin 2, recodedWeight S T k = recodedWeight S T 0 + recodedWeight S T 1 := by
  simp [Fin.sum_univ_two]

theorem three_values_of_free [Countable Γ]
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) :
    ∃ (μ : Measure (Γ → Fin (2 * transversalRank S) → ZMod S.p)) (a₁ a₂ : ℝ),
      IsClosed ((freeLimitSubshift hθ hpos).map (truncation Γ (2 * transversalRank S)) :
        Set (Γ → Fin (2 * transversalRank S) → ZMod S.p)) ∧
      (∀ g : Γ, ∀ x ∈ (freeLimitSubshift hθ hpos).map (truncation Γ (2 * transversalRank S)),
        (fun h => x (g⁻¹ * h)) ∈
          (freeLimitSubshift hθ hpos).map (truncation Γ (2 * transversalRank S))) ∧
      IsProbabilityMeasure μ ∧
      μ ((freeLimitSubshift hθ hpos).map (truncation Γ (2 * transversalRank S)) :
        Set (Γ → Fin (2 * transversalRank S) → ZMod S.p)) = 1 ∧
      (∀ y ∈ (freeLimitSubshift hθ hpos).map (truncation Γ (2 * transversalRank S)),
        μ.map (fun x => x + y) = μ) ∧
      (∀ g : Γ, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧ 0 < a₁ ∧ a₁ < a₂ ∧
      ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ soficMeasureEntropy μ c = a ∧
        soficTopologicalEntropy ((freeLimitSubshift hθ hpos).map
          (truncation Γ (2 * transversalRank S)) :
            Set (Γ → Fin (2 * transversalRank S) → ZMod S.p)) c = a := by
  set n := 2 * transversalRank S with hn_def
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (freeLimitSubshift hθ hpos)
    (isClosed_freeLimitSubshift hθ hpos)
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
  have hcoe : ((freeLimitSubshift hθ hpos).map (truncation Γ n) :
      Set (Γ → Fin n → ZMod S.p)) =
        firstCoordinates n '' (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) := by
    rw [AddSubgroup.coe_map]
    rfl
  have hw0 : 0 < recodedWeight S {0} 0 := recodedWeight_pos S (Set.mem_singleton 0)
  have hw1 : 0 < recodedWeight S {0, 1} 1 := recodedWeight_pos S (by simp)
  refine ⟨μ.map (firstCoordinates n), recodedWeight S {0} 0,
    recodedWeight S {0} 0 + recodedWeight S {0, 1} 1, ?_, ?_, ?_, ?_, ?_, ?_, hw0,
    by linarith, ?_⟩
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
      hc (n := n) (by omega)
    rw [Measure.map_apply hm hmeas, hpre]
    exact measure_eq_zero_of_relIndex_eq_zero hinv
      (measurableSet_coordinateShiftFixedPoints S g n) h0
  · intro a ha
    have key : ∀ T : Set ℕ, ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧
        soficMeasureEntropy (μ.map (firstCoordinates n)) c =
          ((recodedWeight S T 0 + recodedWeight S T 1 : ℝ) : EReal) ∧
        soficTopologicalEntropy ((freeLimitSubshift hθ hpos).map (truncation Γ n) :
          Set (Γ → Fin n → ZMod S.p)) c =
          ((recodedWeight S T 0 + recodedWeight S T 1 : ℝ) : EReal) := by
      intro T
      have h := soficEntropy_firstCoordinates_freeLimitSubshift_eq hθ hpos hE hH T 2 hμX hinv
      refine ⟨_, isResidualChain_comap_depthChain hθ T, hasPowerIndex_comap_depthChain T,
        ?_, ?_⟩
      · rw [← recodedWeight_sum_two]
        exact h.1
      · rw [hcoe, ← recodedWeight_sum_two]
        exact h.2
    rcases ha with rfl | rfl | rfl
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key ∅
      have e0 : recodedWeight S ∅ 0 = 0 := recodedWeight_of_notMem S (by simp)
      have e1 : recodedWeight S ∅ 1 = 0 := recodedWeight_of_notMem S (by simp)
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, e0, e1, add_zero]
      · rw [h2, e0, e1, add_zero]
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key {0}
      have e1 : recodedWeight S {0} 1 = 0 := recodedWeight_of_notMem S (by simp)
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, e1, add_zero]
      · rw [h2, e1, add_zero]
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key {0, 1}
      have e0 : recodedWeight S {0, 1} 0 = recodedWeight S {0} 0 :=
        recodedWeight_of_mem S (by simp) (Set.mem_singleton 0)
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, e0]
      · rw [h2, e0]

theorem haar_entropy_every_value_free_group (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, HasFullHaarEntropyRange p (FreeGroup (Fin r)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  have hθ := freeSchreierMap_injective (Lueck.Setting.ofPrime p)
  have hpos := positionEmbedding_mem_range_freeSchreierMap (Lueck.Setting.ofPrime p)
  obtain ⟨μ, hμ, hμX, hinv, hfree, hval⟩ := every_value_of_free hθ hpos
    (inr_mem_range_freeSchreierMap _) (baseProjection_freeSchreierMap_mem _)
  exact ⟨schreierRank (Lueck.Setting.ofPrime p), freeLimitSubshift hθ hpos, μ,
    isClosed_freeLimitSubshift hθ hpos, fun g x hx => shift_mem_freeLimitSubshift hθ hpos g hx,
    hμ, hμX, hinv, hfree, hval⟩

theorem haar_entropy_three_values_free_group :
  ∀ p : ℕ, p.Prime → ∃ (r n : ℕ) (X : AddSubgroup (FreeGroup (Fin r) → Fin n → ZMod p))
    (μ : Measure (FreeGroup (Fin r) → Fin n → ZMod p)) (a₁ a₂ : ℝ),
    IsClosed (X : Set (FreeGroup (Fin r) → Fin n → ZMod p)) ∧
    (∀ g : FreeGroup (Fin r), ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
    μ (X : Set (FreeGroup (Fin r) → Fin n → ZMod p)) = 1 ∧
    (∀ y ∈ X, μ.map (fun x => x + y) = μ) ∧
    (∀ g : FreeGroup (Fin r), g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧ 0 < a₁ ∧ a₁ < a₂ ∧
    ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ soficMeasureEntropy μ c = a ∧
      soficTopologicalEntropy (X : Set (FreeGroup (Fin r) → Fin n → ZMod p)) c = a := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have : Countable (FreeGroup (Fin (schreierRank (Lueck.Setting.ofPrime p)))) := countable_of_fg
  have hθ := freeSchreierMap_injective (Lueck.Setting.ofPrime p)
  have hpos := positionEmbedding_mem_range_freeSchreierMap (Lueck.Setting.ofPrime p)
  obtain ⟨μ, a₁, a₂, hcl, hsh, hμ, hμX, hinv, hfree, ha₁, ha₁₂, hval⟩ :=
    three_values_of_free hθ hpos (inr_mem_range_freeSchreierMap _)
      (baseProjection_freeSchreierMap_mem _)
  exact ⟨schreierRank (Lueck.Setting.ofPrime p), _, _, μ, a₁, a₂, hcl, hsh, hμ, hμX, hinv, hfree,
    ha₁, ha₁₂, hval⟩

end B0175
