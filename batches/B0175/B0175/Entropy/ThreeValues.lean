module

public import B0175.Entropy.KazhdanEveryValue

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

noncomputable def coordinateShiftFixedPoints {Λ : Type*} [Group Λ] (g : Λ) (A : Type*)
    [AddCommGroup A] (n : ℕ) : AddSubgroup (Λ → ℕ → A) where
  carrier := {x | ∀ h, ∀ i : Fin n, x (g⁻¹ * h) i = x h i}
  add_mem' hx hy h i := by simp [hx h i, hy h i]
  zero_mem' _ _ := rfl
  neg_mem' hx h i := by simp [hx h i]

variable (S : Lueck.Setting) {Γ : Type*} [Group Γ] {θ : ExtendedGroup S →* Γ}
  (hθ : Function.Injective θ)

theorem eq_zero_of_cosetConfiguration_mem_coordinate {g c : Γ} {n : ℕ}
    (hn : Module.finrank (ZMod S.p) S.F ≤ n) (hc : c⁻¹ * g * c ∉ positionSubgroup S θ 0) {y}
    (hy : cosetConfiguration S θ c y ∈ coordinateShiftFixedPoints g (ZMod S.p) n) : y = 0 := by
  funext l t
  have h : cosetConfiguration S θ c y (g⁻¹ * (g * (c * l))) t =
      cosetConfiguration S θ c y (g * (c * l)) t := hy (g * (c * l)) ⟨t, lt_of_lt_of_le t.2 hn⟩
  rw [inv_mul_cancel_left, cosetConfiguration_apply_mem] at h
  rw [h, cosetConfiguration_apply_notMem]
  · rfl
  · intro hm
    apply hc
    have := mul_mem hm (inv_mem l.2)
    simpa [mul_assoc] using this

theorem measurableSet_coordinateShiftFixedPoints [Countable Γ] (g : Γ) (n : ℕ) :
    MeasurableSet (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) := by
  have e : (coordinateShiftFixedPoints g (ZMod S.p) n : Set (Γ → ℕ → ZMod S.p)) =
      ⋂ h, ⋂ i : Fin n, {x | x (g⁻¹ * h) i = x h i} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter]
    rfl
  rw [e]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun i => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply _))
    ((measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply _))

theorem relIndex_coordinateShiftFixedPoints {g : Γ} (hg : g ≠ 1) {n : ℕ}
    (hn : Module.finrank (ZMod S.p) S.F ≤ n) :
    (coordinateShiftFixedPoints g (ZMod S.p) n).relIndex (limitSubshift S hθ) = 0 := by
  obtain ⟨c, hc⟩ := exists_conj_notMem S hθ g hg
  have := infinite_limitFactor S hθ 0
  have hinf : Infinite (limitSubshift S hθ ⧸
      (coordinateShiftFixedPoints g (ZMod S.p) n).addSubgroupOf (limitSubshift S hθ)) := by
    refine Infinite.of_injective (fun y : limitFactor S hθ 0 =>
      (QuotientAddGroup.mk ⟨cosetConfiguration S θ c y, cosetConfiguration_mem S hθ c y.2⟩ :
        limitSubshift S hθ ⧸
          (coordinateShiftFixedPoints g (ZMod S.p) n).addSubgroupOf (limitSubshift S hθ))) ?_
    intro y y' h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h' : cosetConfiguration S θ c (-(y : _) + y') ∈
        coordinateShiftFixedPoints g (ZMod S.p) n := by
      simpa using h
    have h0 := eq_zero_of_cosetConfiguration_mem_coordinate S hn hc h'
    exact Subtype.ext (neg_add_eq_zero.1 h0)
  exact Nat.card_eq_zero_of_infinite

theorem soficEntropy_firstCoordinates_limitSubshift_eq (T : Set ℕ) (K : ℕ)
    {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hcomap : ∀ k j, (c j).comap (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k)))
    (hsep : ∀ k, ∀ g ∉ positionSubgroup S θ k, ∀ᶠ j in atTop, g ∉ positionSubgroup S θ k ⊔ c j)
    {μ : Measure (Γ → ℕ → ZMod S.p)} [IsProbabilityMeasure μ]
    (hμX : μ (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) = 1)
    (hinv : ∀ y ∈ limitSubshift S hθ, μ.map (· + y) = μ) :
    soficMeasureEntropy (μ.map (firstCoordinates (K * Module.finrank (ZMod S.p) S.F))) c =
        ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) ∧
      soficTopologicalEntropy (firstCoordinates (K * Module.finrank (ZMod S.p) S.F) ''
        (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p))) c =
        ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) := by
  have : ∀ k, Infinite (Γ ⧸ positionSubgroup S θ k) := infinite_quotient_positionSubgroup S hθ
  have hθk := comp_positionEmbedding_injective S hθ
  have h1 : ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) ≤
      soficMeasureEntropy (μ.map (firstCoordinates (K * Module.finrank (ZMod S.p) S.F))) c := by
    refine sum_le_soficMeasureEntropy_productSubshift (finrank_pos S)
      (L := positionSubgroup S θ) (Y := limitFactor S hθ) ?_ ?_
      (fun j k => lowerApproximant
        (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
        (hθk k) (fieldCoordinates S) (levelIndex S k) j) ?_ ?_ ?_ ?_ ?_ (subseriesWeight S T) ?_ K
    · exact fun k l₀ y hy => shift_mem_limitFactor S hθ k l₀ hy
    · exact hsep
    · exact fun j k l₀ y hy => shift_mem_lowerApproximant (hθk k) (fieldCoordinates S) _ j l₀ hy
    · exact fun j k y hy m hm l => periodic_of_mem_lowerApproximant (hθk k) (fieldCoordinates S)
        (hcomap k) _ j hy m hm l
    · exact fun k F => image_restrict_lowerApproximant_eventually (hθk k) (fieldCoordinates S)
        (eventually_levelIndex_le_chainDepth S T k) F
    · exact hμX
    · exact hinv
    · exact fun k => tendsto_lower_subseries S hθ T (hcomap k)
  have h2 : soficTopologicalEntropy (firstCoordinates (K * Module.finrank (ZMod S.p) S.F) ''
      (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p))) c ≤
        ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) := by
    refine soficTopologicalEntropy_productSubshift_le (finrank_pos S) (positionSubgroup S θ)
      (fun k => transportWindow S (MonoidHom.ofInjective (hθk k)))
      (fun k => transportPattern S (MonoidHom.ofInjective (hθk k)) (fieldCoordinates S))
      (limitFactor S hθ) ?_ c (subseriesWeight S T) ?_ K
    · exact fun k => limitFactor_subset_finiteTypeSubshift S hθ k
    · exact fun k => tendsto_upper_subseries S hθ T (hcomap k)
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p)
    (K * Module.finrank (ZMod S.p) S.F)
  have : IsProbabilityMeasure
      (μ.map (firstCoordinates (K * Module.finrank (ZMod S.p) S.F))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hX' : (μ.map (firstCoordinates (K * Module.finrank (ZMod S.p) S.F)))
      (firstCoordinates (K * Module.finrank (ZMod S.p) S.F) ''
        (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hμX]
    exact (measure_mono (Set.subset_preimage_image _ _)).trans
      (Measure.le_map_apply hm.aemeasurable _)
  have h3 := soficMeasureEntropy_le_soficTopologicalEntropy hX' (c := c) fun j => inferInstance
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

theorem soficEntropy_firstCoordinates_of_comap [Countable Γ]
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range)
    {μ : Measure (Γ → ℕ → ZMod S.p)} [IsProbabilityMeasure μ]
    (hμX : μ (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) = 1)
    (hinv : ∀ y ∈ limitSubshift S hθ, μ.map (· + y) = μ) (T : Set ℕ) (K : ℕ) :
    ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧ (∀ j, HasPowerIndex S.p (c j)) ∧
      soficMeasureEntropy (μ.map (firstCoordinates (K * Module.finrank (ZMod S.p) S.F))) c =
        ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) ∧
      soficTopologicalEntropy (firstCoordinates (K * Module.finrank (ZMod S.p) S.F) ''
        (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p))) c =
        ((∑ k : Fin K, subseriesWeight S T k : ℝ) : EReal) := by
  obtain ⟨c, hc, hcp, hcR, hsup⟩ := hchain (depthChain S (subseriesDepth S T))
    (isResidualChain_depthChain S _) (hasPowerIndex_depthChain S _)
  have : ∀ j, (c j).Normal := hc.1
  have : ∀ j, (c j).FiniteIndex := hc.2.1
  have h := soficEntropy_firstCoordinates_limitSubshift_eq S hθ T K
    (fun k j => by rw [← Subgroup.comap_comap, hcR j, comap_positionEmbedding_depthChain])
    (fun k g hg => eventually_notMem_sup_of_comap S hc.2.2.1 hcR hsup _
      (fun d hd => eventually_notMem_sup_depthChain S _ _ hd) hg) hμX hinv
  exact ⟨c, hc, hcp, h.1, h.2⟩

theorem subseriesWeight_sum_two (T : Set ℕ) :
    ∑ k : Fin 2, subseriesWeight S T k = subseriesWeight S T 0 + subseriesWeight S T 1 := by
  simp [Fin.sum_univ_two]

theorem subseriesWeight_empty (k : ℕ) : subseriesWeight S ∅ k = 0 := by
  simp [subseriesWeight]

theorem subseriesWeight_of_mem {T : Set ℕ} {k : ℕ} (hk : k ∈ T) :
    subseriesWeight S T k = levelWeight S k := by
  simp [subseriesWeight, hk]

theorem subseriesWeight_of_notMem {T : Set ℕ} {k : ℕ} (hk : k ∉ T) :
    subseriesWeight S T k = 0 := by
  simp [subseriesWeight, hk]

theorem continuous_firstCoordinates {Λ A : Type*} [TopologicalSpace A] (n : ℕ) :
    Continuous (firstCoordinates (G := Λ) (A := A) n) :=
  continuous_pi fun g => continuous_pi fun i =>
    (continuous_apply (i : ℕ)).comp (continuous_apply g)

theorem three_values_of_comap [Countable Γ]
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range) :
    ∃ (μ : Measure (Γ → Fin (2 * Module.finrank (ZMod S.p) S.F) → ZMod S.p)) (a₁ a₂ : ℝ),
      IsClosed ((limitSubshift S hθ).map (truncation Γ (2 * Module.finrank (ZMod S.p) S.F)) :
        Set (Γ → Fin (2 * Module.finrank (ZMod S.p) S.F) → ZMod S.p)) ∧
      (∀ g : Γ, ∀ x ∈ (limitSubshift S hθ).map
        (truncation Γ (2 * Module.finrank (ZMod S.p) S.F)),
        (fun h => x (g⁻¹ * h)) ∈ (limitSubshift S hθ).map
          (truncation Γ (2 * Module.finrank (ZMod S.p) S.F))) ∧
      IsProbabilityMeasure μ ∧
      μ ((limitSubshift S hθ).map (truncation Γ (2 * Module.finrank (ZMod S.p) S.F)) :
        Set (Γ → Fin (2 * Module.finrank (ZMod S.p) S.F) → ZMod S.p)) = 1 ∧
      (∀ y ∈ (limitSubshift S hθ).map (truncation Γ (2 * Module.finrank (ZMod S.p) S.F)),
        μ.map (fun x => x + y) = μ) ∧
      (∀ g : Γ, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧ 0 < a₁ ∧ a₁ < a₂ ∧
      ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ soficMeasureEntropy μ c = a ∧
        soficTopologicalEntropy ((limitSubshift S hθ).map
          (truncation Γ (2 * Module.finrank (ZMod S.p) S.F)) :
            Set (Γ → Fin (2 * Module.finrank (ZMod S.p) S.F) → ZMod S.p)) c = a := by
  set n := 2 * Module.finrank (ZMod S.p) S.F with hn_def
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (limitSubshift S hθ)
    (isClosed_limitSubshift S hθ)
  have hm := measurable_firstCoordinates (G := Γ) (A := ZMod S.p) n
  have hcoe : ((limitSubshift S hθ).map (truncation Γ n) : Set (Γ → Fin n → ZMod S.p)) =
      firstCoordinates n '' (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) := by
    rw [AddSubgroup.coe_map]
    rfl
  have hw0 := levelWeight_pos S 0
  have hw1 := levelWeight_pos S 1
  refine ⟨μ.map (firstCoordinates n), levelWeight S 0, levelWeight S 0 + levelWeight S 1,
    ?_, ?_, ?_, ?_, ?_, ?_, hw0, by linarith, ?_⟩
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
      (relIndex_coordinateShiftFixedPoints S hθ hg (by omega))
  · intro a ha
    have key : ∀ T : Set ℕ, ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧
        soficMeasureEntropy (μ.map (firstCoordinates n)) c =
          ((subseriesWeight S T 0 + subseriesWeight S T 1 : ℝ) : EReal) ∧
        soficTopologicalEntropy ((limitSubshift S hθ).map (truncation Γ n) :
          Set (Γ → Fin n → ZMod S.p)) c =
          ((subseriesWeight S T 0 + subseriesWeight S T 1 : ℝ) : EReal) := by
      intro T
      obtain ⟨c, hc, hcp, h1, h2⟩ := soficEntropy_firstCoordinates_of_comap S hθ hchain hμX hinv T 2
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [← subseriesWeight_sum_two]
        exact h1
      · rw [hcoe, ← subseriesWeight_sum_two]
        exact h2
    rcases ha with rfl | rfl | rfl
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key ∅
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, subseriesWeight_empty, subseriesWeight_empty, add_zero]
      · rw [h2, subseriesWeight_empty, subseriesWeight_empty, add_zero]
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key {0}
      have e0 : subseriesWeight S {0} 0 = levelWeight S 0 :=
        subseriesWeight_of_mem S (Set.mem_singleton 0)
      have e1 : subseriesWeight S {0} 1 = 0 :=
        subseriesWeight_of_notMem S (by simp)
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, e0, e1, add_zero]
      · rw [h2, e0, e1, add_zero]
    · obtain ⟨c, hc, hcp, h1, h2⟩ := key {0, 1}
      have e0 : subseriesWeight S {0, 1} 0 = levelWeight S 0 :=
        subseriesWeight_of_mem S (by simp)
      have e1 : subseriesWeight S {0, 1} 1 = levelWeight S 1 :=
        subseriesWeight_of_mem S (by simp)
      refine ⟨c, hc, hcp, ?_, ?_⟩
      · rw [h1, e0, e1]
      · rw [h2, e0, e1]

theorem haar_entropy_three_values :
  ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G) (n : ℕ) (X : AddSubgroup (G → Fin n → ZMod p))
    (μ : Measure (G → Fin n → ZMod p)) (a₁ a₂ : ℝ),
    Group.FG G ∧ HasPropertyT G ∧ IsClosed (X : Set (G → Fin n → ZMod p)) ∧
    (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
    μ (X : Set (G → Fin n → ZMod p)) = 1 ∧ (∀ y ∈ X, μ.map (fun x => x + y) = μ) ∧
    (∀ g : G, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧ 0 < a₁ ∧ a₁ < a₂ ∧
    ∀ a ∈ ({0, a₁, a₂} : Set ℝ), ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ soficMeasureEntropy μ c = a ∧
      soficTopologicalEntropy (X : Set (G → Fin n → ZMod p)) c = a := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Γ, _, θ, hFG, hT, hθ, hchain⟩ :=
    kazhdan_embedding p hp (ExtendedGroup (Lueck.Setting.ofPrime p))
  have : Countable Γ := countable_of_fg
  obtain ⟨μ, a₁, a₂, hcl, hsh, hμ, hμX, hinv, hfree, ha₁, ha₁₂, hval⟩ :=
    three_values_of_comap (Lueck.Setting.ofPrime p) hθ fun R hR hRp => hchain R hR hRp
  exact ⟨Γ, inferInstance, _, _, μ, a₁, a₂, hFG, hT, hcl, hsh, hμ, hμX, hinv, hfree, ha₁, ha₁₂,
    hval⟩

end B0175
