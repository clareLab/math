module

public import B0195.Examples.CongruenceBasic
public import B0195.Criterion.Main
public import B0195.Kazhdan.Main

public section

namespace B0195

open Matrix B0174 B0135 GroupApproximation Filter MeasureTheory ProbabilityTheory
open scoped MatrixGroups

instance (m : ℕ) : MeasurableSingletonClass (SpecialLinearModular m) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem ergodicSMul_uniformOn_of_transitive {Γ L : Type*} [Group Γ] [MulAction Γ L]
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction.IsPretransitive Γ L] :
    ErgodicSMul Γ L (uniformOn (Set.univ : Set L)) := by
  classical
  have hinv : ∀ g : Γ, (uniformOn (Set.univ : Set L)).map (g • ·) = uniformOn Set.univ :=
    fun g => uniformOn_map_bijective (MulAction.bijective g)
  have hsmul : SMulInvariantMeasure Γ L (uniformOn (Set.univ : Set L)) := ⟨fun g s hs => by
    have := congrArg (fun m : Measure L => m s) (hinv g)
    rwa [Measure.map_apply Measurable.of_discrete hs] at this⟩
  refine { hsmul with aeconst_of_forall_preimage_smul_ae_eq := fun {s} _ hae => ?_ }
  have hpos : ∀ x : L, uniformOn (Set.univ : Set L) {x} ≠ 0 := by
    intro x
    rw [uniformOn_singleton_univ]
    simp
  have hmem : ∀ (g : Γ) (x : L), g • x ∈ s ↔ x ∈ s := by
    intro g x
    obtain ⟨h1, h2⟩ := MeasureTheory.ae_eq_set.1 (hae g)
    constructor
    · intro hx
      by_contra hxs
      exact hpos x (measure_mono_null (Set.singleton_subset_iff.2
        (show x ∈ ((fun y => g • y) ⁻¹' s) \ s from ⟨hx, hxs⟩)) h1)
    · intro hx
      by_contra hxs
      exact hpos x (measure_mono_null (Set.singleton_subset_iff.2
        (show x ∈ s \ ((fun y => g • y) ⁻¹' s) from ⟨hx, hxs⟩)) h2)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inr (Filter.Eventually.of_forall fun _ h => h)
  · have : s = Set.univ := Set.eq_univ_of_forall fun y => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x y
      exact (hmem g x).2 hx
    rw [this]
    exact Or.inl (Filter.Eventually.of_forall fun _ => Set.mem_univ _)

theorem congruenceChain_residual : IsResidualChain congruenceChain := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_⟩
  · unfold congruenceChain principalCongruenceSubgroup
    infer_instance
  · have := finiteIndex_principalCongruenceSubgroup (3 ^ (j + 1))
    refine ⟨?_⟩
    rw [congruenceChain, Subgroup.index_prod]
    exact mul_ne_zero this.index_ne_zero this.index_ne_zero
  · have h := principalCongruenceSubgroup_le (pow_dvd_pow 3 (Nat.succ_le_succ hij))
    exact Subgroup.prod_mono h h
  · refine le_bot_iff.1 fun x hx => ?_
    have h1 : x.1 ∈ ⨅ j : ℕ, principalCongruenceSubgroup 3 (3 ^ (j + 1)) :=
      Subgroup.mem_iInf.2 fun j => (Subgroup.mem_prod.1 (Subgroup.mem_iInf.1 hx j)).1
    have h2 : x.2 ∈ ⨅ j : ℕ, principalCongruenceSubgroup 3 (3 ^ (j + 1)) :=
      Subgroup.mem_iInf.2 fun j => (Subgroup.mem_prod.1 (Subgroup.mem_iInf.1 hx j)).2
    rw [iInf_principalCongruenceSubgroup, Subgroup.mem_bot] at h1 h2
    exact Subgroup.mem_bot.2 (Prod.ext h1 h2)

theorem elementarySL_injective : Function.Injective fun t : ℤ => elementarySL (0 : Fin 3) 1 t := by
  intro s t h
  have := congrArg (fun g : SL(3, ℤ) => g.1 0 1) h
  simpa [elementarySL_apply] using this

theorem infinite_specialLinear : Infinite SL(3, ℤ) :=
  Infinite.of_injective _ elementarySL_injective

theorem congruenceLevelTwo_index : congruenceLevelTwo.index = 0 := by
  have : Infinite SL(3, ℤ) := infinite_specialLinear
  have hle : congruenceLevelTwo ≤ (⊤ : Subgroup SL(3, ℤ)).prod ⊥ :=
    Subgroup.prod_mono le_top le_rfl
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, Nat.card_eq_zero_of_infinite,
    mul_zero, zero_dvd_iff] at hdvd
  exact hdvd

theorem sup_congruenceChain (j : ℕ) :
    congruenceLevelTwo ⊔ congruenceChain j =
      (⊤ : Subgroup SL(3, ℤ)).prod (principalCongruenceSubgroup 3 (3 ^ (j + 1))) := by
  refine le_antisymm (sup_le (Subgroup.prod_mono le_top bot_le)
    (Subgroup.prod_mono le_top le_rfl)) fun x hx => ?_
  have h1 : x.1 ∈ principalCongruenceSubgroup 3 2 ⊔ principalCongruenceSubgroup 3 (3 ^ (j + 1)) :=
    (sup_principalCongruenceSubgroup_eq_top j).symm ▸ Subgroup.mem_top _
  have : (principalCongruenceSubgroup 3 (3 ^ (j + 1))).Normal := by
    unfold principalCongruenceSubgroup
    infer_instance
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  have hx2 := (Subgroup.mem_prod.1 hx).2
  have : x = (y, 1) * (z, x.2) := by
    rw [Prod.mk_mul_mk, hyz, one_mul]
  rw [this]
  exact Subgroup.mul_mem_sup (Subgroup.mem_prod.2 ⟨hy, Subgroup.one_mem _⟩)
    (Subgroup.mem_prod.2 ⟨hz, hx2⟩)

theorem iInf_sup_congruenceChain :
    ⨅ j, (congruenceLevelTwo ⊔ congruenceChain j) = (⊤ : Subgroup SL(3, ℤ)).prod ⊥ := by
  simp_rw [sup_congruenceChain]
  ext x
  simp only [Subgroup.mem_iInf, Subgroup.mem_prod, Subgroup.mem_top, true_and]
  rw [← Subgroup.mem_iInf, iInf_principalCongruenceSubgroup]

theorem top_prod_bot_ne : (⊤ : Subgroup SL(3, ℤ)).prod ⊥ ≠ congruenceLevelTwo := by
  intro h
  have hmem : ((elementarySL (0 : Fin 3) 1 (1 : ℤ)), (1 : SL(3, ℤ))) ∈ congruenceLevelTwo := by
    rw [← h]
    exact Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
  have h2 := (mem_principalCongruenceSubgroup 2 _).1 (Subgroup.mem_prod.1 hmem).1 0 1
  rw [elementarySL_apply (by decide)] at h2
  norm_num at h2

theorem uniformExpansion_congruence : UniformExpansion congruenceLevelTwo congruenceChain := by
  obtain ⟨Q, ε, hQ⟩ := specialLinear_hasKazhdanPropertyT
  let ι : congruenceLevelTwo →* SL(3, ℤ) :=
    (MonoidHom.fst SL(3, ℤ) SL(3, ℤ)).comp congruenceLevelTwo.subtype
  have hrange : principalCongruenceSubgroup 3 2 ≤ ι.range := fun g hg =>
    ⟨⟨(g, 1), Subgroup.mem_prod.2 ⟨hg, Subgroup.one_mem _⟩⟩, rfl⟩
  have := finiteIndex_principalCongruenceSubgroup 2
  have hfin : ι.range.FiniteIndex := Subgroup.finiteIndex_of_le hrange
  refine kazhdan_uniform_expansion _ congruenceLevelTwo congruenceChain SL(3, ℤ) Q ε hQ ι hfin
    (fun j => principalCongruenceSubgroup 3 (3 ^ (j + 1)))
    (fun j => finiteIndex_principalCongruenceSubgroup _) (Eventually.of_forall fun j => ?_)
  ext h
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, congruenceChain, Subgroup.mem_prod]
  have h2 : ((h : SL(3, ℤ) × SL(3, ℤ))).2 = 1 :=
    Subgroup.mem_bot.1 (Subgroup.mem_prod.1 h.2).2
  rw [h2]
  simp [ι]

theorem lift_mem_level_two (i j : Fin 3) (t : ZMod 3) :
    elementarySL i j (4 * (t.val : ℤ)) ∈ principalCongruenceSubgroup 3 2 :=
  elementarySL_mem_principalCongruenceSubgroup 2 i j ⟨2 * (t.val : ℤ), by ring⟩

theorem map_elementarySL (i j : Fin 3) (s : ℤ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) (elementarySL i j s) =
      elementarySL i j (s : ZMod 3) := by
  by_cases hij : i = j
  · simp [elementarySL, hij]
  · apply Subtype.ext
    ext a b
    rw [map_specialLinear_apply, elementarySL_apply hij, coe_elementarySL hij,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : a = b
    · subst h1
      have : ¬ (i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
      simp [this]
    · by_cases h2 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h1]
      · have : ¬ (i = a ∧ j = b) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        simp [h1, h2, this]

theorem cast_four_mul_val (t : ZMod 3) : ((4 * (t.val : ℤ) : ℤ) : ZMod 3) = t := by
  push_cast
  rw [ZMod.natCast_zmod_val]
  have : (4 : ZMod 3) = 1 := by decide
  rw [this, one_mul]

theorem exists_level_two_lift (y : SL(3, ZMod 3)) :
    ∃ g ∈ principalCongruenceSubgroup 3 2,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) g = y := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨l, -, -, rfl⟩ := isElementaryProduct_ten y
  refine ⟨(l.map fun x => elementarySL x.1 x.2.1 (4 * (x.2.2.val : ℤ))).prod, ?_, ?_⟩
  · refine (principalCongruenceSubgroup 3 2).list_prod_mem fun g hg => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    exact lift_mem_level_two _ _ _
  · rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, map_elementarySL, cast_four_mul_val]

theorem congruence_isPretransitive :
    MulAction.IsPretransitive congruenceLevelTwo (SpecialLinearModular 3) := by
  refine ⟨fun x y => ?_⟩
  let x' : SL(3, ZMod 3) := x
  let y' : SL(3, ZMod 3) := y
  obtain ⟨g, hg, hgy⟩ := exists_level_two_lift (y' * x'⁻¹)
  refine ⟨⟨(g, 1), Subgroup.mem_prod.2 ⟨hg, Subgroup.one_mem _⟩⟩, ?_⟩
  have : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) g * x' = y' := by
    rw [hgy, inv_mul_cancel_right]
  exact this

theorem congruence_trivial_action :
    ∀ h ∈ (congruenceChain 0).subgroupOf congruenceLevelTwo, ∀ ℓ : SpecialLinearModular 3,
      h • ℓ = ℓ := by
  intro h hh ℓ
  let ℓ' : SL(3, ZMod 3) := ℓ
  have h1 : ((h : SL(3, ℤ) × SL(3, ℤ))).1 ∈ principalCongruenceSubgroup 3 3 := by
    have := (Subgroup.mem_prod.1 (Subgroup.mem_subgroupOf.1 hh)).1
    simpa using this
  have h2 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
      ((h : SL(3, ℤ) × SL(3, ℤ))).1 = 1 := h1
  have : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
      ((h : SL(3, ℤ) × SL(3, ℤ))).1 * ℓ' = ℓ' := by
    rw [h2, one_mul]
  exact this

theorem infinite_congruenceLevelTwo : Infinite congruenceLevelTwo := by
  refine Infinite.of_injective (fun t : ℤ => (⟨(elementarySL (0 : Fin 3) 1 (2 * t), 1),
    Subgroup.mem_prod.2 ⟨elementarySL_mem_principalCongruenceSubgroup 2 0 1 ⟨t, rfl⟩,
      Subgroup.one_mem _⟩⟩ : congruenceLevelTwo)) fun s t hst => ?_
  have := congrArg (fun x : congruenceLevelTwo => ((x : SL(3, ℤ) × SL(3, ℤ))).1) hst
  have h := elementarySL_injective this
  simpa using h

theorem congruence_chain_counterexample : CongruenceChainCounterexample := by
  have hc := congruenceChain_residual
  have hexp := uniformExpansion_congruence
  have htr := congruence_isPretransitive
  have hinf := infinite_congruenceLevelTwo
  have hinv : ∀ h : congruenceLevelTwo,
      (uniformOn (Set.univ : Set (SpecialLinearModular 3))).map (h • ·) = uniformOn Set.univ :=
    fun h => uniformOn_map_bijective (MulAction.bijective h)
  refine ⟨hc, congruenceLevelTwo_index, sup_congruenceChain, iInf_sup_congruenceChain,
    top_prod_bot_ne, hexp, htr, ergodicSMul_uniformOn_of_transitive, ?_, ?_⟩
  · exact (partitionEntropy_finite_action _ _ _ hc hinf _ _ hinv).2 htr
      ⟨0, congruence_trivial_action⟩
  · refine (coinduced_entropy_obstruction _ _ _ hc hexp).1 ?_ _ _ (SpecialLinearModular 3) id
      (fun _ => Measurable.of_discrete) hinv (fun _ => MeasurableSet.of_discrete) (fun _ _ => rfl)
      ⟨0, congruence_trivial_action⟩ fun x => ?_
    · rw [iInf_sup_congruenceChain]
      exact top_prod_bot_ne
    · rw [Set.preimage_id, uniformOn_singleton_univ]
      intro h1
      have hcard : 2 ≤ Fintype.card (SpecialLinearModular 3) := by
        refine Fintype.one_lt_card_iff.2 ⟨(1 : SL(3, ZMod 3)), elementarySL 0 1 1, fun h => ?_⟩
        have := congrArg (fun g : SL(3, ZMod 3) => g.1 0 1) h
        simp [elementarySL, Matrix.transvection] at this
      have : (Fintype.card (SpecialLinearModular 3) : ENNReal) = 1 := by
        rw [← _root_.inv_inj, h1, inv_one]
      have h2 : (2 : ENNReal) ≤ Fintype.card (SpecialLinearModular 3) := by exact_mod_cast hcard
      rw [this] at h2
      norm_num at h2

end B0195
