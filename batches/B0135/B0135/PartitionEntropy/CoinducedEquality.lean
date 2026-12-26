module

public import B0135.Coinduction.Main
public import B0135.PartitionEntropy.Generation
public import B0135.PartitionEntropy.Refinement

@[expose] public section

namespace B0135

open MeasureTheory Filter Finset Classical

open scoped symmDiff

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type} [MulAction H Z] [MeasurableSpace Z]

theorem exists_coinducedSpaceCode_approx (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (γ : FinitePartition (CoinducedSpace H Z)) {ϱ : ℝ}
    (hϱ : 0 < ϱ) :
    ∃ (E : Finset G) (T : Finset (Set Z)) (_ : ∀ t ∈ T, MeasurableSet t)
      (σ : (E → T → Bool) → γ.ι),
      (coinducedSpaceMeasure H μ {y | γ.cell y ≠ σ (coinducedSpaceCode E T y)}).toReal ≤ ϱ := by
  have := isProbabilityMeasure_coinducedSpaceMeasure (G := G) hact μ
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (coinducedSpaceMeasure H μ)
  set ε : ENNReal := ENNReal.ofReal (ϱ / ((Fintype.card γ.ι : ℕ) + 1))
  have hε : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  have hgen : ∀ i : γ.ι, ∃ t ∈ coinducedSpaceCylinders (H := H) (Z := Z),
      coinducedSpaceMeasure H μ (t ∆ (γ.cell ⁻¹' {i})) < ε := fun i =>
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_coinducedSpaceCylinders
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 univ_mem_coinducedSpaceCylinders, by simp⟩
      generateFrom_coinducedSpaceCylinders (γ.measurable i) hε
  choose t ht hts using hgen
  choose E T hT S hS using ht
  have hET : ∀ i, E i ⊆ univ.biUnion E := fun i => subset_biUnion_of_mem E (mem_univ i)
  have hTT : ∀ i, T i ⊆ univ.biUnion T := fun i => subset_biUnion_of_mem T (mem_univ i)
  let r : (i : γ.ι) → (univ.biUnion E → univ.biUnion T → Bool) → (E i → T i → Bool) :=
    fun i u e s => u ⟨e, hET i e.2⟩ ⟨s, hTT i s.2⟩
  have hmem : ∀ i y,
      y ∈ t i ↔ r i (coinducedSpaceCode (univ.biUnion E) (univ.biUnion T) y) ∈ S i := by
    intro i y
    rw [hS i]
    exact Iff.rfl
  let σ : (univ.biUnion E → univ.biUnion T → Bool) → γ.ι :=
    fun u => if h : ∃ i, r i u ∈ S i then h.choose else γ.cell y₀
  refine ⟨univ.biUnion E, univ.biUnion T, fun s hs => ?_, σ, ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hs
    exact hT i s hi
  have hsub : {y | γ.cell y ≠ σ (coinducedSpaceCode (univ.biUnion E) (univ.biUnion T) y)} ⊆
      ⋃ i, t i ∆ (γ.cell ⁻¹' {i}) := by
    intro y hy
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    have hin : ∀ i, y ∈ t i ↔ γ.cell y = i := fun i => by
      have h := hno i
      rw [Set.mem_symmDiff] at h
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
      tauto
    have hex : ∃ i, r i (coinducedSpaceCode (univ.biUnion E) (univ.biUnion T) y) ∈ S i :=
      ⟨γ.cell y, (hmem _ y).1 ((hin _).2 rfl)⟩
    have hσ : σ (coinducedSpaceCode (univ.biUnion E) (univ.biUnion T) y) = hex.choose :=
      dite_eq_left hex
    exact hy (hσ.trans ((hin _).1 ((hmem _ y).2 hex.choose_spec)).symm).symm
  have hsum : ∑ i, coinducedSpaceMeasure H μ (t i ∆ (γ.cell ⁻¹' {i})) ≤
      ((Fintype.card γ.ι : ℕ) : ENNReal) * ε :=
    (sum_le_sum fun i _ => (hts i).le).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
  have hcard : ((Fintype.card γ.ι : ℕ) : ENNReal) * ε ≤ ENNReal.ofReal ϱ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact ENNReal.toReal_le_of_le_ofReal hϱ.le ((measure_mono hsub).trans
    ((measure_iUnion_fintype_le _ _).trans (hsum.trans hcard)))

theorem relMeasureEntropyOn_map_liftPartition (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : H, μ.map (h • ·) = μ)
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) (ξ α : FinitePartition Z) (f : α.ι → ξ.ι) :
    relMeasureEntropyOn (fun j => G ⧸ c j)
        ((coinducedSpaceMeasure H μ).map (partitionName (Γ := G) (liftPartition (H := H) α))) f =
      relPartitionEntropy (Γ := H) (fun j => G ⧸ c j) μ ξ α f := by
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  have hne : ∀ j, Nonempty (G ⧸ c j) := fun _ => inferInstance
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty α.ι := ⟨α.cell z₀⟩
  rw [map_partitionName_liftPartition hact μ α, relPartitionEntropy_eq_relMeasureEntropyOn hact]
  exact le_antisymm (relMeasureEntropyOn_coinducedShiftMeasure_le hc.2.1 _
    (isShiftInvariant_map_partitionName hact μ hμ α) f)
    (relMeasureEntropyOn_le_coinducedShiftMeasure hc hH hind _ f)

theorem partitionEntropy_coinducedSpaceMeasure_le (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : H, μ.map (h • ·) = μ)
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) :
    partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) ≤
      partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ := by
  have := isProbabilityMeasure_coinducedSpaceMeasure (G := G) hact μ
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  have hne : ∀ j, Nonempty (G ⧸ c j) := fun _ => inferInstance
  unfold partitionEntropy
  refine iSup_le fun γ => ereal_le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, hκ0, -, hκ1, hκη⟩ :=
    exists_small_parameter (Real.log (Nat.card γ.ι)) 1 η one_pos hη
  obtain ⟨E, T, hT, σ, hσ⟩ := exists_coinducedSpaceCode_approx hact μ γ (half_pos hκ0)
  refine le_trans ?_ (add_le_add le_rfl (le_iSup _ (codePartition T hT)))
  rw [ereal_coe_add_iInf]
  refine le_iInf fun α => ?_
  rw [ereal_coe_add_iInf]
  refine le_iInf fun f => ?_
  rw [ereal_coe_add_iInf]
  refine le_iInf fun hf => ?_
  have hξ : (liftPartition (H := H) (codePartition T hT)).cell =
      f ∘ (liftPartition (H := H) α).cell := by
    funext y
    exact congrFun hf (y.1 1)
  refine (iInf_le _ (FinitePartition.join γ (liftPartition α))).trans ((iInf_le _ Prod.fst).trans
    ((iInf_le _ rfl).trans ?_))
  rw [relPartitionEntropy_eq_relMeasureEntropyOn measurable_coinducedSpace_smul,
    ← relMeasureEntropyOn_map_liftPartition hact μ hμ hc hH hind]
  refine relMeasureEntropyOn_le_add_of_coding measurable_coinducedSpace_smul _ _
    (liftPartition (codePartition T hT)) (liftPartition α)
    (FinitePartition.join γ (liftPartition α)) γ f Prod.snd rfl Prod.fst rfl hξ E σ hκ0 hκ1 hκη ?_
  refine le_trans (le_of_eq ?_) hσ
  congr 2
  ext y
  exact Iff.of_eq (congrArg (fun i => γ.cell y ≠ σ i) (partCode_liftPartition_eq T hT E y))

theorem partitionEntropy_le_coinducedSpaceMeasure (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : H, μ.map (h • ·) = μ)
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) :
    partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ ≤
      partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) := by
  have := isProbabilityMeasure_coinducedSpaceMeasure (G := G) hact μ
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  have hne : ∀ j, Nonempty (G ⧸ c j) := fun _ => inferInstance
  unfold partitionEntropy
  refine iSup_le fun ξ => le_trans ?_ (le_iSup _ (liftPartition (H := H) ξ))
  refine le_iInf fun β => le_iInf fun fβ => le_iInf fun hβ => ?_
  rw [relPartitionEntropy_eq_relMeasureEntropyOn measurable_coinducedSpace_smul]
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  rw [relMeasureEntropyOn_add_eq_iInf]
  refine le_iInf fun W' => le_iInf fun ε' => le_iInf fun hε' => ?_
  obtain ⟨κ, hκ0, -, hκ1, hκη⟩ := exists_small_parameter
    (Real.log (Nat.card (liftPartition (H := H) ξ).ι)) 1 η one_pos hη
  set ϱ : ℝ := min (κ / 2) (ε' / (2 * (W'.card + 1)))
  have hϱ : 0 < ϱ := lt_min (by positivity) (by positivity)
  obtain ⟨E, T, hT, σ, hσ⟩ := exists_coinducedSpaceCode_approx hact μ β hϱ
  refine (iInf_le _ (FinitePartition.join ξ (codePartition T hT))).trans ((iInf_le _ Prod.fst).trans
    ((iInf_le _ rfl).trans ?_))
  rw [← relMeasureEntropyOn_map_liftPartition hact μ hμ hc hH hind]
  have hcode : ∀ y : CoinducedSpace H Z, (fun (e : E) (t : T) => (partCode
      (liftPartition (H := H) (FinitePartition.join ξ (codePartition T hT))).cell E y e).2 t) =
        coinducedSpaceCode E T y := by
    intro y
    funext e t
    show decide (y.1 ((e : G)⁻¹⁻¹ * 1) ∈ (t : Set Z)) = decide (y.1 e ∈ (t : Set Z))
    rw [inv_inv, mul_one]
  refine relMeasureEntropyOn_le_add_of_blockCode measurable_coinducedSpace_smul _ _
    (coinducedSpaceMeasure_map_smul hact μ hμ) (liftPartition ξ) β
    (liftPartition (FinitePartition.join ξ (codePartition T hT))) fβ hβ Prod.fst rfl E
    (fun u => σ fun e t => (u e).2 t) W' (ϱ := ϱ) hε' hκ0 hκ1 hκη ?_
    (min_le_left (κ / 2) (ε' / (2 * (W'.card + 1)))) ?_
  · refine le_trans (le_of_eq ?_) hσ
    congr 2
    ext y
    exact Iff.of_eq (congrArg (fun i => β.cell y ≠ σ i) (hcode y))
  · have h1 : (W'.card : ℝ) * ϱ ≤ W'.card * (ε' / (2 * (W'.card + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    have h2 : (W'.card : ℝ) * (ε' / (2 * (W'.card + 1))) ≤ ε' / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

theorem coinduction_partition_entropy :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G)
      (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction H Z]
      (μ : Measure Z) [IsProbabilityMeasure μ],
      (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
      IsResidualChain c → ⨅ j, (H ⊔ c j) = H → H.index = 0 →
      partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
        partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ := by
  intro G _ _ H c Z _ _ _ μ _ hact hμ hc hH hind
  exact le_antisymm (partitionEntropy_coinducedSpaceMeasure_le hact μ hμ hc hH hind)
    (partitionEntropy_le_coinducedSpaceMeasure hact μ hμ hc hH hind)

end B0135
