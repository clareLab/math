module

public import B0195.Criterion.FiniteWitness

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction

variable {G : Type*} [Group G]

def topElement (g : G) : (⊤ : Subgroup G) := ⟨g, Subgroup.mem_top g⟩

def topReindex {A : Type*} (x : (⊤ : Subgroup G) → A) : G → A := fun g => x (topElement g)

theorem measurable_topReindex {A : Type*} [MeasurableSpace A] :
    Measurable (topReindex : ((⊤ : Subgroup G) → A) → G → A) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measureMicrostatesOn_top_eq {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (V : Type*) [MulAction G V] (m : Measure ((⊤ : Subgroup G) → A))
    (W : Finset (⊤ : Subgroup G)) (ε : ℝ) :
    measureMicrostatesOn (Γ := G) V (m.map topReindex)
      (W.map ⟨Subtype.val, Subtype.val_injective⟩) ε =
      measureMicrostatesOn (Γ := (⊤ : Subgroup G)) V m W ε := by
  classical
  set Wg := W.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemg : ∀ w : W, (w.1 : G) ∈ Wg := fun w => mem_map_of_mem _ w.2
  have hmemt : ∀ g : Wg, topElement (g : G) ∈ W := by
    intro g
    obtain ⟨w, hw, hwg⟩ := mem_map.1 g.2
    have : topElement (g : G) = w := Subtype.ext hwg.symm
    rw [this]
    exact hw
  have hfreq : ∀ (φ : V → A) (b : Wg → A),
      frequencyOn (Γ := G) φ Wg b =
        frequencyOn (Γ := (⊤ : Subgroup G)) φ W (fun w => b ⟨w.1.1, hmemg w⟩) := by
    intro φ b
    unfold frequencyOn
    congr 3
    ext v
    simp only [Set.mem_ofPred_eq, B0135.cylinder, nameOn]
    constructor
    · intro h w
      exact h ⟨w.1.1, hmemg w⟩
    · intro h g
      have := h ⟨topElement (g : G), hmemt g⟩
      exact this
  have hmeas : ∀ b : Wg → A, (m.map topReindex) (B0135.cylinder Wg b) =
      m (B0135.cylinder W (fun w => b ⟨w.1.1, hmemg w⟩)) := by
    intro b
    rw [Measure.map_apply measurable_topReindex (measurableSet_cylinder _ _)]
    congr 1
    ext x
    simp only [Set.mem_preimage, B0135.cylinder, Set.mem_ofPred_eq, topReindex]
    constructor
    · intro h w
      have := h ⟨w.1.1, hmemg w⟩
      exact this
    · intro h g
      exact h ⟨topElement (g : G), hmemt g⟩
  ext φ
  simp only [measureMicrostatesOn, Set.mem_ofPred_eq]
  constructor
  · intro h a
    have := h fun g => a ⟨topElement (g : G), hmemt g⟩
    rw [hfreq, hmeas] at this
    exact this
  · intro h b
    rw [hfreq, hmeas]
    exact h _

theorem relMeasureEntropyOn_topReindex {A A' : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (V : ℕ → Type*) [∀ j, MulAction G (V j)]
    (m : Measure ((⊤ : Subgroup G) → A)) (q : A → A') :
    relMeasureEntropyOn (Γ := G) V (m.map topReindex) q =
      relMeasureEntropyOn (Γ := (⊤ : Subgroup G)) V m q := by
  refine le_antisymm (relMeasureEntropyOn_le_relMeasureEntropyOn _ _ _ _ _ _
    fun W' ε' hε' => ⟨W'.map ⟨Subtype.val, Subtype.val_injective⟩, ε', hε',
      Eventually.of_forall fun j => le_of_eq ?_⟩)
    (relMeasureEntropyOn_le_relMeasureEntropyOn _ _ _ _ _ _
      fun W ε hε => ⟨W.map ⟨topElement, fun _ _ h => congrArg Subtype.val h⟩, ε, hε,
        Eventually.of_forall fun j => le_of_eq ?_⟩)
  · rw [measureMicrostatesOn_top_eq]
  · have hW : (W.map ⟨topElement, fun _ _ h => congrArg Subtype.val h⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = W := by
      rw [Finset.map_map]
      convert Finset.map_refl (s := W)
      exact Function.Embedding.ext fun _ => rfl
    conv_rhs => rw [← hW]
    rw [measureMicrostatesOn_top_eq]

section Coinduced

variable {Z : Type*} [MulAction (⊤ : Subgroup G) Z] [MeasurableSpace Z]

def topCoinducedMk (z : Z) : CoinducedSpace (⊤ : Subgroup G) Z :=
  ⟨fun g => (topElement g)⁻¹ • z, fun g h => by
    have : topElement (g * h) = topElement g * h := Subtype.ext rfl
    show (topElement (g * h))⁻¹ • z = h⁻¹ • (topElement g)⁻¹ • z
    rw [this, mul_inv_rev, mul_smul]⟩

omit [MeasurableSpace Z] in
theorem topCoinducedMk_apply_one (y : CoinducedSpace (⊤ : Subgroup G) Z) :
    topCoinducedMk (y.1 1) = y := by
  apply Subtype.ext
  funext g
  show (topElement g)⁻¹ • y.1 1 = y.1 g
  exact (coinducedSpace_apply_mem y (topElement g)).symm

omit [MeasurableSpace Z] in
theorem topCoinducedMk_one (z : Z) : (topCoinducedMk (G := G) z).1 1 = z := by
  show (topElement (1 : G))⁻¹ • z = z
  have : topElement (1 : G) = 1 := rfl
  rw [this, inv_one, one_smul]

theorem measurable_topCoinducedMk (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z)) :
    Measurable (topCoinducedMk : Z → CoinducedSpace (⊤ : Subgroup G) Z) :=
  (measurable_pi_iff.2 fun _ => hact _).subtype_mk

theorem coinducedSpaceMeasure_top_eq (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : (⊤ : Subgroup G), μ.map (h • ·) = μ) :
    coinducedSpaceMeasure (⊤ : Subgroup G) μ = μ.map topCoinducedMk := by
  have hΦ : (coinducedSpaceMeasure (⊤ : Subgroup G) μ).map
      (fun y : CoinducedSpace (⊤ : Subgroup G) Z => y.1 1) = μ := by
    ext s hs
    rw [Measure.map_apply (measurable_coinducedSpace_apply 1) hs, coinducedSpaceMeasure_apply hact]
    have e : {x : G ⧸ (⊤ : Subgroup G) → Z | coinducedSpaceMk x ∈
        (fun y : CoinducedSpace (⊤ : Subgroup G) Z => y.1 1) ⁻¹' s} =
        (fun x : G ⧸ (⊤ : Subgroup G) → Z => x ((1 : G) : G ⧸ (⊤ : Subgroup G))) ⁻¹'
          ((fun z => (cosetOffset (⊤ : Subgroup G) 1)⁻¹ • z) ⁻¹' s) := by
      ext x
      rfl
    rw [e, ← Measure.map_apply (measurable_pi_apply _) ((hact _) hs),
      Measure.infinitePi_map_eval, ← Measure.map_apply (hact _) hs, hμ]
  have hcomp : (topCoinducedMk ∘ fun y : CoinducedSpace (⊤ : Subgroup G) Z => y.1 1) = id :=
    funext topCoinducedMk_apply_one
  calc coinducedSpaceMeasure (⊤ : Subgroup G) μ
      = (coinducedSpaceMeasure (⊤ : Subgroup G) μ).map id := Measure.map_id.symm
    _ = ((coinducedSpaceMeasure (⊤ : Subgroup G) μ).map
          (fun y : CoinducedSpace (⊤ : Subgroup G) Z => y.1 1)).map topCoinducedMk := by
        rw [Measure.map_map (measurable_topCoinducedMk hact) (measurable_coinducedSpace_apply 1),
          hcomp]
    _ = μ.map topCoinducedMk := by rw [hΦ]

def topPartition (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z))
    (β : FinitePartition (CoinducedSpace (⊤ : Subgroup G) Z)) : FinitePartition Z where
  ι := β.ι
  cell z := β.cell (topCoinducedMk z)
  measurable i := (measurable_topCoinducedMk hact) (β.measurable i)

theorem map_partitionName_top (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : (⊤ : Subgroup G), μ.map (h • ·) = μ)
    (β : FinitePartition (CoinducedSpace (⊤ : Subgroup G) Z)) :
    (coinducedSpaceMeasure (⊤ : Subgroup G) μ).map (partitionName (Γ := G) β) =
      (μ.map (partitionName (Γ := (⊤ : Subgroup G)) (topPartition hact β))).map topReindex := by
  rw [coinducedSpaceMeasure_top_eq hact μ hμ, Measure.map_map
    (measurable_partitionName measurable_coinducedSpace_smul _) (measurable_topCoinducedMk hact),
    Measure.map_map measurable_topReindex (measurable_partitionName hact _)]
  congr 1
  funext z g
  show β.cell (g⁻¹ • topCoinducedMk z) = β.cell (topCoinducedMk ((topElement g)⁻¹ • z))
  congr 1
  apply Subtype.ext
  funext x
  show (topElement (g⁻¹⁻¹ * x))⁻¹ • z = (topElement x)⁻¹ • (topElement g)⁻¹ • z
  rw [← mul_smul, ← mul_inv_rev, inv_inv]
  rfl

theorem relPartitionEntropy_top (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : (⊤ : Subgroup G), μ.map (h • ·) = μ)
    (V : ℕ → Type*) [∀ j, MulAction G (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
    (ξ β : FinitePartition (CoinducedSpace (⊤ : Subgroup G) Z)) (f : β.ι → ξ.ι) :
    relPartitionEntropy (Γ := G) V (coinducedSpaceMeasure (⊤ : Subgroup G) μ) ξ β f =
      relMeasureEntropyOn (Γ := (⊤ : Subgroup G)) V
        (μ.map (partitionName (Γ := (⊤ : Subgroup G)) (topPartition hact β))) f := by
  have := isProbabilityMeasure_coinducedSpaceMeasure hact μ
  rw [relPartitionEntropy_eq_relMeasureEntropyOn measurable_coinducedSpace_smul,
    map_partitionName_top hact μ hμ]
  exact relMeasureEntropyOn_topReindex (A := β.ι) V _ f

theorem partitionEntropy_top_coinduced (hact : ∀ h : (⊤ : Subgroup G), Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ h : (⊤ : Subgroup G), μ.map (h • ·) = μ)
    (V : ℕ → Type*) [∀ j, MulAction G (V j)] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)] :
    partitionEntropy (Γ := G) V (coinducedSpaceMeasure (⊤ : Subgroup G) μ) =
      partitionEntropy (Γ := (⊤ : Subgroup G)) V μ := by
  have hpn : ∀ α : FinitePartition Z,
      partitionName (Γ := (⊤ : Subgroup G)) (topPartition hact (liftPartition α)) =
        partitionName (Γ := (⊤ : Subgroup G)) α := by
    intro α
    funext z h
    show α.cell ((topCoinducedMk (h⁻¹ • z)).1 1) = α.cell (h⁻¹ • z)
    rw [topCoinducedMk_one]
  refine le_antisymm (iSup_le fun ξ => le_iSup_of_le (topPartition hact ξ) ?_)
    (iSup_le fun ξ' => le_iSup_of_le (liftPartition ξ') ?_)
  · refine le_iInf fun α' => le_iInf fun f' => le_iInf fun h' => ?_
    have hξ : ξ.cell = f' ∘ (liftPartition α').cell := by
      funext y
      exact (congrArg ξ.cell (topCoinducedMk_apply_one y)).symm.trans (congrFun h' (y.1 1))
    refine (iInf_le _ (liftPartition α')).trans ((iInf_le _ f').trans
      ((iInf_le _ hξ).trans (le_of_eq ?_)))
    refine (relPartitionEntropy_top hact μ hμ V ξ (liftPartition α') f').trans ?_
    exact (congrArg (fun m => relMeasureEntropyOn (Γ := (⊤ : Subgroup G)) V (μ.map m) f')
      (hpn α')).trans (relPartitionEntropy_eq_relMeasureEntropyOn hact V μ _ α' f').symm
  · refine le_iInf fun α => le_iInf fun f => le_iInf fun h => ?_
    have hξ : ξ'.cell = f ∘ (topPartition hact α).cell := by
      funext z
      exact (congrArg ξ'.cell (topCoinducedMk_one z)).symm.trans (congrFun h (topCoinducedMk z))
    refine (iInf_le _ (topPartition hact α)).trans ((iInf_le _ f).trans
      ((iInf_le _ hξ).trans (le_of_eq ?_)))
    exact (relPartitionEntropy_eq_relMeasureEntropyOn hact V μ ξ' (topPartition hact α) f).trans
      (relPartitionEntropy_top hact μ hμ V (liftPartition ξ') α f).symm

end Coinduced

end B0195
