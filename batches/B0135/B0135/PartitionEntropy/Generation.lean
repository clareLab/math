module

public import B0135.PartitionEntropy.CoinducedSpace
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

namespace B0135

open MeasureTheory Finset Classical

variable {G : Type*} [Group G] {H : Subgroup G} {Z : Type} [MulAction H Z] [MeasurableSpace Z]

theorem measurable_decide_mem {Y : Type*} [MeasurableSpace Y] {s : Set Y} (hs : MeasurableSet s) :
    Measurable fun y => decide (y ∈ s) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert hs.compl using 1
    ext y
    simp
  · convert hs using 1
    ext y
    simp

noncomputable def coinducedSpaceCode (E : Finset G) (T : Finset (Set Z)) (y : CoinducedSpace H Z) :
    E → T → Bool :=
  fun e t => decide (y.1 e ∈ (t : Set Z))

theorem measurable_coinducedSpaceCode {E : Finset G} {T : Finset (Set Z)}
    (hT : ∀ t ∈ T, MeasurableSet t) :
    Measurable (coinducedSpaceCode (H := H) E T) :=
  measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun t =>
    (measurable_decide_mem (hT t t.2)).comp (measurable_coinducedSpace_apply (e : G))

def coinducedSpaceCylinders : Set (Set (CoinducedSpace H Z)) :=
  {A | ∃ (E : Finset G) (T : Finset (Set Z)), (∀ t ∈ T, MeasurableSet t) ∧
    ∃ S : Set (E → T → Bool), A = coinducedSpaceCode E T ⁻¹' S}

theorem univ_mem_coinducedSpaceCylinders :
    (Set.univ : Set (CoinducedSpace H Z)) ∈ coinducedSpaceCylinders :=
  ⟨∅, ∅, by simp, Set.univ, by simp⟩

theorem isSetRing_coinducedSpaceCylinders :
    IsSetRing (coinducedSpaceCylinders (H := H) (Z := Z)) where
  empty_mem := ⟨∅, ∅, by simp, ∅, by simp⟩
  union_mem := by
    rintro _ _ ⟨E₁, T₁, hT₁, S₁, rfl⟩ ⟨E₂, T₂, hT₂, S₂, rfl⟩
    refine ⟨E₁ ∪ E₂, T₁ ∪ T₂, fun t ht => ?_,
      (fun u (e : E₁) (t : T₁) => u ⟨e, subset_union_left e.2⟩ ⟨t, subset_union_left t.2⟩) ⁻¹'
        S₁ ∪
      (fun u (e : E₂) (t : T₂) => u ⟨e, subset_union_right e.2⟩ ⟨t, subset_union_right t.2⟩) ⁻¹'
        S₂, ?_⟩
    · rcases mem_union.1 ht with h | h
      exacts [hT₁ t h, hT₂ t h]
    · ext y
      exact Iff.rfl
  sdiff_mem := by
    rintro _ _ ⟨E₁, T₁, hT₁, S₁, rfl⟩ ⟨E₂, T₂, hT₂, S₂, rfl⟩
    refine ⟨E₁ ∪ E₂, T₁ ∪ T₂, fun t ht => ?_,
      (fun u (e : E₁) (t : T₁) => u ⟨e, subset_union_left e.2⟩ ⟨t, subset_union_left t.2⟩) ⁻¹'
        S₁ \
      (fun u (e : E₂) (t : T₂) => u ⟨e, subset_union_right e.2⟩ ⟨t, subset_union_right t.2⟩) ⁻¹'
        S₂, ?_⟩
    · rcases mem_union.1 ht with h | h
      exacts [hT₁ t h, hT₂ t h]
    · ext y
      exact Iff.rfl

theorem generateFrom_coinducedSpaceCylinders :
    (inferInstance : MeasurableSpace (CoinducedSpace H Z)) =
      MeasurableSpace.generateFrom (coinducedSpaceCylinders (H := H) (Z := Z)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · show MeasurableSpace.comap (fun y : CoinducedSpace H Z => y.1) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine iSup_le fun g => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro t ht
    show MeasurableSet[MeasurableSpace.generateFrom coinducedSpaceCylinders]
      ((fun y : CoinducedSpace H Z => y.1) ⁻¹' ((fun b : G → Z => b g) ⁻¹' t))
    refine MeasurableSpace.measurableSet_generateFrom ⟨{g}, {t}, fun t' h => ?_,
      {u | u ⟨g, mem_singleton_self g⟩ ⟨t, mem_singleton_self t⟩ = true}, ?_⟩
    · rw [mem_singleton.1 h]
      exact ht
    · ext y
      simp [coinducedSpaceCode]
  · rintro _ ⟨E, T, hT, S, rfl⟩
    exact (measurable_coinducedSpaceCode hT) MeasurableSet.of_discrete

noncomputable def codePartition (T : Finset (Set Z)) (hT : ∀ t ∈ T, MeasurableSet t) :
    FinitePartition Z where
  ι := T → Bool
  cell z t := decide (z ∈ (t : Set Z))
  measurable i := by
    have hm : Measurable fun z : Z => fun t : T => decide (z ∈ (t : Set Z)) :=
      measurable_pi_iff.2 fun t => measurable_decide_mem (hT t.1 t.2)
    exact hm (measurableSet_singleton i)

theorem partCode_liftPartition_eq (T : Finset (Set Z)) (hT : ∀ t ∈ T, MeasurableSet t)
    (E : Finset G) (y : CoinducedSpace H Z) :
    (partCode (liftPartition (H := H) (codePartition T hT)).cell E y : E → T → Bool) =
      coinducedSpaceCode E T y := by
  funext e t
  show decide (y.1 ((e : G)⁻¹⁻¹ * 1) ∈ (t : Set Z)) = decide (y.1 e ∈ (t : Set Z))
  rw [inv_inv, mul_one]

end B0135
