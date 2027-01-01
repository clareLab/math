module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding fundamentalCone MeasureTheory Set Bornology
open scoped Classical Pointwise

abbrev RealSigns (K : Type*) [Field K] := Set {w : InfinitePlace K // IsReal w}

variable {K : Type*} [Field K] [NumberField K]

noncomputable def signedSector (t : RealSigns K) : Set (mixedSpace K) :=
  negAt t ⁻¹' plusPart (normLeOne K)

theorem frontier_plusPart_subset :
    frontier (plusPart (normLeOne K)) ⊆ frontier (normLeOne K) := by
  let P := {x : mixedSpace K | ∀ w, 0 < x.1 w}
  have ho : IsOpen P := by
    rw [show P = ⋂ w, {x : mixedSpace K | 0 < x.1 w} by ext; simp [P]]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop)
  have hc : frontier (plusPart (normLeOne K)) ⊆ frontier (normLeOne K) := by
    intro x hx
    refine ⟨closure_mono inter_subset_left hx.1, fun hi => hx.2 ?_⟩
    rw [plusPart, interior_inter, ho.interior_eq]
    refine ⟨hi, fun w => ?_⟩
    have ha := normAtPlace_pos_of_mem (mem_normLeOne.mp (interior_subset hi)).1 w.val
    rw [normAtPlace_apply_of_isReal w.property, norm_pos_iff] at ha
    have hn : 0 ≤ x.1 w :=
      closure_minimal (t := {y : mixedSpace K | 0 ≤ y.1 w})
        (fun _ h => (h.2 w).le) (isClosed_le continuous_const (by fun_prop)) hx.1
    exact lt_of_le_of_ne hn ha.symm
  exact hc

theorem volume_frontier_plusPart :
    volume (frontier (plusPart (normLeOne K))) = 0 :=
  measure_mono_null frontier_plusPart_subset (volume_frontier_normLeOne K)

theorem mem_signedSector {x : mixedSpace K} {t : RealSigns K} :
    x ∈ signedSector t ↔ x ∈ normLeOne K ∧ signSet x = t := by
  have he : negAt t x ∈ normLeOne K ↔ x ∈ normLeOne K := by
    rw [mem_normLeOne, mem_normLeOne, norm_negAt]
    exact and_congr_left fun _ =>
      ⟨fun h => mem_of_normAtPlace_eq h (fun _ => (normAtPlace_negAt _ _ _).symm),
        fun h => mem_of_normAtPlace_eq h (fun _ => normAtPlace_negAt _ _ _)⟩
  rw [signedSector, mem_preimage, plusPart, mem_inter_iff, he]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
  · ext w
    have hw : 0 < (negAt t x).1 w := h w
    change x.1 w ≤ 0 ↔ w ∈ t
    by_cases h' : w ∈ t
    · rw [negAt_apply_isReal_and_mem _ h'] at hw
      exact iff_of_true (neg_pos.mp hw).le h'
    · rw [negAt_apply_isReal_and_notMem _ h'] at hw
      exact iff_of_false hw.not_ge h'
  · subst t
    intro w
    rw [negAt_signSet_apply_isReal]
    exact (normAtPlace_apply_of_isReal w.property x) ▸
      normAtPlace_pos_of_mem (mem_normLeOne.mp hx).1 w.val

theorem signedSector_bounded (t : RealSigns K) : IsBounded (signedSector t) :=
  (isBounded_normLeOne K).subset fun _ h => (mem_signedSector.mp h).1

theorem signedSector_measurable (t : RealSigns K) : MeasurableSet (signedSector t) :=
  (measurableSet_plusPart (measurableSet_normLeOne K)).preimage (negAt t).continuous.measurable

theorem signedSector_volume (t : RealSigns K) :
    volume (signedSector t) = volume (plusPart (normLeOne K)) :=
  volume_preserving_negAt.measure_preimage
    (measurableSet_plusPart (measurableSet_normLeOne K)).nullMeasurableSet

theorem signedSector_frontier (t : RealSigns K) : volume (frontier (signedSector t)) = 0 := by
  rw [signedSector, ← (negAt t).coe_toHomeomorph, ← Homeomorph.preimage_frontier,
    (negAt t).coe_toHomeomorph,
    volume_preserving_negAt.measure_preimage measurableSet_frontier.nullMeasurableSet,
    volume_frontier_plusPart]

end B0198.Arithmetic
