module

public import B0182.Coupling.MeasureRestriction
public import B0182.HostKra.FourierIndependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter ProbabilityTheory

variable {ι X : Type*} [Finite ι] {M : MeasurableSpace X} [mX : MeasurableSpace X]
  {ν ρ : Measure (ι → X)} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  {S : Set ι}

def IsRelativelyIndependent (ν : Measure (ι → X)) (μ : Measure X)
    (M : MeasurableSpace X) (S : Set ι) : Prop :=
  ∀ i ∈ S, ∀ U, MeasurableSet[mX] U →
    ∀ A, MeasurableSet[@coordinateSigma ι X mX (S \ {i})] A →
    ν.real ((fun c => c i) ⁻¹' U ∩ A) =
      ∫ c in A, (μ⟦U | M⟧) (c i) ∂ν

theorem agreeOn_of_isRelativelyIndependent (hM : M ≤ mX)
    (hν : IsRelativelyIndependent ν μ M S) (hρ : IsRelativelyIndependent ρ μ M S)
    (he : AgreeOn ν ρ (@coordinateSigma ι X M S)) :
    AgreeOn ν ρ (coordinateSigma S) := by
  classical
  let F := @coordinateSigma ι X M
  have main (t : Finset ι) (ht : ↑t ⊆ S) :
      AgreeOn ν ρ (coordinateSigma (↑t : Set ι) ⊔ F S) := by
    induction t using Finset.induction_on with
    | empty => simpa [F, coordinateSigma] using he
    | @insert i t hi ih =>
      have his : i ∈ S := ht (Finset.mem_insert_self _ _)
      have hts : ↑t ⊆ S := fun j hj => ht (Finset.mem_insert_of_mem hj)
      have hti : ↑t ⊆ S \ {i} := fun j hj =>
        ⟨hts hj, fun e => hi ((show j = i from e) ▸ hj)⟩
      let B := coordinateSigma (Ω := X) (↑t : Set ι) ⊔ F (S \ {i})
      have hB : B ≤ coordinateSigma (S \ {i}) :=
        sup_le (coordinateSigma_mono hti) (coordinateSigma_le_of_le hM _)
      have hB' : B ≤ coordinateSigma (↑t : Set ι) ⊔ F S :=
        sup_le_sup le_rfl (@coordinateSigma_mono ι X M (S \ {i}) S Set.sdiff_subset)
      have hI : F {i} ≤ coordinateSigma {i} := coordinateSigma_le_of_le hM _
      have hF : F S ≤ F {i} ⊔ F (S \ {i}) := by
        unfold F
        rw [← @coordinateSigma_union ι X M]
        refine @coordinateSigma_mono _ X M _ _ fun j hj => ?_
        by_cases h : j = i
        · exact Or.inl h
        · exact Or.inr ⟨hj, h⟩
      have hle : coordinateSigma (↑(insert i t) : Set ι) ⊔ F S ≤ coordinateSigma {i} ⊔ B := by
        rw [Finset.coe_insert, ← Set.singleton_union, coordinateSigma_union]
        exact sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
          (hF.trans (sup_le (hI.trans le_sup_left) (le_sup_right.trans le_sup_right)))
      let : MeasurableSpace (ι → X) := MeasurableSpace.pi
      refine AgreeOn.mono (agreeOn_sup (coordinateSigma_le _) (hB.trans (coordinateSigma_le _))
        ?_) hle
      intro s A hs ha
      rw [coordinateSigma_singleton] at hs
      obtain ⟨U, hU, rfl⟩ := hs
      have ha' := hB A ha
      have hm : StronglyMeasurable[coordinateSigma (↑t : Set ι) ⊔ F S]
          (A.indicator fun c => (μ⟦U | M⟧) (c i)) :=
        (stronglyMeasurable_condExp.comp_measurable
          (@measurable_coordinateSigma_apply _ X M S i his)).mono le_sup_right
          |>.indicator (hB' A ha)
      have h := (ih hts).integral_eq (sup_le (coordinateSigma_le _)
        (coordinateSigma_le_pi_of_le hM _)) hm
      rw [integral_indicator (coordinateSigma_le _ A ha'),
        integral_indicator (coordinateSigma_le _ A ha')] at h
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
      exact (hν i his U hU _ ha').trans (h.trans (hρ i his U hU _ ha').symm)
  have h := main S.toFinite.toFinset (by simp)
  exact h.mono (le_trans (coordinateSigma_mono (by simp : S ⊆ ↑S.toFinite.toFinset)) le_sup_left)

end B0182
