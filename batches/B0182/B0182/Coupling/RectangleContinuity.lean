module

public import B0182.Coupling.RectangleCompactness
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

variable {ι J X Z : Type*} [Finite ι] [Countable J] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [TopologicalSpace Z]

theorem continuous_real_rectangle_of_coordinates (μ : ProbabilityMeasure X)
    (U : J → ι → Set X) (hU : ∀ j i, MeasurableSet (U j i))
    (ρ : Z → ProbabilityMeasure (ι → X)) (hρ : ∀ z, ρ z ∈ fixedMarginals ι μ)
    (hu : ∀ z ν, ν ∈ fixedMarginals ι μ →
      (∀ j, (ν : Measure (ι → X)).real (Set.univ.pi (U j)) =
        (ρ z : Measure (ι → X)).real (Set.univ.pi (U j))) → ν = ρ z)
    (hc : ∀ j, Continuous fun z => (ρ z : Measure (ι → X)).real (Set.univ.pi (U j)))
    (V : ι → Set X) (hV : ∀ i, MeasurableSet (V i)) :
    Continuous fun z => (ρ z : Measure (ι → X)).real (Set.univ.pi V) := by
  let W : Option J → ι → Set X := fun j => j.elim V U
  have hw : ∀ j i, MeasurableSet (W j i) := by
    rintro (_ | j) i
    · exact hV i
    · exact hU j i
  let F : Z → Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨(ρ z : Measure (ι → X)).real (Set.univ.pi V), measureReal_nonneg, by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  let G : Z × Set.Icc (0 : ℝ) 1 → Option J → ℝ := fun p j =>
    j.elim p.2.val fun i => (ρ p.1 : Measure (ι → X)).real (Set.univ.pi (U i))
  have hg : Continuous G := by
    refine continuous_pi ?_
    rintro (_ | j)
    · exact continuous_subtype_val.comp continuous_snd
    · exact (hc j).comp continuous_fst
  suffices Continuous F from
    (show Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) from continuous_subtype_val).comp this
  apply continuous_of_isClosed_graph
  have H := (isCompact_image_real_rectangles μ W hw).isClosed.preimage hg
  convert H using 1
  ext p
  change F p.1 = p.2 ↔ ∃ ν ∈ fixedMarginals ι μ,
    (fun j => (ν : Measure (ι → X)).real (Set.univ.pi (W j))) = G p
  constructor
  · intro hp
    refine ⟨ρ p.1, hρ _, ?_⟩
    funext j
    cases j with
    | none => exact congrArg Subtype.val hp
    | some j => rfl
  · rintro ⟨ν, hν, he⟩
    have e := hu p.1 ν hν (fun j => congrFun he (some j))
    subst ν
    exact Subtype.ext (congrFun he none)

end B0182
