module

public import B0198.Cohomology.SplittingTower
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain UniformSpace

variable {K E : Type} [Field K] [Field E] [Algebra K E] [NumberField K] [NumberField E]

theorem finite_completion_map (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : v.adicCompletion K →+* w.adicCompletion E),
      j.comp (algebraMap K (v.adicCompletion K)) =
        (algebraMap E (w.adicCompletion E)).comp (algebraMap K E) := by
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨w.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) w.ne_bot⟩
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let f := algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation E))
  have hf : Continuous f :=
    (IsDedekindDomain.HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K E v w).continuous
  let e := IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv E w
  refine ⟨v, (e.symm.toRingHom.comp
    (Completion.mapRingHom f hf)).comp
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv K v).toRingHom, ?_⟩
  apply RingHom.ext
  intro x
  exact congrArg e.symm
    (Completion.mapRingHom_coe hf (algebraMap K (WithVal (v.valuation K)) x))

theorem infinite_completion_map (w : InfinitePlace E) :
    ∃ (v : InfinitePlace K) (j : v.Completion →+* w.Completion),
      j.comp (algebraMap K v.Completion) =
        (algebraMap E w.Completion).comp (algebraMap K E) := by
  let v := w.comap (algebraMap K E)
  let : w.1.LiesOver v.1 := ⟨rfl⟩
  refine ⟨v, AbsoluteValue.Completion.map v.1 w.1, ?_⟩
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, AbsoluteValue.Completion.algebraMap_def,
    AbsoluteValue.Completion.map_coe, AbsoluteValue.Completion.algebraMap_def]
  simp [WithAbs.map_apply, WithAbs.algebraMap_right_apply]

end B0198.Cohomology
