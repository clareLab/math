module

public import B0182.HostKra.FourierSigma
public import B0182.HostKra.CubeSimplicial

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [mX : MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] (μ : ProbabilityMeasure X)

theorem fourierSigma_mono : Monotone (fourierSigma Γ μ) := by
  refine monotone_nat_of_le_succ fun d A hA => ?_
  obtain ⟨hA, B, hB, he⟩ := hA
  let o := fun _ : Fin (d + 1) => false
  let t := fun _ : Fin (d + 2) => false
  have hφ : faceMap (d + 1) false o = t := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [faceMap, t]
    · simp [faceMap, t, o, Fin.insertNth_last']
  have hsub : faceMap (d + 1) false '' {o}ᶜ ⊆ {t}ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hv'
    apply hv
    have e : faceMap (d + 1) false v = faceMap (d + 1) false o :=
      (show faceMap (d + 1) false v = t from hv').trans hφ.symm
    show v = o
    funext i
    simpa [faceMap, Fin.insertNth_last'] using congrFun e i.castSucc
  have hm : Measurable[coordinateSigma {t}ᶜ, coordinateSigma {o}ᶜ]
      (faceRestriction (X := X) false) := by
    rw [measurable_iff_comap_le, comap_faceRestriction]
    exact coordinateSigma_mono hsub
  refine ⟨hA, _, hm hB, ?_⟩
  have hp : MeasurePreserving (faceRestriction false)
      (cubeMeasure Γ μ (d + 2) : Measure ((Fin (d + 2) → Bool) → X))
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) :=
    ⟨measurable_faceRestriction _, map_faceRestriction_cubeMeasure Γ μ _ _⟩
  filter_upwards [hp.quasiMeasurePreserving.ae he] with c hc
  change c t ∈ A ↔ faceRestriction false c ∈ B
  rw [← hφ]
  exact hc

end B0182
