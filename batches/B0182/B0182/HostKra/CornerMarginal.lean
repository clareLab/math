module

public import B0182.HostKra.CornerEquivariance

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

variable {m n : ℕ} {φ : (Fin m → Bool) → Fin n → Bool}

def cornerEmbedding (hi : Function.Injective φ)
    (ho : φ (fun _ => false) = fun _ => false) :
    cubeCornerIndices m ↪ cubeCornerIndices n where
  toFun v := ⟨φ v.val, fun h => v.property
    (hi ((show φ v.val = fun _ => false from h).trans ho.symm))⟩
  inj' _ _ h := Subtype.ext (hi (congrArg Subtype.val h))

theorem faceMap_false_origin (m : ℕ) :
    faceMap m false (fun _ => false) = (fun _ => false) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [faceMap]
  · simp [faceMap, Fin.insertNth_last']

theorem faceMap_false_injective (m : ℕ) : Function.Injective (faceMap m false) := by
  intro u v h
  funext i
  simpa [faceMap, Fin.insertNth_last'] using congrFun h i.castSucc

def cornerFace (m : ℕ) : cubeCornerIndices m ↪ cubeCornerIndices (m + 1) :=
  cornerEmbedding (faceMap_false_injective m) (faceMap_false_origin m)

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [AddAction Γ X] (μ : ProbabilityMeasure X)

theorem map_cornerDistribution_of_map_cubeMeasure (hi : Function.Injective φ)
    (ho : φ (fun _ => false) = fun _ => false)
    (hφ : (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ φ) =
      (cubeMeasure Γ μ m : Measure ((Fin m → Bool) → X))) :
    ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).map
      (fun c => c ∘ cornerEmbedding hi ho) = cornerDistribution Γ μ m x := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let ρ := (cubeMeasure Γ μ m : Measure ((Fin m → Bool) → X))
  let p := fun c : (Fin m → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin m → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices m → _)
  let P := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let Q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let D := fun c : (Fin n → Bool) → X => c ∘ φ
  let R := fun c : cubeCornerIndices n → X => c ∘ cornerEmbedding hi ho
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hP : Measurable P := measurable_pi_apply _
  have hQ : Measurable Q := measurable_comp_right _
  have hD : Measurable D := measurable_comp_right _
  have hR : Measurable R := measurable_comp_right _
  have h₁ := condDistrib_comp (μ := ν) hP.aemeasurable hQ.aemeasurable hR
  have h₂ := condDistrib_map (ν := ν) (f := D) hp.aemeasurable hq.aemeasurable hD.aemeasurable
  have hmap : ν.map P = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  have he : p ∘ D = P := by
    funext c
    simp only [p, D, P, Function.comp_apply, ho]
  have transport (η : Measure ((Fin m → Bool) → X)) [IsFiniteMeasure η] (h : η = ρ) :
      condDistrib q p η = condDistrib q p ρ := by
    subst η
    rfl
  rw [transport _ hφ, he, hmap] at h₂
  rw [hmap] at h₁
  filter_upwards [h₁, h₂] with x hx hy
  rw [Kernel.map_apply _ hR] at hx
  exact hx.symm.trans hy.symm

theorem map_cornerFace_cornerDistribution (m : ℕ) :
    ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ (m + 1) x).map
      (fun c => c ∘ cornerFace m) = cornerDistribution Γ μ m x :=
  map_cornerDistribution_of_map_cubeMeasure Γ μ (faceMap_false_injective m)
    (faceMap_false_origin m) (map_faceRestriction_cubeMeasure Γ μ m false)

end B0182
