module

public import B0182.HostKra.CubeMorphism

@[expose] public section

namespace B0182

open MeasureTheory

variable {m n : ℕ} {φ : (Fin m → Bool) → Fin n → Bool}

theorem exists_coordinate_of_notMem_range (hm : IsCubeMorphism φ)
    (h0 : (fun _ => false) ∉ Set.range φ) :
    (∃ i, ∀ v, φ v i = true) ∨ ∃ i j, ∀ v, φ v i = !(φ v j) := by
  classical
  by_contra! h
  let v : Fin m → Bool := fun k => decide (∃ i, ∀ u, φ u i = !(u k))
  apply h0
  refine ⟨v, funext fun i => ?_⟩
  rcases hm i with ⟨b, hb⟩ | ⟨k, b, hb⟩
  · obtain ⟨u, hu⟩ := h.1 i
    exact (hb v).trans ((hb u).symm.trans (Bool.eq_false_iff.2 hu))
  · cases b with
    | false =>
      have he : v k = false := by
        apply Bool.eq_false_iff.2
        intro hv
        obtain ⟨j, hj⟩ := of_decide_eq_true hv
        obtain ⟨u, hu⟩ := h.2 i j
        exact hu (by simp [hb, hj])
      simp [hb, he]
    | true =>
      have he : v k = true := decide_eq_true ⟨i, fun u => by simp [hb]⟩
      simp [hb, he]

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ]

theorem exists_measurePreserving_of_notMem_range (hm : IsCubeMorphism φ)
    (h0 : (fun _ => false) ∉ Set.range φ) (γ : Γ) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    ∃ S, MeasurePreserving S ν ν ∧
      (∀ c, S c (fun _ => false) = γ +ᵥ c (fun _ => false)) ∧ ∀ c, S c ∘ φ = c ∘ φ := by
  intro ν
  have hp (i : Fin n) (b : Bool) (δ : Γ) : MeasurePreserving (sideVAdd i b δ) ν ν :=
    ⟨measurable_sideVAdd Γ i b δ, map_sideVAdd_cubeMeasure Γ μ n i b δ⟩
  rcases exists_coordinate_of_notMem_range hm h0 with ⟨i, hi⟩ | ⟨i, j, hij⟩
  · refine ⟨_, hp i false γ, fun c => by simp [sideVAdd], fun c => ?_⟩
    funext v
    simp [sideVAdd, hi]
  · refine ⟨_, (hp i false γ).comp (hp j true (-γ)), fun c => by simp [sideVAdd], fun c => ?_⟩
    funext v
    cases hv : φ v j <;> simp [sideVAdd, hij, hv]

end B0182
