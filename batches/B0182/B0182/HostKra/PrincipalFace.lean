module

public import B0182.HostKra.CubeMorphism

@[expose] public section

namespace B0182

variable {n : ℕ}

def vertexWeight (v : Fin n → Bool) : ℕ :=
  Fintype.card {i // v i = true}

theorem exists_cubeMorphism_Iic (v : Fin n → Bool) :
    ∃ φ : (Fin (vertexWeight v) → Bool) → Fin n → Bool,
      IsCubeMorphism φ ∧ Function.Injective φ ∧ Set.range φ = Set.Iic v ∧
        φ (fun _ => true) = v ∧ φ '' {fun _ => true}ᶜ = Set.Iio v := by
  let e : {i // v i = true} ≃ Fin (vertexWeight v) := Fintype.equivFin _
  let φ := fun (w : Fin (vertexWeight v) → Bool) (i : Fin n) =>
    if h : v i = true then w (e ⟨i, h⟩) else false
  have hm : IsCubeMorphism φ := by
    intro i
    by_cases h : v i = true
    · exact Or.inr ⟨e ⟨i, h⟩, false, fun w => by simp [φ, h]⟩
    · exact Or.inl ⟨false, fun w => by simp [φ, h]⟩
  have hi : Function.Injective φ := by
    intro w w' he
    funext j
    obtain ⟨⟨i, hi⟩, rfl⟩ := e.surjective j
    simpa [φ, hi] using congrFun he i
  have ht : φ (fun _ => true) = v := by
    funext i
    cases h : v i <;> simp [φ, h]
  have hr : Set.range φ = Set.Iic v := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      change φ u ≤ v
      intro i
      by_cases h : v i = true
      · rw [h]
        exact le_top
      · simp [φ, h]
    · intro hw
      refine ⟨fun j => w (e.symm j).val, funext fun i => ?_⟩
      by_cases h : v i = true
      · simp [φ, h]
      · have hi := (show w ≤ v from hw) i
        rw [Bool.eq_false_iff.2 h] at hi
        simpa [φ, h] using (le_bot_iff.1 hi).symm
  refine ⟨φ, hm, hi, hr, ht, ?_⟩
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hle : φ u ∈ Set.Iic v := hr ▸ Set.mem_range_self u
    exact lt_of_le_of_ne hle fun e' => hu (hi (e'.trans ht.symm))
  · intro hw
    obtain ⟨u, rfl⟩ := hr.symm.subset (Set.mem_Iic.2 (Set.mem_Iio.1 hw).le)
    exact ⟨u, fun h => (Set.mem_Iio.1 hw).ne ((congrArg φ h).trans ht), rfl⟩

end B0182
