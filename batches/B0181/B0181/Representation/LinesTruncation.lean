module

public import B0178.Configuration.PartialLinearSpace
public import B0181.Representation.Projection

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Module

variable {α : Type} [Finite α] {𝓛 : Set (Set α)} {K : Type} [DivisionRing K]

theorem ncard_le_of_linearIndepOn {n : ℕ} {w : α → Fin n → K} {I : Set α}
    (h : LinearIndepOn K w I) : I.ncard ≤ n := by
  have : Fintype I := Fintype.ofFinite I
  have h' := LinearIndependent.fintype_card_le_finrank h
  rw [Module.finrank_fin_fun] at h'
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h'

theorem exists_rows_matroidOfLines [Infinite K] (h𝓛 : IsPartialLinearSpace 𝓛) {V : Type}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (u : α → V)
    (hu : ∀ S : Set α, S.ncard ≤ 3 → (IsIndepOfLines 𝓛 S ↔ LinearIndepOn K u S)) :
    ∃ w : α → Fin 3 → K, ∀ I : Set α,
      (matroidOfLines 𝓛 h𝓛).Indep I ↔ LinearIndependent K (fun i : I => w i) := by
  obtain ⟨f, hf⟩ := exists_linearMap_linearIndepOn (K := K) (β := α) 3 (finrank K V) V rfl u
  refine ⟨f ∘ u, fun I => ?_⟩
  change IsIndepOfLines 𝓛 I ↔ LinearIndepOn K (f ∘ u) I
  constructor
  · intro hI
    have h3 := ncard_le_three_of_isIndepOfLines hI
    exact hf I h3 ((hu I h3).1 hI)
  · intro hI
    have h3 := ncard_le_of_linearIndepOn hI
    exact (hu I h3).2 (LinearIndepOn.of_comp f hI)

end B0181
