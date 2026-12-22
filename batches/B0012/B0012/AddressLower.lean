module

public import B0012.AddressIndex
public import B0012.AddressGame

@[expose] public section

namespace B0012.Address
open Statements Finset

theorem build (m : ℕ) :
    ∃ f : CNF, Width f 3 ∧ vars f.toFinset ⊆ outerBits m ∪ remaining (selectors m) (query m) ∧
      ∀ a : Assignment, Fails (selectors m) (query m) f.toFinset a ↔
        ∀ z : Addr m, a (tag (input z)) = false := by
  obtain ⟨f, w, closed, e⟩ := read_matrix m
  refine ⟨f, w, closed, fun a => ?_⟩
  let y : Addr m → Bool := a ∘ tag ∘ input
  constructor
  · intro bad z
    by_contra! on
    have pos : ∃ t, y t = true := ⟨z, by simpa [y] using on⟩
    obtain ⟨x, all⟩ := strategy_of_input pos
    obtain ⟨b, hb⟩ := lift first (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)) x
    obtain ⟨u, no⟩ := bad b
    obtain ⟨v, hv⟩ := all (u ∘ tag ∘ table)
    obtain ⟨r, hr⟩ := lift last (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) v
    apply (falsified_iff f _).mp (no r)
    rw [e, hb, hr]
    exact hv
  intro absent b
  by_contra fails
  have win : ∃ x, ∀ u, ∃ v, check y x u v := by
    refine ⟨b ∘ tag ∘ first, fun u => ?_⟩
    obtain ⟨s, hs⟩ := lift table (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) u
    by_contra! no
    apply fails
    refine ⟨s, fun v => (falsified_iff f _).mpr ?_⟩
    rw [ne_eq, e, hs]
    exact no _
  obtain ⟨t, truth⟩ := input_of_strategy win
  exact Bool.false_ne_true ((absent t).symm.trans truth)

theorem lower (m : ℕ) :
    ∃ f : CNF, Width f 3 ∧
      vars f.toFinset ⊆ outerBits m ∪ remaining (selectors m) (query m) ∧
      Fails (selectors m) (query m) f.toFinset (fun _ => false) ∧
      ∀ I : Finset ℕ, (∀ a : Assignment, (∀ i ∈ I, a i = false) →
        Fails (selectors m) (query m) f.toFinset a) → m^3 ≤ I.card := by
  obtain ⟨f, w, scope, reads⟩ := build m
  refine ⟨f, w, scope, (reads _).mpr (fun _ => rfl), ?_⟩
  intro I freeze
  rw [← inputs m]
  apply card_le_card
  intro i hi
  obtain ⟨z, _, e⟩ := mem_image.mp hi
  by_contra fresh
  let a : Assignment := fun j => decide (i = j)
  have no : Fails (selectors m) (query m) f.toFinset a :=
    freeze a (fun j hj => by simp [a, show i ≠ j from fun h => fresh (h.symm ▸ hj)])
  have eq := (reads a).mp no z
  change tag (input z) = i at e
  simp [a, e] at eq

end B0012.Address
