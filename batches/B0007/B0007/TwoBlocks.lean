module

public import B0007.Failed
public import B0007.TestFamily

@[expose] public section

namespace B0007
open Statements Finset

theorem two_blocks (V : Finset ℕ) (d N : ℕ) :
    ∃ rows : Finset Assignment,
      rows.card ≤ (2 * (2 ^ radius V.card d * N + 1)) ^ 2 ∧
      ∀ f, Width f d → Indexed f N →
        ((∀ a, Completes f V a) ↔ ∀ a ∈ rows, Completes f V a) := by
  obtain ⟨rows, size, cover⟩ := test_family N (radius V.card d)
  refine ⟨rows, size, fun f width idx => ⟨fun h a _ => h a, fun pass a => ?_⟩⟩
  by_contra bad
  obtain ⟨I, small, _, occurs, frozen⟩ := failed_cylinder width bad
  have bound : ∀ i ∈ I, i < N := fun i hi => by
    obtain ⟨c, hc, l, hl, rfl⟩ := occurs i hi
    exact idx c hc l hl
  obtain ⟨b, hb, matchI⟩ := cover I bound small a
  exact frozen b matchI (pass b hb)

end B0007
