module

public import B0007.Certificate
public import B0007.TestFamily

@[expose] public section

namespace B0007
open Statements Finset

theorem two_blocks (V : Finset ℕ) (d N : ℕ) :
    ∃ tests : Finset Assignment,
      tests.card ≤ (2 * (2 ^ certificateBound V.card d * N + 1)) ^ 2 ∧
      ∀ f, Width f d → Indexed f N →
        ((∀ a, Completes f V a) ↔ ∀ a ∈ tests, Completes f V a) := by
  obtain ⟨tests, size, cover⟩ := exists_universal_set N (certificateBound V.card d)
  refine ⟨tests, size, fun f width idx => ⟨fun h a _ => h a, fun htests a => ?_⟩⟩
  by_contra bad
  obtain ⟨I, small, _, occurs, fixed⟩ := exists_falsifying_subcube width bad
  have bound : ∀ i ∈ I, i < N := fun i hi => by
    obtain ⟨c, hc, l, hl, rfl⟩ := occurs i hi
    exact idx c hc l hl
  obtain ⟨b, hb, matchI⟩ := cover I bound small a
  exact fixed b matchI (htests b hb)

end B0007
