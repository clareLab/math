module

public import B0007.Failed

@[expose] public section

namespace B0007
open Statements Finset

theorem or_lower {S : Finset ℕ} {f : CNF} {d : ℕ} (width : Width f d) (Y : Finset ℕ)
    (encodes : ∀ a, Completes f S a ↔ ∃ i ∈ Y, a i = true) :
    Y.card ≤ radius S.card d := by
  obtain ⟨I, small, _, _, frozen⟩ :=
    failed_cylinder (V := S) (a := fun _ => false) width (by simp [encodes])
  refine (card_le_card fun i hi => ?_).trans small
  by_contra miss
  refine frozen (fun j => decide (j = i)) (fun j hj => ?_) ((encodes _).mpr ⟨i, hi, by simp⟩)
  simp [show j ≠ i from fun eq => miss (eq ▸ hj)]

end B0007
