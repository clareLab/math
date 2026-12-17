module

public import B0006.Expansion

@[expose] public section

namespace B0006
open Finset Statements

variable {g : Graph} {s t d : Nat} {O B W : Finset Nat}

theorem Statements.Play.valid (h : Play g s O B t) :
    B ⊆ O ∧ O ⊆ g.vertices ∧ O.card ≤ s := by
  induction h with
  | start => simp
  | white _ hv _ room ih =>
    exact ⟨ih.1.trans (subset_insert ..), insert_subset hv ih.2.1, room⟩
  | black _ hv _ _ room ih =>
    exact ⟨insert_subset (mem_insert_self ..) (ih.1.trans (subset_insert ..)),
      insert_subset hv ih.2.1, room⟩
  | removeWhite _ _ hw _ ih =>
    exact ⟨fun _ h => mem_erase.mpr ⟨fun e => hw (e ▸ h), ih.1 h⟩,
      (erase_subset ..).trans ih.2.1, (card_erase_le ..).trans ih.2.2⟩
  | removeBlack _ _ ih =>
    exact ⟨erase_subset_erase _ ih.1, (erase_subset ..).trans ih.2.1,
      (card_erase_le ..).trans ih.2.2⟩

def Paid (g : Graph) (s d : Nat) (O B : Finset Nat) : Prop :=
  ∃ t, Play g s O B t ∧ t + 2 * B.card ≤ 4 * d + O.card

theorem Paid.mono (h : Paid g s d O B) : Paid g s (d+1) O B :=
  Exists.imp (fun _ ⟨run, _⟩ => ⟨run, by omega⟩) h

theorem Paid.fill (h : Paid g s d O B) (inside : W ⊆ g.vertices)
    (room : (O ∪ W).card ≤ s) : Paid g s d (O ∪ W) B := by
  induction W using Finset.induction_on with
  | empty => simpa
  | @insert v W _ ih =>
    rw [union_insert] at room ⊢
    obtain ⟨t, run, price⟩ := ih ((subset_insert ..).trans inside)
      ((card_le_card (subset_insert ..)).trans room)
    by_cases has : v ∈ O ∪ W
    · rw [insert_eq_of_mem has]
      exact ⟨t, run, price⟩
    exact ⟨t+1, run.white (inside (mem_insert_self ..)) has room,
      by rw [card_insert_of_notMem has]; omega⟩

theorem Paid.blacken {v : Nat} (h : Paid g s d O B) (hv : v ∈ g.vertices)
    (ready : g.parents v ⊆ O) (room : (insert v O).card ≤ s) :
    Paid g s (d+1) (insert v O) (insert v B) := by
  by_cases black : v ∈ B
  · have sub : B ⊆ O := h.choose_spec.1.valid.1
    rw [insert_eq_of_mem black, insert_eq_of_mem (sub black)]
    exact h.mono
  obtain ⟨t, run, price⟩ := h
  by_cases has : v ∈ O
  · have enough : g.parents v ⊆ O.erase v :=
      fun x hx => mem_erase.mpr ⟨fun e => g.loopless v hv (e ▸ hx), ready hx⟩
    rw [insert_eq_of_mem has]
    have cleared := run.removeWhite has black ready
    have played := cleared.black hv (notMem_erase _ _) enough
      (by rw [insert_erase has]; exact run.valid.2.2)
    rw [insert_erase has] at played
    exact ⟨_, played, by rw [card_insert_of_notMem black]; omega⟩
  exact ⟨_, run.black hv has ready room,
    by rw [card_insert_of_notMem black, card_insert_of_notMem has]; omega⟩

theorem Paid.release {v : Nat} (h : Paid g s d O B) (hv : v ∈ B) :
    Paid g s d (O.erase v) (B.erase v) := by
  obtain ⟨t, run, price⟩ := h
  have there := run.valid.1 hv
  have := card_pos.mpr (show O.Nonempty from ⟨v, there⟩)
  have := card_pos.mpr (show B.Nonempty from ⟨v, hv⟩)
  exact ⟨_, run.removeBlack hv, by rw [card_erase_of_mem hv, card_erase_of_mem there]; omega⟩

end B0006
