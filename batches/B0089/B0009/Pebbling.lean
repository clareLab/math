module

public import B0009.Tradeoff

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling
open Finset Resolution

structure Graph where
  vertices : Finset Nat
  target : Nat
  parents : Nat → Finset Nat
  goal : target ∈ vertices
  closed : ∀ v ∈ vertices, parents v ⊆ vertices
  loopless : ∀ v ∈ vertices, v ∉ parents v

inductive Play (g : Graph) (s : Nat) : Finset Nat → Finset Nat → Nat → Prop
  | start : Play g s ∅ ∅ 0
  | white {O B t v} (prev : Play g s O B t) (vertex : v ∈ g.vertices)
      (free : v ∉ O) (hspace : (insert v O).card ≤ s) :
      Play g s (insert v O) B (t+1)
  | black {O B t v} (prev : Play g s O B t) (vertex : v ∈ g.vertices)
      (free : v ∉ O) (ready : g.parents v ⊆ O) (hspace : (insert v O).card ≤ s) :
      Play g s (insert v O) (insert v B) (t+1)
  | removeWhite {O B t v} (prev : Play g s O B t) (there : v ∈ O) (white : v ∉ B)
      (ready : g.parents v ⊆ O) : Play g s (O.erase v) B (t+1)
  | removeBlack {O B t v} (prev : Play g s O B t) (there : v ∈ B) :
      Play g s (O.erase v) (B.erase v) (t+1)

def Complete (g : Graph) (s t : Nat) := Play g s {g.target} {g.target} t

variable {g : Graph} {s t d : Nat} {O B W : Finset Nat}

theorem Play.valid (h : Play g s O B t) :
    B ⊆ O ∧ O ⊆ g.vertices ∧ O.card ≤ s := by
  induction h with
  | start => simp
  | white _ hv _ hspace ih =>
    exact ⟨ih.1.trans (subset_insert ..), insert_subset hv ih.2.1, hspace⟩
  | black _ hv _ _ hspace ih =>
    exact ⟨insert_subset (mem_insert_self ..) (ih.1.trans (subset_insert ..)),
      insert_subset hv ih.2.1, hspace⟩
  | removeWhite _ _ hw _ ih =>
    exact ⟨fun _ h => mem_erase.mpr ⟨fun e => hw (e ▸ h), ih.1 h⟩,
      (erase_subset ..).trans ih.2.1, (card_erase_le ..).trans ih.2.2⟩
  | removeBlack _ _ ih =>
    exact ⟨erase_subset_erase _ ih.1, (erase_subset ..).trans ih.2.1,
      (card_erase_le ..).trans ih.2.2⟩

def Reachable (g : Graph) (s d : Nat) (O B : Finset Nat) : Prop :=
  ∃ t, Play g s O B t ∧ t + 2 * B.card ≤ 4 * d + O.card

theorem Reachable.mono (h : Reachable g s d O B) : Reachable g s (d+1) O B := by
  obtain ⟨t, run, hcard⟩ := h
  exact ⟨t, run, by omega⟩

theorem Reachable.fill (h : Reachable g s d O B) (inside : W ⊆ g.vertices)
    (hspace : (O ∪ W).card ≤ s) : Reachable g s d (O ∪ W) B := by
  induction W using Finset.induction_on with
  | empty => simpa
  | @insert v W _ ih =>
    rw [union_insert] at hspace ⊢
    obtain ⟨t, run, hcard⟩ := ih ((subset_insert ..).trans inside)
      ((card_le_card (subset_insert ..)).trans hspace)
    by_cases has : v ∈ O ∪ W
    · rw [insert_eq_of_mem has]
      exact ⟨t, run, hcard⟩
    exact ⟨t+1, run.white (inside (mem_insert_self ..)) has hspace,
      by rw [card_insert_of_notMem has]; omega⟩

theorem Reachable.blacken {v : Nat} (h : Reachable g s d O B) (hv : v ∈ g.vertices)
    (ready : g.parents v ⊆ O) (hspace : (insert v O).card ≤ s) :
    Reachable g s (d+1) (insert v O) (insert v B) := by
  by_cases black : v ∈ B
  · have sub : B ⊆ O := h.choose_spec.1.valid.1
    rw [insert_eq_of_mem black, insert_eq_of_mem (sub black)]
    exact h.mono
  obtain ⟨t, run, hcard⟩ := h
  by_cases has : v ∈ O
  · have enough : g.parents v ⊆ O.erase v :=
      fun x hx => mem_erase.mpr ⟨fun e => g.loopless v hv (e ▸ hx), ready hx⟩
    rw [insert_eq_of_mem has]
    have cleared := run.removeWhite has black ready
    have played := cleared.black hv (notMem_erase _ _) enough
      (by rw [insert_erase has]; exact run.valid.2.2)
    rw [insert_erase has] at played
    exact ⟨_, played, by rw [card_insert_of_notMem black]; omega⟩
  exact ⟨_, run.black hv has ready hspace,
    by rw [card_insert_of_notMem black, card_insert_of_notMem has]; omega⟩

theorem Reachable.release {v : Nat} (h : Reachable g s d O B) (hv : v ∈ B) :
    Reachable g s d (O.erase v) (B.erase v) := by
  obtain ⟨t, run, hcard⟩ := h
  have there := run.valid.1 hv
  have := card_pos.mpr (show O.Nonempty from ⟨v, there⟩)
  have := card_pos.mpr (show B.Nonempty from ⟨v, hv⟩)
  exact ⟨_, run.removeBlack hv, by rw [card_erase_of_mem hv, card_erase_of_mem there]; omega⟩

def axiomAt (g : Graph) (v : Nat) : Clause :=
  insert (v, true) ((g.parents v).image fun i => (i, false))

def formula (g : Graph) : BlockCNF :=
  insert {(g.target, false)} (g.vertices.image (axiomAt g))

end B0009.Pebbling
