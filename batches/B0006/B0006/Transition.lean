module

public import B0006.Pebbling

@[expose] public section

namespace B0006
open Finset Statements

def ParentClosed (g : Graph) (E W : Finset Nat) : Prop :=
  ∀ v ∈ E, g.parents v ⊆ E ∪ W

structure Transition (g : Graph) (I J B W E : Finset Nat) : Prop where
  black : B ⊆ I ∪ E
  white : J ⊆ W ∪ E
  boundary : ParentClosed g E (I ∪ W)

variable {g : Graph} {I J B W E X Y H O : Finset Nat} {s t : Nat}

theorem Transition.empty : Transition g I J I J ∅ := by
  constructor <;> simp [ParentClosed]

theorem Transition.join (u : Transition g I J B W E) (v : Transition g B W X Y H) :
    Transition g I J X Y (E ∪ H) := by
  obtain ⟨hb, hw, he⟩ := u
  obtain ⟨hx, hy, hh⟩ := v
  constructor
  · intro i hi
    have := hx hi
    grind
  · intro i hi
    have := hw hi
    grind
  · intro i hi j hj
    rcases mem_union.mp hi with a | b
    · have := he i a hj
      grind
    · have := hh i b hj
      grind

private theorem split_step {O' B' : Finset Nat} {n : Nat}
    (hsplit : ∃ U V E, Play g s U V (t-n) ∧ E.card ≤ n ∧ Transition g V (U \ V) B (O \ B) E)
    (one : Transition g B (O \ B) B' (O' \ B') H) (hH : H.card ≤ 1) :
    ∃ U V E, Play g s U V ((t+1)-(n+1)) ∧ E.card ≤ n+1 ∧
      Transition g V (U \ V) B' (O' \ B') E := by
  obtain ⟨U, V, E, run, hlen, w⟩ := hsplit
  rw [Nat.succ_sub_succ_eq_sub]
  exact ⟨U, V, E ∪ H, run, (card_union_le ..).trans (Nat.add_le_add hlen hH), w.join one⟩

theorem Statements.Play.split (h : Play g s O B t) (n : Nat) :
    ∃ U V E, Play g s U V (t-n) ∧ E.card ≤ n ∧ Transition g V (U \ V) B (O \ B) E := by
  induction n generalizing O B t with
  | zero => exact ⟨O, B, ∅, h, Nat.zero_le _, .empty⟩
  | succ n ih =>
    cases h with
    | start => exact ⟨∅, ∅, ∅, by rw [Nat.zero_sub]; exact .start, Nat.zero_le _, .empty⟩
    | @white O B t v prev _ _ _ =>
      refine split_step (H := ∅) (ih prev) ?_ (by simp)
      constructor
      · simp
      · exact fun x hx => by grind
      · simp [ParentClosed]
    | @black O B t v prev _ fresh ready _ =>
      refine split_step (H := {v}) (ih prev) ?_ (by simp)
      constructor
      · exact fun x hx => by grind
      · exact fun x hx => by grind
      · intro w hw x hx
        obtain rfl := mem_singleton.mp hw
        have := ready hx
        grind
    | @removeWhite O B t v prev _ _ ready =>
      refine split_step (H := {v}) (ih prev) ?_ (by simp)
      constructor
      · exact subset_union_left
      · exact fun x hx => by grind
      · intro w hw x hx
        obtain rfl := mem_singleton.mp hw
        have := ready hx
        grind
    | @removeBlack O B t v prev there =>
      refine split_step (H := ∅) (ih prev) ?_ (by simp)
      constructor
      · exact (erase_subset ..).trans subset_union_left
      · exact fun x hx => by grind
      · simp [ParentClosed]

theorem phase_bound (g : Graph) (s L q : Nat) (M : Finset Nat)
    (forced : ∀ E, g.target ∈ E → ParentClosed g E ∅ → M ⊆ E)
    (phase : ∀ E W : Finset Nat, E.card ≤ L → W.card ≤ 2*s →
      ParentClosed g E W → (M ∩ E).card ≤ q)
    (p t : Nat) (run : Complete g s t) (short : t ≤ p*L) : M.card ≤ p*q := by
  have aux (n : Nat) (O B : Finset Nat) (u : Nat) (h : Play g s O B u) (le : u ≤ n*L) :
      ∃ E, Transition g ∅ ∅ B (O \ B) E ∧ (M ∩ E).card ≤ n*q := by
    induction n generalizing O B u with
    | zero =>
      have : u = 0 := by omega
      subst u
      cases h
      exact ⟨∅, Transition.empty, by simp⟩
    | succ n ih =>
      obtain ⟨U, V, H, past, small, win⟩ := h.split L
      obtain ⟨E, w, hlen⟩ := ih U V (u-L) past (by rw [Nat.succ_mul] at le; omega)
      have bound : (V ∪ (O \ B)).card ≤ 2*s := by
        have hi := (card_le_card past.valid.1).trans past.valid.2.2
        have ho := (card_le_card (sdiff_subset (s := O) (t := B))).trans h.valid.2.2
        exact (card_union_le _ _).trans (by omega)
      have num := phase H _ small bound win.boundary
      refine ⟨E ∪ H, w.join win, ?_⟩
      rw [inter_union_distrib_left, Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add hlen num)
  obtain ⟨E, win, hlen⟩ := aux p _ _ t run short
  have hit : g.target ∈ E := by simpa using win.black (mem_singleton_self _)
  have closed : ParentClosed g E ∅ := by simpa using win.boundary
  rw [inter_eq_left.mpr (forced E hit closed)] at hlen
  exact hlen

end B0006
