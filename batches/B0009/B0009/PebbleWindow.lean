module

public import B0009.PebbleTransfer

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling
open Finset

def Frontier (g : Graph) (E W : Finset Nat) : Prop :=
  ∀ v ∈ E, g.parents v ⊆ E ∪ W

structure Window (g : Graph) (I J B W E : Finset Nat) : Prop where
  black : B ⊆ I ∪ E
  white : J ⊆ W ∪ E
  boundary : Frontier g E (I ∪ W)

variable {g : Graph} {I J B W E X Y H O : Finset Nat} {s t : Nat}

theorem Window.empty : Window g I J I J ∅ := by
  constructor <;> simp [Frontier]

theorem Window.join (u : Window g I J B W E) (v : Window g B W X Y H) :
    Window g I J X Y (E ∪ H) := by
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

private theorem cut_step {O' B' : Finset Nat} {n : Nat}
    (cut : ∃ U V E, Play g s U V (t-n) ∧ E.card ≤ n ∧ Window g V (U \ V) B (O \ B) E)
    (one : Window g B (O \ B) B' (O' \ B') H) (hcount : H.card ≤ 1) :
    ∃ U V E, Play g s U V ((t+1)-(n+1)) ∧ E.card ≤ n+1 ∧
      Window g V (U \ V) B' (O' \ B') E := by
  obtain ⟨U, V, E, run, hcard, w⟩ := cut
  rw [Nat.succ_sub_succ_eq_sub]
  exact ⟨U, V, E ∪ H, run, (card_union_le ..).trans (Nat.add_le_add hcard hcount), w.join one⟩

theorem Play.cut (h : Play g s O B t) (n : Nat) :
    ∃ U V E, Play g s U V (t-n) ∧ E.card ≤ n ∧ Window g V (U \ V) B (O \ B) E := by
  induction n generalizing O B t with
  | zero => exact ⟨O, B, ∅, h, Nat.zero_le _, .empty⟩
  | succ n ih =>
    cases h with
    | start => exact ⟨∅, ∅, ∅, by rw [Nat.zero_sub]; exact .start, Nat.zero_le _, .empty⟩
    | @white O B t v prev _ _ _ =>
      refine cut_step (H := ∅) (ih prev) ?_ (by simp)
      constructor
      · simp
      · exact fun x hx => by grind
      · simp [Frontier]
    | @black O B t v prev _ fresh ready _ =>
      refine cut_step (H := {v}) (ih prev) ?_ (by simp)
      constructor
      · exact fun x hx => by grind
      · exact fun x hx => by grind
      · intro w hw x hx
        obtain rfl := mem_singleton.mp hw
        have := ready hx
        grind
    | @removeWhite O B t v prev _ _ ready =>
      refine cut_step (H := {v}) (ih prev) ?_ (by simp)
      constructor
      · exact subset_union_left
      · exact fun x hx => by grind
      · intro w hw x hx
        obtain rfl := mem_singleton.mp hw
        have := ready hx
        grind
    | @removeBlack O B t v prev there =>
      refine cut_step (H := ∅) (ih prev) ?_ (by simp)
      constructor
      · exact (erase_subset ..).trans subset_union_left
      · exact fun x hx => by grind
      · simp [Frontier]

theorem phase_bound (g : Graph) (s L q : Nat) (marks : Finset Nat)
    (forced : ∀ E, g.target ∈ E → Frontier g E ∅ → marks ⊆ E)
    (phase : ∀ E W : Finset Nat, E.card ≤ L → W.card ≤ 2*s →
      Frontier g E W → (marks ∩ E).card ≤ q)
    (p t : Nat) (run : Complete g s t) (short : t ≤ p*L) : marks.card ≤ p*q := by
  have aux (n : Nat) (O B : Finset Nat) (u : Nat) (h : Play g s O B u) (le : u ≤ n*L) :
      ∃ E, Window g ∅ ∅ B (O \ B) E ∧ (marks ∩ E).card ≤ n*q := by
    induction n generalizing O B u with
    | zero =>
      have : u = 0 := by omega
      subst u
      cases h
      exact ⟨∅, Window.empty, by simp⟩
    | succ n ih =>
      obtain ⟨U, V, H, past, small, win⟩ := h.cut L
      obtain ⟨E, w, hcard⟩ := ih U V (u-L) past (by rw [Nat.succ_mul] at le; omega)
      have bound : (V ∪ (O \ B)).card ≤ 2*s := by
        have hi := (card_le_card past.valid.1).trans past.valid.2.2
        have ho := (card_le_card (sdiff_subset (s := O) (t := B))).trans h.valid.2.2
        exact (card_union_le _ _).trans (by omega)
      have num := phase H _ small bound win.boundary
      refine ⟨E ∪ H, w.join win, ?_⟩
      rw [inter_union_distrib_left, Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add hcard num)
  obtain ⟨E, win, hcard⟩ := aux p _ _ t run short
  have hit : g.target ∈ E := by simpa using win.black (mem_singleton_self _)
  have closed : Frontier g E ∅ := by simpa using win.boundary
  rw [inter_eq_left.mpr (forced E hit closed)] at hcard
  exact hcard

end B0009.Pebbling
