module

public import B0017.ModelLog

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def dot (u x : V) : Fin 2 := u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2

theorem dot_add : ∀ u x y : V, dot u (x + y) = dot u x + dot u y := by
  decide +kernel

def fanoRank (t : Label → Bool) (s : Finset Label) : ℕ :=
  if s.card ≤ 1 then s.card else if s.card = 2 ∨ ∃ a, t a = true ∧ s ⊆ line a then 2 else 3

theorem fanoRank_le (t : Label → Bool) (s : Finset Label) : fanoRank t s ≤ 3 := by
  unfold fanoRank
  split_ifs <;> omega

theorem point_unique : ∀ i j a : Label, i ≠ j → i ∈ line a → j ∈ line a → a = point i j := by
  decide +kernel

theorem inPairClosure_iff {t : Label → Bool} {s : Finset Label} {i j : Label}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    (∀ k ∈ s, InPairClosure t i j k) ↔ (s.card = 2 ∨ ∃ a, t a = true ∧ s ⊆ line a) := by
  obtain ⟨li, lj⟩ := on_line i j ne
  have pair : {i, j} ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  constructor
  · intro h
    by_cases out : ∃ k ∈ s, k ≠ i ∧ k ≠ j
    · obtain ⟨k, hk, ki, kj⟩ := out
      rcases h k hk with eq | eq | ⟨_, keep⟩
      · exact (ki eq).elim
      · exact (kj eq).elim
      refine Or.inr ⟨point i j, keep, fun l hl => ?_⟩
      rcases h l hl with eq | eq | ⟨on_, _⟩
      · exact eq ▸ li
      · exact eq ▸ lj
      · exact on_
    · push Not at out
      left
      have eq : s = {i, j} := by
        apply Subset.antisymm _ pair
        intro k hk
        by_cases ki : k = i
        · simp [ki]
        · simp [out k hk ki]
      rw [eq, card_pair ne]
  · rintro (two | ⟨a, keep, sub⟩) k hk
    · have eq : s = {i, j} := (eq_of_subset_of_card_le pair (by rw [two, card_pair ne])).symm
      rw [eq] at hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with eq | eq
      · exact Or.inl eq
      · exact Or.inr (Or.inl eq)
    · have ha := point_unique i j a ne (sub hi) (sub hj)
      subst ha
      by_cases ki : k = i
      · exact Or.inl ki
      by_cases kj : k = j
      · exact Or.inr (Or.inl kj)
      exact Or.inr (Or.inr ⟨sub hk, keep⟩)

theorem fanoRank_map (σ : Label ↪ Label) (τ : Label → Label) (onto : Function.Surjective τ)
    (lines : ∀ a, (line a).map σ = line (τ a)) (t : Label → Bool) (s : Finset Label) :
    fanoRank t (s.map σ) = fanoRank (t ∘ τ) s := by
  have sub (a : Label) : s.map σ ⊆ line (τ a) ↔ s ⊆ line a := by
    rw [← lines a, map_subset_map]
  have ex : (∃ b, t b = true ∧ s.map σ ⊆ line b) ↔ ∃ a, (t ∘ τ) a = true ∧ s ⊆ line a := by
    constructor
    · rintro ⟨b, tb, hb⟩
      obtain ⟨a, rfl⟩ := onto b
      exact ⟨a, tb, (sub a).mp hb⟩
    · rintro ⟨a, ta, ha⟩
      exact ⟨τ a, ta, (sub a).mpr ha⟩
  unfold fanoRank
  simp only [card_map, ex]

theorem plane_meet_card : ∀ s : Finset Label,
    Fintype.card {v : V // ∀ i ∈ s, ortho i v} = 2 ^ (3 - fanoRank (fun _ => true) s) := by
  decide +kernel

variable {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (W × E)}

theorem projImage_rank (al : PlaneImages H) (full : PairImages H) (s : Finset Label) :
    Nat.card ↥(projImage (s.inf H)) = 2 ^ (3 - fanoRank (dependentLines H) s) := by
  rcases Nat.lt_trichotomy s.card 1 with empty | one | many
  · have eq : s = ∅ := card_eq_zero.mp (by omega)
    subst eq
    rw [inf_empty, projImage_top, AddSubgroup.card_top]
    simp [fanoRank, Nat.card_eq_fintype_card, V]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp one
    rw [inf_singleton]
    change Nat.card ↥(projImage (H i) : Set V) = _
    rw [al i, plane_size]
    simp [fanoRank]
  · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp many
    rw [projImage_card al full hi hj ne]
    simp only [inPairClosure_iff hi hj ne]
    have big : ¬ s.card ≤ 1 := by omega
    by_cases hc : s.card = 2 ∨ ∃ a, dependentLines H a = true ∧ s ⊆ line a
    · simp only [fanoRank, big, hc, ite_true, ite_false]
      rfl
    · simp only [fanoRank, big, hc, ite_false]
      rfl

end B0051
