module

public import B0097.IntervalPartition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Push

@[expose] public section

namespace B0097

open Finset

variable {n : ℕ}

def IsOddDistanceSet (S r : Finset (Fin n)) : Prop :=
  ∀ x, x ∈ r ↔ x ∉ S ∧ finRotate n x ∉ r

theorem exists_iterate_finRotate_eq (x y : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x = y := by
  have := x.neZero
  refine ⟨(y - x).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

theorem exists_isOddDistanceSet (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ r, IsOddDistanceSet S r := by
  obtain ⟨y, hy⟩ := hS
  have hreach (x : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x ∈ S := by
    obtain ⟨t, h⟩ := exists_iterate_finRotate_eq x y
    exact ⟨t, h ▸ hy⟩
  let dist (x : Fin n) := Nat.find (hreach x)
  have succ (x : Fin n) (hx : x ∉ S) : dist x = dist (finRotate n x) + 1 := by
    apply (Nat.find_eq_iff (hreach x)).2
    constructor
    · rw [Function.iterate_succ_apply]
      exact Nat.find_spec (hreach _)
    · rintro (_ | m) lt
      · simpa using hx
      rw [Function.iterate_succ_apply]
      exact Nat.find_min (hreach _) (Nat.lt_of_succ_lt_succ lt)
  refine ⟨univ.filter fun x => dist x % 2 = 1, fun x => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ S
  · have zero : dist x = 0 := (Nat.find_eq_zero (hreach x)).2 hx
    simp [zero, hx]
  · rw [succ x hx]
    simp only [hx, not_false_eq_true, true_and]
    omega

theorem isOddDistanceSet_unique {S r q : Finset (Fin n)} (hS : S.Nonempty)
    (a : IsOddDistanceSet S r) (b : IsOddDistanceSet S q) : r = q := by
  obtain ⟨y, hy⟩ := hS
  have hiter (t : ℕ) : ∀ x, (finRotate n)^[t] x = y → (x ∈ r ↔ x ∈ q) := by
    induction t with
    | zero =>
      intro x hxy
      have : x = y := hxy
      subst this
      simp [a x, b x, hy]
    | succ t ih =>
      intro x hxy
      rw [a x, b x, ih _ (by rwa [Function.iterate_succ_apply] at hxy)]
  ext x
  obtain ⟨t, h⟩ := exists_iterate_finRotate_eq x y
  exact hiter t x h

def rotatePreimage (r : Finset (Fin n)) : Finset (Fin n) := r.map (finRotate n).symm.toEmbedding

theorem mem_rotatePreimage {r : Finset (Fin n)} {x : Fin n} :
    x ∈ rotatePreimage r ↔ finRotate n x ∈ r := by
  simp [rotatePreimage, mem_map_equiv]

theorem isOddDistanceSet_bound {S r : Finset (Fin n)} (odd : n % 2 = 1)
    (hr : IsOddDistanceSet S r) : 2 * r.card + 1 ≤ n ∧ ∃ x, x ∉ r ∧ finRotate n x ∉ r := by
  have dis : Disjoint r (rotatePreimage r) :=
    disjoint_left.2 fun x hx h => ((hr x).1 hx).2 (mem_rotatePreimage.1 h)
  have size := card_union_of_disjoint dis
  have cb : (rotatePreimage r).card = r.card := card_map _
  have upper := card_le_univ (r ∪ rotatePreimage r)
  rw [Fintype.card_fin] at upper
  refine ⟨by omega, ?_⟩
  by_contra hno
  push Not at hno
  have cover : (univ : Finset (Fin n)) ⊆ r ∪ rotatePreimage r := fun x _ => by
    by_cases hx : x ∈ r
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_rotatePreimage.2 (hno x hx))
  have := card_le_card cover
  rw [card_univ, Fintype.card_fin] at this
  omega

noncomputable def oddDistanceSet (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then (exists_isOddDistanceSet S h).choose else ∅

theorem isOddDistanceSet_oddDistanceSet {S : Finset (Fin n)} (h : S.Nonempty) :
    IsOddDistanceSet S (oddDistanceSet S) := by
  rw [oddDistanceSet]
  split_ifs
  exact (exists_isOddDistanceSet S h).choose_spec

theorem mem_compl_union_rotatePreimage {r : Finset (Fin n)} {x : Fin n} :
    x ∈ (r ∪ rotatePreimage r)ᶜ ↔ x ∉ r ∧ finRotate n x ∉ r := by
  simp only [mem_compl, mem_union, mem_rotatePreimage, not_or]

noncomputable def oddPartition (odd : n % 2 = 1) :
    IntervalPartition (fun S : Finset (Fin n) => S.Nonempty) ((n + 1) / 2) where
  bot S := (oddDistanceSet S ∪ rotatePreimage (oddDistanceSet S))ᶜ
  top S := (oddDistanceSet S)ᶜ
  bot_subset S hS x hx := by
    rw [mem_compl_union_rotatePreimage] at hx
    by_contra h
    exact hx.1 ((isOddDistanceSet_oddDistanceSet hS x).2 ⟨h, hx.2⟩)
  subset_top S hS x hx := by
    rw [mem_compl]
    intro h
    exact ((isOddDistanceSet_oddDistanceSet hS x).1 h).1 hx
  interval S T hS h₁ h₂ := by
    have hr := isOddDistanceSet_oddDistanceSet hS
    have hT : T.Nonempty := by
      obtain ⟨x, h₁', h₂'⟩ := (isOddDistanceSet_bound odd hr).2
      exact ⟨x, h₁ (mem_compl_union_rotatePreimage.2 ⟨h₁', h₂'⟩)⟩
    have same : IsOddDistanceSet T (oddDistanceSet S) := by
      intro x
      constructor
      · intro hx
        exact ⟨fun h => mem_compl.1 (h₂ h) hx, ((hr x).1 hx).2⟩
      · rintro ⟨hx, hs⟩
        by_contra h
        exact hx (h₁ (mem_compl_union_rotatePreimage.2 ⟨h, hs⟩))
    have e := isOddDistanceSet_unique hT (isOddDistanceSet_oddDistanceSet hT) same
    exact ⟨hT, by rw [e], by rw [e]⟩
  le_card_top S hS := by
    have := (isOddDistanceSet_bound odd (isOddDistanceSet_oddDistanceSet hS)).1
    rw [card_compl, Fintype.card_fin]
    omega

end B0097
