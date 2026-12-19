module

public import B0026.Cover
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Push

@[expose] public section

namespace B0026

open Finset

variable {n : ℕ}

def Rule (S r : Finset (Fin n)) : Prop := ∀ x, x ∈ r ↔ x ∉ S ∧ finRotate n x ∉ r

theorem reach (x y : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x = y := by
  have := x.neZero
  refine ⟨(y - x).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

theorem exists_rule (S : Finset (Fin n)) (hS : S.Nonempty) : ∃ r, Rule S r := by
  obtain ⟨y, hy⟩ := hS
  have stop (x : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x ∈ S := by
    obtain ⟨t, h⟩ := reach x y
    exact ⟨t, h ▸ hy⟩
  let dist (x : Fin n) := Nat.find (stop x)
  have succ (x : Fin n) (hx : x ∉ S) : dist x = dist (finRotate n x) + 1 := by
    apply (Nat.find_eq_iff (stop x)).2
    constructor
    · rw [Function.iterate_succ_apply]
      exact Nat.find_spec (stop _)
    · rintro (_ | m) lt
      · simpa using hx
      rw [Function.iterate_succ_apply]
      exact Nat.find_min (stop _) (Nat.lt_of_succ_lt_succ lt)
  refine ⟨univ.filter fun x => dist x % 2 = 1, fun x => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ S
  · have zero : dist x = 0 := (Nat.find_eq_zero (stop x)).2 hx
    simp [zero, hx]
  · rw [succ x hx]
    simp only [hx, not_false_eq_true, true_and]
    omega

theorem rule_unique {S r q : Finset (Fin n)} (hS : S.Nonempty) (a : Rule S r) (b : Rule S q) :
    r = q := by
  obtain ⟨y, hy⟩ := hS
  have around (t : ℕ) : ∀ x, (finRotate n)^[t] x = y → (x ∈ r ↔ x ∈ q) := by
    induction t with
    | zero =>
      intro x hit
      have : x = y := hit
      subst this
      simp [a x, b x, hy]
    | succ t ih =>
      intro x hit
      rw [a x, b x, ih _ (by rwa [Function.iterate_succ_apply] at hit)]
  ext x
  obtain ⟨t, h⟩ := reach x y
  exact around t x h

def before (r : Finset (Fin n)) : Finset (Fin n) := r.map (finRotate n).symm.toEmbedding

theorem mem_before {r : Finset (Fin n)} {x : Fin n} : x ∈ before r ↔ finRotate n x ∈ r := by
  simp [before, mem_map_equiv]

theorem room {S r : Finset (Fin n)} (odd : n % 2 = 1) (rule : Rule S r) :
    2 * r.card + 1 ≤ n ∧ ∃ x, x ∉ r ∧ finRotate n x ∉ r := by
  have dis : Disjoint r (before r) :=
    disjoint_left.2 fun x hx h => ((rule x).1 hx).2 (mem_before.1 h)
  have size := card_union_of_disjoint dis
  have cb : (before r).card = r.card := card_map _
  have upper := card_le_univ (r ∪ before r)
  rw [Fintype.card_fin] at upper
  refine ⟨by omega, ?_⟩
  by_contra hno
  push Not at hno
  have cover : (univ : Finset (Fin n)) ⊆ r ∪ before r := fun x _ => by
    by_cases hx : x ∈ r
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_before.2 (hno x hx))
  have := card_le_card cover
  rw [card_univ, Fintype.card_fin] at this
  omega

noncomputable def ruleOf (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then (exists_rule S h).choose else ∅

theorem rule_ruleOf {S : Finset (Fin n)} (h : S.Nonempty) : Rule S (ruleOf S) := by
  rw [ruleOf]
  split_ifs
  exact (exists_rule S h).choose_spec

noncomputable def oddCover (odd : n % 2 = 1) :
    Cover (α := Finset (Fin n)) Finset.Nonempty card ((n + 1) / 2) where
  bot S := (ruleOf S ∪ before (ruleOf S))ᶜ
  top S := (ruleOf S)ᶜ
  full_bot S hS := by
    obtain ⟨x, h₁, h₂⟩ := (room odd (rule_ruleOf hS)).2
    exact ⟨x, by simp only [mem_compl, mem_union, mem_before, not_or]; exact ⟨h₁, h₂⟩⟩
  bot_le S hS x hx := by
    simp only [mem_compl, mem_union, mem_before, not_or] at hx
    by_contra h
    exact hx.1 ((rule_ruleOf hS x).2 ⟨h, hx.2⟩)
  le_top S hS x hx := by
    rw [mem_compl]
    intro h
    exact ((rule_ruleOf hS x).1 h).1 hx
  uniform S T hS h₁ h₂ := by
    have rule := rule_ruleOf hS
    have hT : T.Nonempty := by
      obtain ⟨x, h₁', h₂'⟩ := (room odd rule).2
      exact ⟨x, h₁ (by simp only [mem_compl, mem_union, mem_before, not_or]; exact ⟨h₁', h₂'⟩)⟩
    have same : Rule T (ruleOf S) := by
      intro x
      constructor
      · intro hx
        exact ⟨fun h => mem_compl.1 (h₂ h) hx, ((rule x).1 hx).2⟩
      · rintro ⟨hx, hs⟩
        by_contra h
        exact hx (h₁ (by simp only [mem_compl, mem_union, mem_before, not_or]; exact ⟨h, hs⟩))
    have e := rule_unique hT (rule_ruleOf hT) same
    exact ⟨by rw [e], by rw [e]⟩
  depth S hS := by
    have := (room odd (rule_ruleOf hS)).1
    rw [card_compl, Fintype.card_fin]
    omega

end B0026
