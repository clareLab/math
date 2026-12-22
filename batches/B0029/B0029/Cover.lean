module

public import B0029.Admissible
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029
open Finset

variable {A B X : Finset ℕ} {n d q : ℕ}

theorem subset_upperEnd (n q : ℕ) (A : Finset ℕ) : A ⊆ upperEnd n q A := subset_union_left

theorem upperEnd_subset_range (q : ℕ) (inside : A ⊆ range n) : upperEnd n q A ⊆ range n :=
  union_subset inside (filter_subset ..)

theorem subset_of_mutual (size : q ≤ n) (a : Admissible n q A) (b : Admissible n q B)
    (le : A.card ≤ B.card) (left : A ⊆ upperEnd n q B) (right : B ⊆ upperEnd n q A) : A ⊆ B := by
  by_contra miss
  have other : ¬B ⊆ A := fun sub => miss (eq_of_subset_of_card_le sub le).symm.subset
  have s := sdiff_nonempty.mpr miss
  have t := sdiff_nonempty.mpr other
  let x := (A \ B).min' s
  let y := (B \ A).min' t
  have ax : x ∈ A \ B := min'_mem ..
  have hy : y ∈ B \ A := min'_mem ..
  have fst (i) (hi : i ∈ A \ B) : x ≤ i := min'_le _ _ hi
  have snd (i) (hi : i ∈ B \ A) : y ≤ i := min'_le _ _ hi
  by_cases eq : A.card = B.card
  · rcases lt_trichotomy x y with h|h|h
    · exact false_of_mutual size a b le ax hy fst snd (fun _ => h) left right
    · exact (mem_sdiff.mp hy).2 (h ▸ (mem_sdiff.mp ax).1)
    exact false_of_mutual size b a eq.ge hy ax snd fst (fun _ => h) right left
  exact false_of_mutual size a b le ax hy fst snd (fun h => (eq h).elim) left right

def layer (n d : ℕ) := (range n).powersetCard d
def upShadowIn (U A : Finset ℕ) := (U \ A).image (fun x => insert x A)

theorem layer_size (n d : ℕ) : (layer n d).card = n.choose d := by
  simp [layer]

theorem mem_upShadowIn {U : Finset ℕ} (sub : A ⊆ U) (hX : X ∈ upShadowIn U A) :
    A ⊆ X ∧ X ⊆ U ∧ X.card = A.card + 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
  have pair := mem_sdiff.mp hx
  exact ⟨subset_insert .., insert_subset pair.1 sub, card_insert_of_notMem pair.2⟩

theorem card_upShadowIn {U : Finset ℕ} (sub : A ⊆ U) : (upShadowIn U A).card = U.card - A.card := by
  refine (card_image_of_injOn ?_).trans (card_sdiff_of_subset sub)
  intro x hx y _ eq
  change insert x A = insert y A at eq
  have mem : x ∈ insert y A := by rw [← eq]; exact mem_insert_self ..
  exact (mem_insert.mp mem).resolve_right (mem_sdiff.mp hx).2

theorem exists_lower_of_tight (pos : 0 < d) (lt : d < q) (size : q ≤ n)
    (exactly : n - d = (q - d) * (d + 1)) (hX : X ∈ layer n (d + 1)) :
    ∃ A ∈ layer n d, A ⊆ X ∧ X ⊆ upperEnd n q A := by
  let children := fun A => upShadowIn (upperEnd n q A) A
  have adm (A : Finset ℕ) (ha : A ∈ layer n d) : Admissible n q A := by
    obtain ⟨sub, eq⟩ := mem_powersetCard.mp ha
    refine ⟨sub, eq.symm ▸ pos, by omega, ?_⟩
    rw [eq, Nat.mul_comm]
    rw [Nat.mul_succ] at exactly
    omega
  have dis : Set.PairwiseDisjoint (↑(layer n d)) children := by
    intro A ha B hb ne
    refine disjoint_left.mpr fun Y h g => ne ?_
    have a := mem_upShadowIn (subset_upperEnd n q A) h
    have b := mem_upShadowIn (subset_upperEnd n q B) g
    have eq : A.card = B.card := by omega
    exact eq_of_subset_of_card_le
      (subset_of_mutual size (adm _ ha) (adm _ hb) eq.le (a.1.trans b.2.1) (b.1.trans a.2.1)) eq.ge
  have sub : (layer n d).biUnion children ⊆ layer n (d + 1) := by
    intro Y hy
    obtain ⟨A, ha, h⟩ := mem_biUnion.mp hy
    have a := mem_upShadowIn (subset_upperEnd n q A) h
    obtain ⟨s, e⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨a.2.1.trans (upperEnd_subset_range q s), by rw [a.2.2, e]⟩
  have count : (layer n (d + 1)).card ≤ ((layer n d).biUnion children).card := by
    rw [card_biUnion dis]
    have eq : (layer n (d + 1)).card = (layer n d).card * (q - d) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < d + 1 by omega)
      rw [layer_size, layer_size, Nat.choose_succ_right_eq, exactly, Nat.mul_assoc]
    rw [eq, ← sum_const_nat (s := layer n d) (f := fun _ => q - d) (fun _ _ => rfl)]
    apply sum_le_sum
    intro A ha
    have v := adm _ ha
    have len := le_card_upperEnd v.inside v.pos v.card_lt.le size
    have e := (mem_powersetCard.mp ha).2
    unfold children
    rw [card_upShadowIn (subset_upperEnd n q A)]
    omega
  have cover := eq_of_subset_of_card_le sub count
  rw [← cover] at hX
  obtain ⟨A, ha, h⟩ := mem_biUnion.mp hX
  have yes := mem_upShadowIn (subset_upperEnd n q A) h
  exact ⟨A, ha, yes.1, yes.2.1⟩

end B0029
