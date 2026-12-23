module

public import B0041.Action.Word
public import B0065.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

def generatorOrder (m : ℕ) {l : ℕ} (q : Fin l → ℕ) : Fin (m + l) → ℕ :=
  Fin.append (fun _ => 0) q

theorem generatorOrder_castAdd (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (i : Fin m) :
    generatorOrder m q (Fin.castAdd l i) = 0 :=
  Fin.append_left _ _ i

theorem generatorOrder_natAdd (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (ν : Fin l) :
    generatorOrder m q (Fin.natAdd m ν) = q ν :=
  Fin.append_right _ _ ν

variable {X : Type*} [Fintype X] [DecidableEq X] {D : ℕ} (o : Fin D → ℕ)
  (s : Fin D → Equiv.Perm X)

def torsionSet : Finset X := univ.filter fun p => ∃ k, (s k ^ o k) p ≠ p

def defectSet : Finset X := univ.filter (IsDefect s) ∪ torsionSet o s

def torsionSum : ℕ := ∑ k, (univ.filter fun p => (s k ^ o k) p ≠ p).card

theorem defect_subset_defectSet : univ.filter (IsDefect s) ⊆ defectSet o s := subset_union_left

theorem torsionSet_subset_defectSet : torsionSet o s ⊆ defectSet o s := subset_union_right

theorem card_torsionSet_le : (torsionSet o s).card ≤ torsionSum o s := by
  have hsub : torsionSet o s ⊆ univ.biUnion fun k => univ.filter fun p => (s k ^ o k) p ≠ p := by
    intro p hp
    obtain ⟨k, hk⟩ := (mem_filter.1 hp).2
    exact mem_biUnion.2 ⟨k, mem_univ k, mem_filter.2 ⟨mem_univ p, hk⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

theorem card_defectSet_le : (defectSet o s).card ≤ 4 * defectCount s + torsionSum o s :=
  (card_union_le _ _).trans (Nat.add_le_add (card_defect_le s) (card_torsionSet_le o s))

theorem defectCount_eq_zero_of_defectSet (h : defectSet o s = ∅) :
    defectCount s = 0 ∧ torsionSum o s = 0 := by
  constructor
  · rw [defectCount_eq_sum]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx => ?_)
      have : x ∈ defectSet o s :=
        defect_subset_defectSet o s (mem_filter.2 ⟨mem_univ x, i, j, hij, true, true, hx⟩)
      rw [h] at this
      exact absurd this (notMem_empty x)
    · rfl
  · refine sum_eq_zero fun k _ => card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ hp => ?_)
    have : p ∈ defectSet o s :=
      torsionSet_subset_defectSet o s (mem_filter.2 ⟨mem_univ p, k, hp⟩)
    rw [h] at this
    exact absurd this (notMem_empty p)

theorem pow_eq_one_of_torsionSum (h : torsionSum o s = 0) (k : Fin D) : s k ^ o k = 1 := by
  have h1 : (univ.filter fun p => (s k ^ o k) p ≠ p).card = 0 := by
    have := single_le_sum (f := fun k => (univ.filter fun p => (s k ^ o k) p ≠ p).card)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
    unfold torsionSum at h
    omega
  ext p
  by_contra hp
  have : p ∈ univ.filter fun p => (s k ^ o k) p ≠ p := mem_filter.2 ⟨mem_univ p, hp⟩
  rw [card_eq_zero.1 h1] at this
  exact notMem_empty p this

theorem changeCount_self : changeCount s s = 0 := by
  rw [changeCount_eq_sum]
  simp

variable {m l : ℕ} (q : Fin l → ℕ)

theorem torsionCount_eq (s : Fin (m + l) → Equiv.Perm X) :
    torsionCount q s = torsionSum (generatorOrder m q) s := by
  unfold torsionCount torsionSum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_prod, Fin.sum_univ_add]
  simp [generatorOrder_castAdd, generatorOrder_natAdd]

omit [DecidableEq X] in
theorem relatorCount_le_card (s : Fin (m + l) → Equiv.Perm X) :
    relatorCount q s ≤ ((m + l) ^ 2 + l) * Fintype.card X := by
  have h1 : defectCount s ≤ (m + l) ^ 2 * Fintype.card X := by
    unfold defectCount
    refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  have h2 : torsionCount q s ≤ l * Fintype.card X := by
    unfold torsionCount
    refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  unfold relatorCount
  rw [add_mul]
  omega

theorem card_defectSet_le_relatorCount (s : Fin (m + l) → Equiv.Perm X) :
    (defectSet (generatorOrder m q) s).card ≤ 4 * relatorCount q s := by
  have h := card_defectSet_le (generatorOrder m q) s
  rw [← torsionCount_eq] at h
  unfold relatorCount
  omega

theorem relatorCount_eq_zero_of_defectSet (s : Fin (m + l) → Equiv.Perm X)
    (h : defectSet (generatorOrder m q) s = ∅) : relatorCount q s = 0 := by
  obtain ⟨h1, h2⟩ := defectCount_eq_zero_of_defectSet _ s h
  rw [relatorCount, h1, torsionCount_eq, h2]

theorem satisfiesRelations_of_relatorCount (s : Fin (m + l) → Equiv.Perm X)
    (h : relatorCount q s = 0) : SatisfiesRelations q s := by
  unfold relatorCount at h
  have h2 : torsionSum (generatorOrder m q) s = 0 := by rw [← torsionCount_eq]; omega
  refine ⟨pairwiseCommuting_of_defect_zero s (by omega), fun ν => ?_⟩
  have := pow_eq_one_of_torsionSum _ s h2 (Fin.natAdd m ν)
  rwa [generatorOrder_natAdd] at this

end B0065
