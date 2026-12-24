module

public import B0097.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0097

open Finset Statements

variable {α : Type} [DecidableEq α]

theorem two_mul_choose_two_succ (x : ℕ) : 2 * (x + 1).choose 2 = (x + 1) * x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    ring

theorem card_interval {N L U : Finset α} (hU : U ⊆ N) (hL : L ⊆ U) {j : ℕ}
    (hj : L.card ≤ j) :
    ((N.powersetCard j).filter fun S => L ⊆ S ∧ S ⊆ U).card =
      (U.card - L.card).choose (j - L.card) := by
  rw [← card_sdiff_of_subset hL, ← card_powersetCard]
  refine card_nbij' (fun S => S \ L) (fun T => T ∪ L) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSj, hLS, hSU⟩ := mem_filter.1 (mem_coe.1 hS)
    refine mem_coe.2 (mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · rw [mem_sdiff] at hx ⊢
      exact ⟨hSU hx.1, hx.2⟩
    · rw [card_sdiff_of_subset hLS, (mem_powersetCard.1 hSj).2]
  · intro T hT
    obtain ⟨hTU, hTj⟩ := mem_powersetCard.1 (mem_coe.1 hT)
    have hd : Disjoint T L := disjoint_of_subset_left hTU sdiff_disjoint
    have hTU' : T ⊆ U := hTU.trans sdiff_subset
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, subset_union_right,
      union_subset hTU' hL⟩)
    · exact union_subset (hTU'.trans hU) (hL.trans hU)
    · rw [card_union_of_disjoint hd, hTj]
      omega
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.1 (mem_coe.1 hS)).2.1
  · intro T hT
    exact union_sdiff_cancel_right
      (disjoint_of_subset_left (mem_powersetCard.1 (mem_coe.1 hT)).1 sdiff_disjoint)

theorem card_interval_eq_zero {N L U : Finset α} {j : ℕ} (hj : j < L.card) :
    ((N.powersetCard j).filter fun S => L ⊆ S ∧ S ⊆ U).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro S hS h
  have h₁ := card_le_card h.1
  rw [(mem_powersetCard.1 hS).2] at h₁
  omega

theorem interval_count_le {N L U : Finset α} {q : ℕ} (hq : 2 ≤ q) (hU : U ⊆ N) (hL : L ⊆ U)
    (hqU : q ≤ U.card) (hL₁ : 1 ≤ L.card) :
    (q - 2) * ((N.powersetCard 2).filter fun S => L ⊆ S ∧ S ⊆ U).card ≤
      ((N.powersetCard 3).filter fun S => L ⊆ S ∧ S ⊆ U).card +
        (q - 1).choose 2 * ((N.powersetCard 1).filter fun S => L ⊆ S ∧ S ⊆ U).card := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  rw [show p + 2 - 2 = p by omega, show p + 2 - 1 = p + 1 by omega]
  obtain h₁ | h₂ | h₃ : L.card = 1 ∨ L.card = 2 ∨ 3 ≤ L.card := by omega
  · rw [card_interval hU hL (j := 1) (by omega), card_interval hU hL (j := 2) (by omega),
      card_interval hU hL (j := 3) (by omega), h₁]
    obtain ⟨d, hd⟩ : ∃ d, U.card - 1 = p + d + 1 := ⟨U.card - 1 - (p + 1), by omega⟩
    rw [hd, Nat.sub_self, Nat.choose_zero_right, show 2 - 1 = 1 from rfl, Nat.choose_one_right,
      show 3 - 1 = 2 from rfl]
    have e₁ := two_mul_choose_two_succ (p + d)
    have e₂ := two_mul_choose_two_succ p
    nlinarith [Nat.zero_le (d * d)]
  · rw [card_interval_eq_zero (N := N) (L := L) (U := U) (j := 1) (by omega),
      card_interval hU hL (j := 2) (by omega), card_interval hU hL (j := 3) (by omega), h₂,
      Nat.sub_self, Nat.choose_zero_right, show 3 - 2 = 1 from rfl, Nat.choose_one_right]
    omega
  · rw [card_interval_eq_zero (N := N) (L := L) (U := U) (j := 2) (by omega), mul_zero]
    exact Nat.zero_le _

theorem card_filter_eq_sum {F : Finset α → Prop} [DecidablePred F] {N : Finset α} {q : ℕ}
    {P : Finset (Finset α × Finset α)} (hP : Partitions F N q P) (j : ℕ) :
    ((N.powersetCard j).filter F).card =
      ∑ I ∈ P, ((N.powersetCard j).filter fun S => I.1 ⊆ S ∧ S ⊆ I.2).card := by
  obtain ⟨hP₁, hP₂⟩ := hP
  rw [← card_biUnion]
  · congr 1
    ext S
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hS, hF⟩
      obtain ⟨I, ⟨hI, h₁, h₂⟩, -⟩ := hP₂ S (mem_powersetCard.1 hS).1 hF
      exact ⟨I, hI, hS, h₁, h₂⟩
    · rintro ⟨I, hI, hS, h₁, h₂⟩
      exact ⟨hS, (hP₁ I hI).2.2.2 S h₁ h₂⟩
  · intro I hI I' hI' hne
    refine disjoint_left.2 fun S hS hS' => hne ?_
    obtain ⟨hSN, h₁, h₂⟩ := mem_filter.1 hS
    obtain ⟨-, h₁', h₂'⟩ := mem_filter.1 hS'
    exact (hP₂ S (mem_powersetCard.1 hSN).1 ((hP₁ I (mem_coe.1 hI)).2.2.2 S h₁ h₂)).unique
      ⟨mem_coe.1 hI, h₁, h₂⟩ ⟨mem_coe.1 hI', h₁', h₂'⟩

theorem partition_count_le {F : Finset α → Prop} [DecidablePred F] {N : Finset α} {q : ℕ}
    {P : Finset (Finset α × Finset α)} (hq : 2 ≤ q) (h₀ : ¬ F ∅) (hP : Partitions F N q P) :
    (q - 2) * ((N.powersetCard 2).filter F).card ≤
      ((N.powersetCard 3).filter F).card +
        (q - 1).choose 2 * ((N.powersetCard 1).filter F).card := by
  rw [card_filter_eq_sum hP 1, card_filter_eq_sum hP 2, card_filter_eq_sum hP 3, mul_sum,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hP.1 I hI
  refine interval_count_le hq h₂ h₁ h₃ ?_
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  intro hL
  exact h₀ (h₄ ∅ (by simp [hL]) (empty_subset _))

end B0097
