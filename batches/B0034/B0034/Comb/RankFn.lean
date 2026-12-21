module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace B0034

open Finset
open scoped symmDiff

section Card

variable {α : Type*} [DecidableEq α]

theorem card_symmDiff_add_card_inter (X Y : Finset α) :
    (X ∆ Y).card + (X ∩ Y).card = (X ∪ Y).card := by
  rw [symmDiff_eq_sup_sdiff_inf]
  exact card_sdiff_add_card_eq_card inter_subset_union

theorem card_symmDiff_add_two_mul (X Y : Finset α) :
    (X ∆ Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 := card_symmDiff_add_card_inter X Y
  have h2 := card_union_add_card_inter X Y
  omega

theorem card_symmDiff_le (X Y : Finset α) : (X ∆ Y).card ≤ X.card + Y.card := by
  have h := card_symmDiff_add_two_mul X Y
  omega

end Card

structure RankFn (E : Type*) [Fintype E] [DecidableEq E] where
  r : Finset E → ℕ
  r_le_card : ∀ X, r X ≤ X.card
  r_mono : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → r X ≤ r Y
  r_submod : ∀ X Y : Finset E, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y

namespace RankFn

variable {E : Type*} [Fintype E] [DecidableEq E] (R : RankFn E)

def Indep (X : Finset E) : Prop := R.r X = X.card

def IsBase (X : Finset E) : Prop := R.Indep X ∧ R.r X = R.r univ

def dist (X Y : Finset E) : ℤ := 2 * (R.r (X ∪ Y) : ℤ) - R.r X - R.r Y

theorem r_empty : R.r ∅ = 0 := by
  have h := R.r_le_card ∅
  rw [card_empty] at h
  omega

theorem r_union_le (X Y : Finset E) : R.r (X ∪ Y) ≤ R.r X + R.r Y := by
  have h := R.r_submod X Y
  omega

theorem r_insert_le (X : Finset E) (e : E) : R.r (insert e X) ≤ R.r X + 1 := by
  have h1 := R.r_union_le {e} X
  have h2 := R.r_le_card {e}
  rw [card_singleton] at h2
  rw [insert_eq]
  omega

theorem r_le_r_univ (X : Finset E) : R.r X ≤ R.r univ := R.r_mono (subset_univ X)

variable {R}

theorem Indep.mono {X Y : Finset E} (hY : R.Indep Y) (h : X ⊆ Y) : R.Indep X := by
  unfold Indep at hY ⊢
  have h1 := R.r_union_le X (Y \ X)
  rw [union_sdiff_of_subset h] at h1
  have h2 := R.r_le_card (Y \ X)
  have h3 := R.r_le_card X
  have h4 := card_sdiff_add_card_eq_card h
  omega

theorem exists_indep_extension {Y : Finset E} (hY : R.Indep Y) (X : Finset E) :
    ∃ Z ⊆ X \ Y, R.Indep (Y ∪ Z) ∧ R.r (Y ∪ Z) = R.r (Y ∪ X) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simpa using hY, by simp⟩
  | insert x X hx ih =>
    obtain ⟨Z, hZ, hind, hr⟩ := ih
    have hZX : Z ⊆ X := fun z hz => (mem_sdiff.mp (hZ hz)).1
    have hsub : X \ Y ⊆ insert x X \ Y := sdiff_subset_sdiff (subset_insert x X) (Subset.refl Y)
    by_cases hxY : x ∈ Y
    · refine ⟨Z, hZ.trans hsub, hind, ?_⟩
      rw [hr]
      congr 1
      ext y
      simp only [mem_union, mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hxY
        · exact Or.inr h
    · have hxZ : x ∉ Y ∪ Z := by
        rw [mem_union, not_or]
        exact ⟨hxY, fun h => hx (hZX h)⟩
      have hmono : R.r (Y ∪ Z) ≤ R.r (insert x (Y ∪ Z)) := R.r_mono (subset_insert _ _)
      have hins := R.r_insert_le (Y ∪ Z) x
      have heq1 : insert x (Y ∪ Z) = Y ∪ insert x Z := by
        ext y
        simp only [mem_insert, mem_union]
        tauto
      have heq2 : Y ∪ insert x X = insert x (Y ∪ X) := by
        ext y
        simp only [mem_insert, mem_union]
        tauto
      have hup : R.r (Y ∪ insert x X) ≤ R.r (Y ∪ X) + 1 := by
        rw [heq2]
        exact R.r_insert_le _ x
      have hbig : R.r (insert x (Y ∪ Z)) ≤ R.r (Y ∪ insert x X) := by
        rw [heq1]
        exact R.r_mono (union_subset_union (Subset.refl Y) (insert_subset_insert x hZX))
      rcases Nat.lt_or_ge (R.r (Y ∪ Z)) (R.r (insert x (Y ∪ Z))) with hlt | hge
      · refine ⟨insert x Z, ?_, ?_, ?_⟩
        · intro z hz
          rw [mem_insert] at hz
          rcases hz with rfl | hz
          · exact mem_sdiff.mpr ⟨mem_insert_self _ _, hxY⟩
          · exact hsub (hZ hz)
        · unfold Indep at hind ⊢
          rw [← heq1, card_insert_of_notMem hxZ]
          omega
        · rw [← heq1]
          omega
      · refine ⟨Z, hZ.trans hsub, hind, ?_⟩
        have hsm := R.r_submod (Y ∪ X) (insert x (Y ∪ Z))
        have hcap : R.r (Y ∪ Z) ≤ R.r ((Y ∪ X) ∩ insert x (Y ∪ Z)) := by
          refine R.r_mono fun y hy => ?_
          rw [mem_union] at hy
          rcases hy with hy | hy
          · exact mem_inter.mpr ⟨mem_union_left _ hy, mem_insert_of_mem (mem_union_left _ hy)⟩
          · exact mem_inter.mpr ⟨mem_union_right _ (hZX hy),
              mem_insert_of_mem (mem_union_right _ hy)⟩
        have hcup : (Y ∪ X) ∪ insert x (Y ∪ Z) = Y ∪ insert x X := by
          ext y
          simp only [mem_union, mem_insert]
          constructor
          · rintro ((h | h) | h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (hZX h))
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
        rw [hcup] at hsm
        have hYX : R.r (Y ∪ X) ≤ R.r (Y ∪ insert x X) := by
          rw [heq2]
          exact R.r_mono (subset_insert _ _)
        omega

theorem exists_isBase_extension {Y S : Finset E} (hY : R.Indep Y) (hS : R.r S = R.r univ) :
    ∃ Z ⊆ S \ Y, R.IsBase (Y ∪ Z) := by
  obtain ⟨Z, hZ, hind, hr⟩ := exists_indep_extension hY S
  refine ⟨Z, hZ, hind, ?_⟩
  have h1 : R.r S ≤ R.r (Y ∪ S) := R.r_mono subset_union_right
  have h2 := R.r_le_r_univ (Y ∪ Z)
  omega

variable (R)

theorem dist_comm (X Y : Finset E) : R.dist X Y = R.dist Y X := by
  unfold dist
  rw [union_comm]
  ring

theorem abs_r_sub_le_dist (X Y : Finset E) : |(R.r X : ℤ) - R.r Y| ≤ R.dist X Y := by
  unfold dist
  have h1 : R.r X ≤ R.r (X ∪ Y) := R.r_mono subset_union_left
  have h2 : R.r Y ≤ R.r (X ∪ Y) := R.r_mono subset_union_right
  rw [abs_le]
  constructor <;> omega

theorem dist_nonneg (X Y : Finset E) : 0 ≤ R.dist X Y :=
  (abs_nonneg _).trans (R.abs_r_sub_le_dist X Y)

theorem dist_triangle (X Y Z : Finset E) : R.dist X Z ≤ R.dist X Y + R.dist Y Z := by
  unfold dist
  have hsm := R.r_submod (X ∪ Y) (Y ∪ Z)
  have h1 : R.r Y ≤ R.r ((X ∪ Y) ∩ (Y ∪ Z)) :=
    R.r_mono fun y hy => mem_inter.mpr ⟨mem_union_right _ hy, mem_union_left _ hy⟩
  have h2 : R.r (X ∪ Z) ≤ R.r ((X ∪ Y) ∪ (Y ∪ Z)) := by
    refine R.r_mono fun y hy => ?_
    rw [mem_union] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl (mem_union_left _ hy)
    · exact Or.inr (mem_union_right _ hy)
  omega

theorem dist_of_indep {X Y : Finset E} (h : R.Indep (X ∪ Y)) :
    R.dist X Y = (X ∆ Y).card := by
  have hX : R.Indep X := h.mono subset_union_left
  have hY : R.Indep Y := h.mono subset_union_right
  unfold dist
  unfold Indep at h hX hY
  rw [h, hX, hY]
  have h1 := card_symmDiff_add_card_inter X Y
  have h2 := card_union_add_card_inter X Y
  omega

end RankFn

end B0034
