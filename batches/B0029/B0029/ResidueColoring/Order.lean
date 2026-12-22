module

public import B0029.ResidueColoring.ExtraSchedule
import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0029.ResidueColoring
open Finset

variable {A B : Finset ℕ} {G : ExtraSchedule} {x y : ℕ}

theorem subset_upperEndAt (G : ExtraSchedule) (A : Finset ℕ) : A ⊆ upperEndAt G A :=
  subset_upperOf ..

theorem upperEndAt_subset_range (sub : A ⊆ range G.modulus) :
    upperEndAt G A ⊆ range G.modulus := by
  unfold upperEndAt upperOf
  split
  · exact upperEnd_subset_range _ sub
  exact sub

theorem le_card_upperEndAt (sub : A ⊆ range G.modulus) (pos : 0 < A.card) :
    A.card + G.extra A.card ≤ (upperEndAt G A).card := by
  by_cases h : 0 < G.extra A.card
  · have le : targetCard G A.card ≤ G.modulus := (Nat.le_add_right ..).trans (targetCard_bound h)
    have lt : A.card < targetCard G A.card := by unfold targetCard; omega
    rw [upperEndAt, upperOf, ite_eq_left lt]
    exact le_card_upperEnd sub pos lt.le le
  have := card_le_card (subset_upperEndAt G A)
  omega

private theorem admissible_targetCard (sub : A ⊆ range G.modulus) (pos : 0 < A.card)
    (h : 0 < G.extra A.card) : Admissible G.modulus (targetCard G A.card) A := by
  have b := (targetCard_bound h)
  refine ⟨sub, pos, by unfold targetCard; omega, ?_⟩
  rw [show targetCard G A.card - A.card = G.extra A.card by unfold targetCard; omega]
  omega

private theorem false_of_mutual_lt (a : Admissible G.modulus (targetCard G A.card) A)
    (b : Admissible G.modulus (targetCard G B.card) B)
    (lt : A.card < B.card) (hx : x ∈ A \ B) (hy : y ∈ B \ A)
    (first : ∀ i ∈ A \ B, x ≤ i) (other : ∀ i ∈ B \ A, y ≤ i)
    (left : A ⊆ upperEnd G.modulus (targetCard G B.card) B)
    (right : B ⊆ upperEnd G.modulus (targetCard G A.card) A) : False := by
  have extra_a : 0 < G.extra A.card := by have := a.card_lt; unfold targetCard at this; omega
  have extra_b : 0 < G.extra B.card := by have := b.card_lt; unfold targetCard at this; omega
  have sa : targetCard G A.card ≤ G.modulus :=
    (Nat.le_add_right ..).trans (targetCard_bound extra_a)
  have sb : targetCard G B.card ≤ G.modulus :=
    (Nat.le_add_right ..).trans (targetCard_bound extra_b)
  have ab : targetCard G A.card ≤ targetCard G B.card := G.add_extra_mono lt.le
  have ax := (mem_sdiff.mp hx).1
  have xfree := (mem_filter.mp ((mem_union.mp (left ax)).resolve_left (mem_sdiff.mp hx).2)).2
  have hle (z : ℕ) (hz : z ∈ B \ A) := (mem_filter.mp ((mem_union.mp
    (right (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2)).2
  have px := slack_add_scaledCount a.card_lt.le sa x
  have qx := slack_add_scaledCount b.card_lt.le sb x
  let next := (B \ A).filter (x < ·)
  by_cases found : next.Nonempty
  · let z := next.min' found
    obtain ⟨bz, xz⟩ := mem_filter.mp (show z ∈ next from min'_mem ..)
    have no (i) (hi : i ∈ B) (xi : x ≤ i) (iz : i < z) : i ∈ A := by
      by_contra miss
      have ne : x ≠ i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi)
      exact iz.not_ge (min'_le next i
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩))
    obtain ⟨mon, more⟩ := pre_lt_of_mem_sdiff hx xz no
    have diff := scaledCount_extra_lt a.pos lt extra_b mon more
    have pz := slack_add_scaledCount a.card_lt.le sa z
    have qz := slack_add_scaledCount b.card_lt.le sb z
    have up := (hle z bz).2.1 x xz.le
    have down := xfree.2.2 z (mem_range.mp (b.inside (mem_sdiff.mp bz).1)).le
    rw [show targetCard G B.card - B.card = G.extra B.card by unfold targetCard; omega] at down
    omega
  have no (i) (hi : i ∈ B) (xi : x ≤ i) : i ∈ A := by
    by_contra miss
    have ne : x ≠ i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi)
    exact found ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩⟩
  have yx : y ≤ x := le_of_not_gt (fun gt => found ⟨y, mem_filter.mpr ⟨hy, gt⟩⟩)
  have init : pre A y = pre B y := pre_eq_of_agree
    (fun i hi l => of_not_not fun h => (l.trans_le yx).not_ge (first i (mem_sdiff.mpr ⟨hi, h⟩)))
    (fun i hi l => of_not_not fun h => l.not_ge (other i (mem_sdiff.mpr ⟨hi, h⟩)))
  have diff := scaledCount_lt_of_le a.pos lt.le b.card_mul_le (pre_le A x)
    (pre_add_lt_of_mem_sdiff hx lt.le no)
  have py := slack_add_scaledCount a.card_lt.le sa y
  have qy := slack_add_scaledCount b.card_lt.le sb y
  rw [← init] at qy
  have mono := Nat.sub_le_sub_left ab G.modulus
  have start := scaledCount_le_of_le a.pos lt.le mono (pre A y)
  have adjust := scaledCount_le_add a.pos (pre_le A x) mono
  have up := (hle y hy).2.2 x (mem_range.mp (a.inside ax)).le
  have down := xfree.2.1 y yx
  have pa := a.card_lt
  have pb := b.card_lt
  omega

theorem subset_of_mutual_upperEndAt (a : A ⊆ range G.modulus) (b : B ⊆ range G.modulus)
    (le : A.card ≤ B.card) (left : A ⊆ upperEndAt G B) (right : B ⊆ upperEndAt G A) : A ⊆ B := by
  by_contra miss
  have other : ¬B ⊆ A := fun sub => miss (eq_of_subset_of_card_le sub le).symm.subset
  have s := sdiff_nonempty.mpr miss
  have t := sdiff_nonempty.mpr other
  have pos := card_pos.mpr (s.mono sdiff_subset)
  unfold upperEndAt upperOf at left right
  split at left
  · split at right
    · have ha : 0 < G.extra A.card := by unfold targetCard at *; omega
      have hb : 0 < G.extra B.card := by unfold targetCard at *; omega
      rcases le.eq_or_lt with same|lt
      · rw [← same] at left
        have size : targetCard G A.card ≤ G.modulus :=
          (Nat.le_add_right ..).trans (targetCard_bound ha)
        have ok := admissible_targetCard b (pos.trans_le le) hb
        rw [← same] at ok
        exact miss (subset_of_mutual size (admissible_targetCard a pos ha) ok le left right)
      exact false_of_mutual_lt (admissible_targetCard a pos ha)
        (admissible_targetCard b (pos.trans_le le) hb) lt
        (min'_mem _ s) (min'_mem _ t) (min'_le _) (min'_le _) left right
    exact other right
  exact miss left

end B0029.ResidueColoring
