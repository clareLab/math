module

public import B0029.Blocks.Spacing
import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0029.Blocks
open Finset

variable {A B : Face} {G : Spacing} {x y : ℕ}

theorem under_high (G : Spacing) (A : Face) : A ⊆ high G A := under ..

theorem inside_high (sub : A ⊆ range G.period) : high G A ⊆ range G.period := by
  unfold high top
  split
  · exact roof_le _ sub
  exact sub

theorem tall_high (sub : A ⊆ range G.period) (pos : 0 < A.card) :
    A.card + G.lift A.card ≤ (high G A).card := by
  by_cases h : 0 < G.lift A.card
  · have le : level G A.card ≤ G.period := (Nat.le_add_right ..).trans (level_fits h)
    have lt : A.card < level G A.card := by unfold level; omega
    rw [high, top, ite_eq_left lt]
    exact tall sub pos lt.le le
  have := card_le_card (under_high G A)
  omega

private theorem ready (sub : A ⊆ range G.period) (pos : 0 < A.card)
    (h : 0 < G.lift A.card) : Ready G.period (level G A.card) A := by
  have b := (level_fits h)
  refine ⟨sub, pos, by unfold level; omega, ?_⟩
  rw [show level G A.card - A.card = G.lift A.card by unfold level; omega]
  omega

private theorem apart_more (a : Ready G.period (level G A.card) A)
    (b : Ready G.period (level G B.card) B)
    (lt : A.card < B.card) (hx : x ∈ A \ B) (hy : y ∈ B \ A)
    (first : ∀ i ∈ A \ B, x ≤ i) (other : ∀ i ∈ B \ A, y ≤ i)
    (left : A ⊆ roof G.period (level G B.card) B)
    (right : B ⊆ roof G.period (level G A.card) A) : False := by
  have lift_a : 0 < G.lift A.card := by have := a.short; unfold level at this; omega
  have lift_b : 0 < G.lift B.card := by have := b.short; unfold level at this; omega
  have sa : level G A.card ≤ G.period := (Nat.le_add_right ..).trans (level_fits lift_a)
  have sb : level G B.card ≤ G.period := (Nat.le_add_right ..).trans (level_fits lift_b)
  have ab : level G A.card ≤ level G B.card := G.rising lt.le
  have ax := (mem_sdiff.mp hx).1
  have xfree := (mem_filter.mp ((mem_union.mp (left ax)).resolve_left (mem_sdiff.mp hx).2)).2
  have room (z : ℕ) (hz : z ∈ B \ A) := (mem_filter.mp ((mem_union.mp
    (right (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2)).2
  have px := height_add_load a.short.le sa x
  have qx := height_add_load b.short.le sb x
  let next := (B \ A).filter (x < ·)
  by_cases found : next.Nonempty
  · let z := next.min' found
    obtain ⟨bz, xz⟩ := mem_filter.mp (show z ∈ next from min'_mem ..)
    have no (i) (hi : i ∈ B) (xi : x ≤ i) (iz : i < z) : i ∈ A := by
      by_contra miss
      have ne : x ≠ i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi)
      exact iz.not_ge (min'_le next i
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩))
    obtain ⟨mon, more⟩ := arc hx xz no
    have diff := forward a.pos lt lift_b mon more
    have pz := height_add_load a.short.le sa z
    have qz := height_add_load b.short.le sb z
    have up := (room z bz).2.1 x xz.le
    have down := xfree.2.2 z (mem_range.mp (b.inside (mem_sdiff.mp bz).1)).le
    rw [show level G B.card - B.card = G.lift B.card by unfold level; omega] at down
    omega
  have no (i) (hi : i ∈ B) (xi : x ≤ i) : i ∈ A := by
    by_contra miss
    have ne : x ≠ i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi)
    exact found ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩⟩
  have yx : y ≤ x := le_of_not_gt (fun gt => found ⟨y, mem_filter.mpr ⟨hy, gt⟩⟩)
  have init : pre A y = pre B y := before
    (fun i hi l => of_not_not fun h => (l.trans_le yx).not_ge (first i (mem_sdiff.mpr ⟨hi, h⟩)))
    (fun i hi l => of_not_not fun h => l.not_ge (other i (mem_sdiff.mpr ⟨hi, h⟩)))
  have diff := wrap_load a.pos lt.le b.spread (pre_le A x) (wrap_arc hx lt.le no)
  have py := height_add_load a.short.le sa y
  have qy := height_add_load b.short.le sb y
  rw [← init] at qy
  have mono := Nat.sub_le_sub_left ab G.period
  have start := density_le a.pos lt.le mono (pre A y)
  have adjust := shift a.pos (pre_le A x) mono
  have up := (room y hy).2.2 x (mem_range.mp (a.inside ax)).le
  have down := xfree.2.1 y yx
  have pa := a.short
  have pb := b.short
  omega

theorem chain (a : A ⊆ range G.period) (b : B ⊆ range G.period)
    (le : A.card ≤ B.card) (left : A ⊆ high G B) (right : B ⊆ high G A) : A ⊆ B := by
  by_contra miss
  have other : ¬B ⊆ A := fun sub => miss (eq_of_subset_of_card_le sub le).symm.subset
  have s := sdiff_nonempty.mpr miss
  have t := sdiff_nonempty.mpr other
  have pos := card_pos.mpr (s.mono sdiff_subset)
  unfold high top at left right
  split at left
  · split at right
    · have ha : 0 < G.lift A.card := by unfold level at *; omega
      have hb : 0 < G.lift B.card := by unfold level at *; omega
      rcases le.eq_or_lt with same|lt
      · rw [← same] at left
        have size : level G A.card ≤ G.period := (Nat.le_add_right ..).trans (level_fits ha)
        have ok := ready b (pos.trans_le le) hb
        rw [← same] at ok
        exact miss (ordered size (ready a pos ha) ok le left right)
      exact apart_more (ready a pos ha) (ready b (pos.trans_le le) hb) lt
        (min'_mem _ s) (min'_mem _ t) (min'_le _) (min'_le _) left right
    exact other right
  exact miss left

end B0029.Blocks
