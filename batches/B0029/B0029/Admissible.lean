module

public import B0029.ScaledCount
import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0029
open Finset

variable {A B : Finset ℕ} {n q x y : ℕ}

theorem pre_eq_add_card (A : Finset ℕ) (le : x ≤ y) :
    pre A y = pre A x + (A.filter fun i => x ≤ i ∧ i < y).card := by
  have split := card_filter_add_card_filter_not (s := A.filter (· < y)) (· < x)
  rw [filter_filter, filter_filter] at split
  have a : (fun i : ℕ => i < y ∧ i < x) = (fun i => i < x) := by
    funext i; apply propext; omega
  have b : (fun i : ℕ => i < y ∧ ¬i < x) = (fun i => x ≤ i ∧ i < y) := by
    funext i; apply propext; omega
  simp only [a, b] at split
  exact split.symm

theorem pre_eq_of_agree (ha : ∀ i ∈ A, i < x → i ∈ B) (hb : ∀ i ∈ B, i < x → i ∈ A) :
    pre A x = pre B x := by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨ha _ h.1 h.2, h.2⟩, fun h => ⟨hb _ h.1 h.2, h.2⟩⟩

theorem pre_lt_of_mem_sdiff (hx : x ∈ A \ B) (ord : x < y)
    (within : ∀ i ∈ B, x ≤ i → i < y → i ∈ A) :
    pre B x ≤ pre B y ∧ pre A x + (pre B y - pre B x) < pre A y := by
  have strict : B.filter (fun i => x ≤ i ∧ i < y) ⊂ A.filter (fun i => x ≤ i ∧ i < y) := by
    refine ⟨fun i hi => ?_, fun rev => (mem_sdiff.mp hx).2 ?_⟩
    · obtain ⟨b, rest⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨within i b rest.1 rest.2, rest⟩
    exact (mem_filter.mp (rev (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, le_rfl, ord⟩))).1
  have := card_lt_card strict
  rw [pre_eq_add_card A ord.le, pre_eq_add_card B ord.le]
  omega

theorem pre_add_lt_of_mem_sdiff (hx : x ∈ A \ B) (le : A.card ≤ B.card)
    (within : ∀ i ∈ B, x ≤ i → i ∈ A) :
    pre A x + (B.card - A.card) < pre B x := by
  have strict : B.filter (fun i => ¬i < x) ⊂ A.filter (fun i => ¬i < x) := by
    refine ⟨fun i hi => ?_, fun rev => (mem_sdiff.mp hx).2 ?_⟩
    · obtain ⟨b, rest⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨within i b (by omega), rest⟩
    exact (mem_filter.mp (rev (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, by omega⟩))).1
  have := card_lt_card strict
  have a := card_filter_add_card_filter_not (s := A) (· < x)
  have b := card_filter_add_card_filter_not (s := B) (· < x)
  unfold pre
  omega

structure Admissible (n q : ℕ) (A : Finset ℕ) : Prop where
  inside : A ⊆ range n
  pos : 0 < A.card
  card_lt : A.card < q
  card_mul_le : A.card * (q - A.card) ≤ n - q

theorem false_of_mutual (size : q ≤ n) (a : Admissible n q A) (b : Admissible n q B)
    (le : A.card ≤ B.card) (hx : x ∈ A \ B) (hy : y ∈ B \ A)
    (first : ∀ i ∈ A \ B, x ≤ i) (other : ∀ i ∈ B \ A, y ≤ i)
    (tie : A.card = B.card → x < y)
    (left : A ⊆ upperEnd n q B) (right : B ⊆ upperEnd n q A) : False := by
  have ax := (mem_sdiff.mp hx).1
  have xfree := (mem_filter.mp ((mem_union.mp (left ax)).resolve_left (mem_sdiff.mp hx).2)).2
  have gap (z : ℕ) (hz : z ∈ B \ A) := (mem_filter.mp ((mem_union.mp
    (right (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2)).2
  have px := slack_add_scaledCount a.card_lt.le size x
  have qx := slack_add_scaledCount b.card_lt.le size x
  let next := (B \ A).filter (x < ·)
  by_cases found : next.Nonempty
  · let z := next.min' found
    obtain ⟨bz, xz⟩ := mem_filter.mp (show z ∈ next from min'_mem ..)
    have no (i) (hi : i ∈ B) (xi : x ≤ i) (iz : i < z) : i ∈ A := by
      by_contra miss
      have ne : x ≠ i := by rintro rfl; contradiction
      exact iz.not_ge (min'_le next i
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩))
    obtain ⟨mon, more⟩ := pre_lt_of_mem_sdiff hx xz no
    have fst : A.card < B.card ∨ A.card = B.card ∧ pre A x = pre B x := by
      rcases le.lt_or_eq with lt|eq
      · exact .inl lt
      refine .inr ⟨eq, pre_eq_of_agree (fun i hi lt => ?_) (fun i hi lt => ?_)⟩
      · exact of_not_not fun h => lt.not_ge (first i (mem_sdiff.mpr ⟨hi, h⟩))
      exact of_not_not fun h => (lt.trans (tie eq)).not_ge (other i (mem_sdiff.mpr ⟨hi, h⟩))
    have diff := scaledCount_add_lt a.pos le a.card_mul_le mon more
      (by have := a.card_lt; omega) fst
    have pz := slack_add_scaledCount a.card_lt.le size z
    have qz := slack_add_scaledCount b.card_lt.le size z
    have up := (gap z bz).2.1 x xz.le
    have down := xfree.2.2 z (mem_range.mp (b.inside (mem_sdiff.mp bz).1)).le
    omega
  have no (i) (hi : i ∈ B) (xi : x ≤ i) : i ∈ A := by
    by_contra miss
    have ne : x ≠ i := by rintro rfl; contradiction
    exact found ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, miss⟩, lt_of_le_of_ne xi ne⟩⟩
  have yx : y ≤ x := le_of_not_gt (fun gt => found ⟨y, mem_filter.mpr ⟨hy, gt⟩⟩)
  have init : pre A y = pre B y := pre_eq_of_agree
    (fun i hi lt => of_not_not fun h => (lt.trans_le yx).not_ge (first i (mem_sdiff.mpr ⟨hi, h⟩)))
    (fun i hi lt => of_not_not fun h => lt.not_ge (other i (mem_sdiff.mpr ⟨hi, h⟩)))
  have diff := scaledCount_lt_of_le a.pos le b.card_mul_le (pre_le A x)
    (pre_add_lt_of_mem_sdiff hx le no)
  have py := slack_add_scaledCount a.card_lt.le size y
  have qy := slack_add_scaledCount b.card_lt.le size y
  rw [← init] at qy
  have start := scaledCount_anti_den a.pos le (n - q) (pre A y)
  have up := (gap y hy).2.2 x (mem_range.mp (a.inside ax)).le
  have down := xfree.2.1 y yx
  have := b.card_lt
  omega

end B0029
