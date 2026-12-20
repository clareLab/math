module

public import B0029.Blocks.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0029.Blocks
open Finset

variable {n d p m q r : ℕ}

theorem split_size (room : m * p ≤ n) (i : ℕ) (hi : i ∈ range p) :
    m ≤ (slice (fun x => x % p) (range n) i).card := by
  let f := fun j => i + j * p
  have lt := mem_range.mp hi
  have pos : 0 < p := by omega
  have fit (j) (hj : j ∈ range m) : f j ∈ slice (fun x => x % p) (range n) i := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have h := Nat.mul_le_mul_right p (show j + 1 ≤ m from mem_range.mp hj)
      rw [Nat.succ_mul] at h
      unfold f
      omega
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt lt)
  have inj : Function.Injective f := by
    intro j k eq
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)
  have := card_le_card_of_injOn f fit (Set.injOn_of_injective inj)
  rwa [card_range] at this

theorem layout_exists (G : Spacing) (pos : 0 < d) (big : 0 < m) (room : m * G.period ≤ n) :
    Nonempty (Layout G n d m) := by
  classical
  let c := fun x => x % G.period
  have p := G.positive
  have labels : (range n).image c ⊆ range G.period :=
    image_subset_iff.mpr (fun x _ => mem_range.mpr (Nat.mod_lt x p))
  have large (i) (hi : i ∈ range G.period) : m ≤ (slice c (range n) i).card :=
    split_size room _ hi
  have cells (i) (hi : i ∈ range G.period) : ∃ f, Local (slice c (range n) i) f :=
    on_block _ (card_pos.mp (big.trans_le (large i hi)))
  choose! tile rule using cells
  choose! fixed sub few stable using fun A h => exists_stable c pos (A := A) h
  exact ⟨⟨c, labels, large, fixed, sub, few, stable, tile, rule⟩⟩

theorem build (pos : 0 < d) (big : 2 ≤ m) (room : m * width d ≤ n)
    (need : 2 * q ≤ (d + 1) * m + 2 * (d - 1) + 1) : Reaches n d q := by
  obtain ⟨P⟩ := layout_exists (standard d) pos (by omega : 0 < m) room
  apply P.reaches
  intro X A h
  apply P.height big h
  intro a _
  right
  refine ⟨d + 1, ?_, need⟩
  change _ ≤ a + 2 * gap d a
  unfold gap
  omega

theorem lower (h : Reaches n d q) (le : r ≤ q) : Reaches n d r := by
  obtain ⟨P, valid, cover⟩ := h
  refine ⟨P, fun x hx => ?_, cover⟩
  obtain ⟨a, b, c, e⟩ := valid x hx
  exact ⟨a, b, c, le.trans e⟩

def depth (n d : ℕ) := d - 1 + ((d + 1) * (n / width d) + 1) / 2

theorem linear (pos : 0 < d) (le : d ≤ n) : Reaches n d (depth n d) := by
  have room := Nat.div_mul_le_self n (width d)
  by_cases large : 2 ≤ n / width d
  · exact build pos large room (by unfold depth; omega)
  have p : 0 < width d := by have := enough d; omega
  have small : n ≤ d ^ 2 + 5 * d + 2 := by
    have := (Nat.div_lt_iff_lt_mul p).mp (show n / width d < 2 by omega)
    unfold width at this
    have bound := Nat.div_mul_le_self ((d + 1) * (d + 3)) 2
    nlinarith
  apply lower (range_sharp pos le small).1
  unfold depth target
  have lt_two (t : ℕ) (lt : t < 2) : t = 0 ∨ t = 1 := by omega
  rcases lt_two _ (Nat.lt_of_not_ge large) with hz|ho
  · rw [hz, Nat.mul_zero]
    exact (by omega : d - 1 + (0 + 1) / 2 ≤ d).trans (Nat.le_add_right ..)
  rw [ho, Nat.mul_one]
  rw [ho, Nat.one_mul] at room
  have wide := enough d
  have cut : d / 2 ≤ (n - d) / (d + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have half := Nat.div_mul_le_self d 2
    nlinarith [Nat.sub_add_cancel le]
  omega

end B0029.Blocks
