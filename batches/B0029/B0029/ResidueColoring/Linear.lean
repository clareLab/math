module

public import B0029.ResidueColoring.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0029.ResidueColoring
open Finset

variable {n d p m q r : ℕ}

theorem le_card_colorClass_mod (hle : m * p ≤ n) (i : ℕ) (hi : i ∈ range p) :
    m ≤ (colorClass (fun x => x % p) (range n) i).card := by
  let f := fun j => i + j * p
  have lt := mem_range.mp hi
  have pos : 0 < p := by omega
  have fit (j) (hj : j ∈ range m) : f j ∈ colorClass (fun x => x % p) (range n) i := by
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

theorem coloring_nonempty (G : ExtraSchedule) (pos : 0 < d) (big : 0 < m)
    (hle : m * G.modulus ≤ n) : Nonempty (Coloring G n d m) := by
  classical
  let c := fun x => x % G.modulus
  have p := G.modulus_pos
  have labels : (range n).image c ⊆ range G.modulus :=
    image_subset_iff.mpr (fun x _ => mem_range.mpr (Nat.mod_lt x p))
  have large (i) (hi : i ∈ range G.modulus) : m ≤ (colorClass c (range n) i).card :=
    le_card_colorClass_mod hle _ hi
  have cells (i) (hi : i ∈ range G.modulus) : ∃ f, IsIntervalFn (colorClass c (range n) i) f :=
    exists_isIntervalFn _ (card_pos.mp (big.trans_le (large i hi)))
  choose! fn hfn using cells
  choose! fixed sub few stable using fun A h => exists_determinedBy c pos (A := A) h
  exact ⟨⟨c, labels, large, fixed, sub, few, stable, fn, hfn⟩⟩

theorem hasPartition_of_mul_le (pos : 0 < d) (big : 2 ≤ m) (hle : m * baseModulus d ≤ n)
    (need : 2 * q ≤ (d + 1) * m + 2 * (d - 1) + 1) : HasPartition n d q := by
  obtain ⟨P⟩ := coloring_nonempty (baseSchedule d) pos (by omega : 0 < m) hle
  apply P.hasPartition
  intro X A h
  apply P.le_card_interval_snd big h
  intro a _
  right
  refine ⟨d + 1, ?_, need⟩
  change _ ≤ a + 2 * baseExtra d a
  unfold baseExtra
  omega

theorem hasPartition_mono (h : HasPartition n d q) (le : r ≤ q) : HasPartition n d r := by
  obtain ⟨P, valid, cover⟩ := h
  refine ⟨P, fun x hx => ?_, cover⟩
  obtain ⟨a, b, c, e⟩ := valid x hx
  exact ⟨a, b, c, le.trans e⟩

def linearQ (n d : ℕ) := d - 1 + ((d + 1) * (n / baseModulus d) + 1) / 2

theorem hasPartition_linearQ (pos : 0 < d) (le : d ≤ n) : HasPartition n d (linearQ n d) := by
  have hle := Nat.div_mul_le_self n (baseModulus d)
  by_cases large : 2 ≤ n / baseModulus d
  · exact hasPartition_of_mul_le pos large hle (by unfold linearQ; omega)
  have p : 0 < baseModulus d := by have := baseModulus_ge d; omega
  have small : n ≤ d ^ 2 + 5 * d + 2 := by
    have := (Nat.div_lt_iff_lt_mul p).mp (show n / baseModulus d < 2 by omega)
    unfold baseModulus at this
    have bound := Nat.div_mul_le_self ((d + 1) * (d + 3)) 2
    nlinarith
  apply hasPartition_mono (hasPartition_optimalQ_of_le pos le small)
  unfold linearQ optimalQ
  have lt_two (t : ℕ) (lt : t < 2) : t = 0 ∨ t = 1 := by omega
  rcases lt_two _ (Nat.lt_of_not_ge large) with hz|ho
  · rw [hz, Nat.mul_zero]
    exact (by omega : d - 1 + (0 + 1) / 2 ≤ d).trans (Nat.le_add_right ..)
  rw [ho, Nat.mul_one]
  rw [ho, Nat.one_mul] at hle
  have wide := baseModulus_ge d
  have cut : d / 2 ≤ (n - d) / (d + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have half := Nat.div_mul_le_self d 2
    nlinarith [Nat.sub_add_cancel le]
  omega

end B0029.ResidueColoring
