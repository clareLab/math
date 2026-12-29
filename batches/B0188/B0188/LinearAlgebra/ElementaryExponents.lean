module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace B0188

open Filter

def exponentCount (e : Multiset ℕ) (h : ℕ) : ℕ :=
  (e.filter (· < h)).card

def truncatedLength (e : Multiset ℕ) (h : ℕ) : ℕ :=
  (e.map (h - ·)).sum

def exponentTail (e : Multiset ℕ) (h : ℕ) : ℕ :=
  (e.filter (h ≤ ·)).card

theorem exponentCount_add_tail (e : Multiset ℕ) (h : ℕ) :
    exponentCount e h + exponentTail e h = e.card := by
  simpa [exponentCount, exponentTail] using
    congrArg Multiset.card (Multiset.filter_add_not (· < h) e)

theorem exponentCount_succ (e : Multiset ℕ) (h : ℕ) :
    exponentCount e (h + 1) = exponentCount e h + e.count h := by
  induction e using Multiset.induction_on with
  | empty => simp [exponentCount]
  | cons i e ih =>
    unfold exponentCount at *
    rcases lt_trichotomy i h with hi | rfl | hi
    · simp [hi, hi.ne', Nat.lt_succ_of_lt hi, ih, add_right_comm]
    · simp [ih, add_assoc]
    · simp [hi.ne, hi.not_gt, Nat.not_lt_of_ge hi, ih]

theorem truncatedLength_succ (e : Multiset ℕ) (h : ℕ) :
    truncatedLength e (h + 1) = truncatedLength e h + exponentCount e (h + 1) := by
  induction e using Multiset.induction_on with
  | empty => simp [truncatedLength, exponentCount]
  | cons i e ih =>
    unfold truncatedLength exponentCount at *
    by_cases hi : i < h + 1 <;> simp [hi] <;> omega

theorem exists_exponents_of_monotone (d : ℕ → ℕ) (hd : Monotone d) (hz : d 0 = 0)
    (m : ℕ) (hm : ∀ᶠ h in atTop, d h = m) :
    ∃ e : Multiset ℕ, e.card = m ∧ ∀ h, exponentCount e h = d h := by
  have aux (n : ℕ) : ∃ e : Multiset ℕ, e.card = d n ∧
      ∀ h, exponentCount e h = d (min h n) := by
    induction n with
    | zero => exact ⟨0, by simp [hz], by simp [exponentCount, hz]⟩
    | succ n ih =>
      obtain ⟨e, he, hc⟩ := ih
      let t := Multiset.replicate (d (n + 1) - d n) n
      refine ⟨e + t, ?_, fun h => ?_⟩
      · rw [Multiset.card_add, he, Multiset.card_replicate, Nat.add_sub_of_le (hd n.le_succ)]
      rw [exponentCount, Multiset.filter_add, Multiset.card_add, ← exponentCount, hc]
      by_cases hh : n < h
      · have ht : t.filter (· < h) = t := Multiset.filter_eq_self.mpr fun i hi =>
          (Multiset.eq_of_mem_replicate hi).symm ▸ hh
        rw [ht, Multiset.card_replicate, min_eq_right hh.le, min_eq_right hh,
          Nat.add_sub_of_le (hd n.le_succ)]
      · have ht : t.filter (· < h) = 0 := Multiset.filter_eq_nil.mpr fun i hi =>
          (Multiset.eq_of_mem_replicate hi).symm ▸ hh
        rw [ht, Multiset.card_zero, add_zero, min_eq_left (le_of_not_gt hh),
          min_eq_left ((le_of_not_gt hh).trans n.le_succ)]
  obtain ⟨n, hn⟩ := eventually_atTop.1 hm
  obtain ⟨e, he, hc⟩ := aux n
  refine ⟨e, he.trans (hn n le_rfl), fun h => ?_⟩
  rw [hc]
  rcases le_total h n with hle | hle
  · rw [min_eq_left hle]
  rw [min_eq_right hle, hn n le_rfl, hn h hle]

end B0188
