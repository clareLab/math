module

public import B0093.DecisionTrees
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {K : Type} [DecidableEq K]

def DecidesEmptinessOn (T : DecisionTree K) (U : Finset K) : Prop :=
  ∀ G ⊆ U, T.eval (charVec G) = decide (G = ∅)

theorem decidesEmptinessOn_mono {T : DecisionTree K} {U V : Finset K} (h : DecidesEmptinessOn T U)
    (hVU : V ⊆ U) :
    DecidesEmptinessOn T V := fun G hG => h G (hG.trans hVU)

theorem choose_le_sum_numQueries (T : DecisionTree K) (U : Finset K) (hT : DecidesEmptinessOn T U)
    (k : ℕ) :
    (U.card + 1).choose (k + 1) ≤
      (∑ G ∈ U.powersetCard k, T.numQueries (charVec G)) + if k = 0 then 1 else 0 := by
  induction T generalizing U with
  | leaf y =>
    have hy : y = true := by simpa [eval] using hT ∅ (empty_subset _)
    have hU : U = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
      have := hT {i} (singleton_subset_iff.mpr hi)
      simp [eval, hy] at this
    subst hU
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [card_empty, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  | node q next ih =>
    set W := U.erase q with hWdef
    have hqG : ∀ G ⊆ W, charVec G q = false := by
      intro G hG
      simp only [charVec, decide_eq_false_iff_not]
      intro h
      exact notMem_erase q U (hG h)
    have hW : DecidesEmptinessOn (next false) W := by
      intro G hG
      have := hT G (hG.trans (erase_subset _ _))
      simpa [eval, hqG G hG] using this
    have h1 := ih false W hW
    have hsub : ∑ G ∈ W.powersetCard k, (next false).numQueries (charVec G) ≤
        ∑ G ∈ U.powersetCard k, (next (charVec G q)).numQueries (charVec G) := by
      calc ∑ G ∈ W.powersetCard k, (next false).numQueries (charVec G)
          = ∑ G ∈ W.powersetCard k, (next (charVec G q)).numQueries (charVec G) := by
            apply sum_congr rfl
            intro G hG
            rw [hqG G (mem_powersetCard.mp hG).1]
        _ ≤ _ := sum_le_sum_of_subset (powersetCard_mono (erase_subset _ _))
    have hsum : ∑ G ∈ U.powersetCard k, (node q next).numQueries (charVec G) =
        ∑ G ∈ U.powersetCard k, (next (charVec G q)).numQueries (charVec G) +
          U.card.choose k := by
      simp [numQueries, sum_add_distrib, card_powersetCard]
    have hc : (U.card + 1).choose (k + 1) = U.card.choose k + U.card.choose (k + 1) :=
      Nat.choose_succ_succ _ _
    have hcard : U.card ≤ W.card + 1 := by
      rw [hWdef]
      have := pred_card_le_card_erase (a := q) (s := U)
      omega
    have hle : U.card.choose (k + 1) ≤ (W.card + 1).choose (k + 1) :=
      Nat.choose_le_choose _ hcard
    rw [hsum]
    omega

def expectedFirstHit (r f : ℕ) : ℚ := ((r : ℚ) + 1) / ((f : ℚ) + 1) - if f = 0 then 1 else 0

theorem expectedFirstHit_mul_choose (r k : ℕ) :
    expectedFirstHit r k * (r.choose k : ℚ) =
      ((r + 1).choose (k + 1) : ℚ) - if k = 0 then 1 else 0 := by
  have h := Nat.add_one_mul_choose_eq r k
  have h' : ((r : ℚ) + 1) * (r.choose k : ℚ) = ((r + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast h
  unfold expectedFirstHit
  split_ifs with hk
  · subst hk
    simp
  · have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [sub_zero, div_mul_eq_mul_div, h', mul_div_assoc, div_self hk1, mul_one, sub_zero]

theorem expectedFirstHit_le_average (T : DecisionTree K) (U : Finset K)
    (hT : DecidesEmptinessOn T U) (k : ℕ) :
    expectedFirstHit U.card k * (U.card.choose k : ℚ) ≤
      ∑ G ∈ U.powersetCard k, (T.numQueries (charVec G) : ℚ) := by
  rw [expectedFirstHit_mul_choose]
  have h := choose_le_sum_numQueries T U hT k
  have h' : ((U.card + 1).choose (k + 1) : ℚ) ≤
      (∑ G ∈ U.powersetCard k, (T.numQueries (charVec G) : ℚ)) + if k = 0 then 1 else 0 := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast at this
    split_ifs at this ⊢ <;> simpa using this
  linarith

theorem card_le_numQueries_of_decidesEmptinessOn (T : DecisionTree K) (U : Finset K)
    (hT : DecidesEmptinessOn T U) : U.card ≤ T.numQueries (charVec ∅) := by
  have h := choose_le_sum_numQueries T U hT 0
  simpa using h

end B0093
