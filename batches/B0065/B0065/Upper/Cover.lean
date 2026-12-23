module

public import B0041.Cover.Final
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements

def rankBound (D m Q : ℕ) : ℕ :=
  cBar D * vBar D * (1 + (4 * aB D + 3) ^ m * Q) + D * (2 * aB D + 1) ^ m * Q

variable {D : ℕ} [NeZero D] {X : Type*} [Fintype X] [LinearOrder X] {s : Fin D → Equiv.Perm X}
  {m B Q : ℕ}

theorem card_balls_le_of_ball_bound
    (hball : ∀ L, ((univ.filter (IsDefect s)).biUnion fun β => ball s β L).card ≤
      B * Q * (2 * L + 1) ^ m)
    {K i : ℕ} (hi : i + 1 ≤ K) :
    ((cent s K (i + 1)).biUnion fun x => ball s x (scl K (i + 1) / 3)).card ≤
      B * Q * ((4 * aB D + 3) ^ m * scl K (i + 1) ^ m) := by
  set r := scl K (i + 1)
  have hr1 : 1 ≤ r := one_le_scl K _
  have hsub : ((cent s K (i + 1)).biUnion fun x => ball s x (r / 3)) ⊆
      (univ.filter (IsDefect s)).biUnion fun β => ball s β ((2 * aB D + 1) * r) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    obtain ⟨β, hβ, hxβ⟩ := exists_defect_of_not_defectFree (cent_not_defectFree hi hx)
    refine mem_biUnion.2 ⟨β, mem_filter.2 ⟨mem_univ β, hβ⟩, (mem_ball s).2 ?_⟩
    refine (Reach.trans s (Reach.symm s hxβ) ((mem_ball s).1 hpx)).mono s ?_
    have : r / 3 ≤ r := Nat.div_le_self r 3
    nlinarith
  refine (card_le_card hsub).trans ((hball _).trans (Nat.mul_le_mul_left _ ?_))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) m

theorem card_uncovered_le_of_ball_bound
    (hball : ∀ L, ((univ.filter (IsDefect s)).biUnion fun β => ball s β L).card ≤
      B * Q * (2 * L + 1) ^ m) (K : ℕ) :
    (uncovered s K).card ≤ B * Q * (2 * aB D + 1) ^ m := by
  have hsub : uncovered s K ⊆ (univ.filter (IsDefect s)).biUnion fun β => ball s β (aB D) := by
    intro p hp
    have hnc : ¬ DefectFree s p (aB D * scl K K) := fun hc =>
      (mem_filter.1 hp).2 (defectFree_mem_covS K K hc)
    rw [show scl K K = 1 by simp [scl], mul_one] at hnc
    obtain ⟨β, hβ, hpβ⟩ := exists_defect_of_not_defectFree hnc
    exact mem_biUnion.2 ⟨β, mem_filter.2 ⟨mem_univ β, hβ⟩, (mem_ball s).2 (Reach.symm s hpβ)⟩
  exact (card_le_card hsub).trans (hball _)

theorem total_le_of_ball_bound (hm : 2 ≤ m)
    (hball : ∀ L, ((univ.filter (IsDefect s)).biUnion fun β => ball s β L).card ≤
      B * Q * (2 * L + 1) ^ m)
    (K : ℕ) (hK : 2 ^ (K * m) * B ≤ Fintype.card X) :
    2 ^ K * (∑ c ∈ centers s K, centerBound s K c + D * (uncovered s K).card) ≤
      rankBound D m Q * Fintype.card X := by
  set n := Fintype.card X
  set C := cBar D * vBar D with hC
  have hS : ∀ j ∈ range (K + 1), 2 ^ K * ∑ x ∈ cent s K j, centerBound s K (j, x) ≤
      if j = 0 then C * n else 2 ^ K * (C * B * Q * (4 * aB D + 3) ^ m * scl K j ^ (m - 1)) := by
    intro j hj
    have hjK : j ≤ K := by have := mem_range.1 hj; omega
    have h1 := scl_mul_sum_le (s := s) K j
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      subst hj0
      have e : scl K 0 = 2 ^ K := by simp [scl]
      rw [e] at h1
      refine h1.trans (Nat.mul_le_mul_left _ ?_)
      exact card_le_univ _
    · rw [ite_eq_right hj0]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 := card_balls_le_of_ball_bound hball hjK
      have h3 : scl K (i + 1) * ∑ x ∈ cent s K (i + 1), centerBound s K (i + 1, x) ≤
          scl K (i + 1) * (C * B * Q * (4 * aB D + 3) ^ m * scl K (i + 1) ^ (m - 1)) := by
        refine h1.trans ?_
        have e : scl K (i + 1) * scl K (i + 1) ^ (m - 1) = scl K (i + 1) ^ m := by
          rw [← pow_succ']
          congr 1
          omega
        calc C * ((cent s K (i + 1)).biUnion fun x => ball s x (scl K (i + 1) / 3)).card
            ≤ C * (B * Q * ((4 * aB D + 3) ^ m * scl K (i + 1) ^ m)) := Nat.mul_le_mul_left _ h2
          _ = scl K (i + 1) * (C * B * Q * (4 * aB D + 3) ^ m * scl K (i + 1) ^ (m - 1)) := by
              rw [← e]
              ring
      have h4 := Nat.le_of_mul_le_mul_left h3 (one_le_scl K _)
      exact Nat.mul_le_mul_left _ h4
  have hsum : 2 ^ K * ∑ c ∈ centers s K, centerBound s K c ≤
      C * n + 2 ^ K * (C * B * Q * (4 * aB D + 3) ^ m *
        ∑ j ∈ Ico 1 (K + 1), scl K j ^ (m - 1)) := by
    rw [sum_centers, mul_sum]
    refine (sum_le_sum hS).trans (le_of_eq ?_)
    rw [sum_range_succ', ite_eq_left rfl, add_comm, mul_sum, mul_sum]
    congr 1
    rw [sum_Ico_eq_sum_range, show K + 1 - 1 = K by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero i), add_comm 1 i]
  have hgeo := sum_Ico_scl_le hm K
  have hpow : 2 ^ K * 2 ^ (K * (m - 1)) = 2 ^ (K * m) := by
    rw [← pow_add]
    congr 1
    have : 1 ≤ m := by omega
    calc K + K * (m - 1) = K * (1 + (m - 1)) := by ring
      _ = K * m := by congr 1; omega
  have hmid : 2 ^ K * (C * B * Q * (4 * aB D + 3) ^ m *
      ∑ j ∈ Ico 1 (K + 1), scl K j ^ (m - 1)) ≤ C * Q * (4 * aB D + 3) ^ m * n := by
    calc 2 ^ K * (C * B * Q * (4 * aB D + 3) ^ m * ∑ j ∈ Ico 1 (K + 1), scl K j ^ (m - 1))
        ≤ 2 ^ K * (C * B * Q * (4 * aB D + 3) ^ m * 2 ^ (K * (m - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgeo)
      _ = C * Q * (4 * aB D + 3) ^ m * (2 ^ (K * m) * B) := by rw [← hpow]; ring
      _ ≤ C * Q * (4 * aB D + 3) ^ m * n := Nat.mul_le_mul_left _ hK
  have hU : 2 ^ K * (D * (uncovered s K).card) ≤ D * (2 * aB D + 1) ^ m * Q * n := by
    have h1 := card_uncovered_le_of_ball_bound hball K
    have h2 : 2 ^ K ≤ 2 ^ (K * m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
    calc 2 ^ K * (D * (uncovered s K).card) ≤ 2 ^ (K * m) * (D * (B * Q * (2 * aB D + 1) ^ m)) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ h1)
      _ = D * (2 * aB D + 1) ^ m * Q * (2 ^ (K * m) * B) := by ring
      _ ≤ D * (2 * aB D + 1) ^ m * Q * n := Nat.mul_le_mul_left _ hK
  calc 2 ^ K * (∑ c ∈ centers s K, centerBound s K c + D * (uncovered s K).card)
      = 2 ^ K * ∑ c ∈ centers s K, centerBound s K c + 2 ^ K * (D * (uncovered s K).card) := by ring
    _ ≤ C * n + C * Q * (4 * aB D + 3) ^ m * n + D * (2 * aB D + 1) ^ m * Q * n := by
        have := hsum.trans (Nat.add_le_add_left hmid _)
        omega
    _ = rankBound D m Q * n := by
        unfold rankBound
        rw [← hC]
        ring

theorem exists_commuting_of_ball_bound (hm : 2 ≤ m) (hB : 1 ≤ B) (hBn : B ≤ Fintype.card X)
    (hball : ∀ L, ((univ.filter (IsDefect s)).biUnion fun β => ball s β L).card ≤
      B * Q * (2 * L + 1) ^ m) :
    ∃ σ : Fin D → Equiv.Perm X, PairwiseCommuting σ ∧
      changeCount s σ ^ m ≤
        (2 * rankBound D m Q) ^ m * Fintype.card X ^ (m - 1) * B := by
  set n := Fintype.card X
  set K := Nat.findGreatest (fun k => 2 ^ (k * m) * B ≤ n) n
  have hK1 : 2 ^ (K * m) * B ≤ n := Nat.findGreatest_spec (P := fun k => 2 ^ (k * m) * B ≤ n)
    (Nat.zero_le n) (by simpa using hBn)
  have hK2 : n < 2 ^ ((K + 1) * m) * B := by
    by_cases hKn : K + 1 ≤ n
    · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self K) hKn
      push Not at this
      exact this
    · have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (K + 1) ≤ 2 ^ ((K + 1) * m) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
      have h3 : 2 ^ ((K + 1) * m) ≤ 2 ^ ((K + 1) * m) * B := Nat.le_mul_of_pos_right _ hB
      omega
  obtain ⟨t, ht, hcost⟩ := commApprox_univ (s := s) K
  obtain ⟨σ, hσ, hcomm⟩ := exists_perm_of_isCommutingOn ht
  refine ⟨σ, hcomm, ?_⟩
  set E := changeCount s σ with hE
  have hEle : E ≤ ∑ c ∈ centers s K, centerBound s K c + D * (uncovered s K).card := by
    refine le_trans (le_of_eq ?_) hcost
    rw [hE, changeCount_eq_sum]
    unfold changeOn
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine filter_congr fun x _ => ?_
    rw [hσ]
    exact ne_comm
  have hRE : 2 ^ K * E ≤ rankBound D m Q * n :=
    (Nat.mul_le_mul_left _ hEle).trans (total_le_of_ball_bound hm hball K hK1)
  have h1 : (2 ^ K * E) ^ m ≤ (rankBound D m Q * n) ^ m := Nat.pow_le_pow_left hRE m
  have h2 : (rankBound D m Q * n) ^ m ≤
      rankBound D m Q ^ m * n ^ (m - 1) * (2 ^ m * (2 ^ K) ^ m * B) := by
    have e : (rankBound D m Q * n) ^ m = rankBound D m Q ^ m * n ^ (m - 1) * n := by
      rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have e2 : 2 ^ ((K + 1) * m) = 2 ^ m * (2 ^ K) ^ m := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e]
    rw [e2] at hK2
    exact Nat.mul_le_mul_left _ hK2.le
  have h3 : (2 ^ K) ^ m * E ^ m ≤
      (2 ^ K) ^ m * ((2 * rankBound D m Q) ^ m * n ^ (m - 1) * B) := by
    have := h1.trans h2
    rw [mul_pow] at this
    calc (2 ^ K) ^ m * E ^ m ≤ rankBound D m Q ^ m * n ^ (m - 1) * (2 ^ m * (2 ^ K) ^ m * B) :=
          this
      _ = (2 ^ K) ^ m * ((2 * rankBound D m Q) ^ m * n ^ (m - 1) * B) := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

end B0065
