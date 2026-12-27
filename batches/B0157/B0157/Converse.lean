module

public import B0157.BernoulliAverage
public import B0034.Basic.Rank
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements

variable {K : Type*} [Field K] [DecidableEq K]

section Support

variable {k : ℕ} {d : Fin k → ℕ}

theorem card_support_kronProd (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (x : Fin (∏ i, d i)) :
    (univ.filter fun y => kronProd A x y ≠ 0).card =
      ∏ i, (univ.filter fun v => A i (finPiFinEquiv.symm x i) v ≠ 0).card := by
  rw [← Fintype.card_piFinset (fun i => univ.filter fun v => A i (finPiFinEquiv.symm x i) v ≠ 0)]
  refine Finset.card_bij' (fun y _ => finPiFinEquiv.symm y) (fun f _ => finPiFinEquiv f)
    (fun y hy => ?_) (fun f hf => ?_) (fun y _ => by simp) (fun f _ => by simp)
  · simp only [mem_filter, mem_univ, true_and, kronProd, of_apply,
      Finset.prod_ne_zero_iff, true_implies] at hy
    simpa [Fintype.mem_piFinset] using hy
  · simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hf
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [kronProd, of_apply, Equiv.symm_apply_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hf i

theorem card_support_le_one_of_isMonomial {n : ℕ} {P : Matrix (Fin n) (Fin n) K}
    (hP : IsMonomial P) (u : Fin n) : (univ.filter fun v => P u v ≠ 0).card ≤ 1 := by
  obtain ⟨j, -, hj⟩ := hP.1 u
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [hj a (mem_filter.mp ha).2, hj b (mem_filter.mp hb).2]

theorem card_support_kronProd_le {D m₀ : ℕ} (hD : 1 ≤ D) (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (hd : ∀ i, d i ≤ D) (hm : nonMonomialCount A ≤ m₀) (x : Fin (∏ i, d i)) :
    (univ.filter fun y => kronProd A x y ≠ 0).card ≤ D ^ m₀ := by
  classical
  rw [card_support_kronProd]
  calc ∏ i, (univ.filter fun v => A i (finPiFinEquiv.symm x i) v ≠ 0).card
      ≤ ∏ i, (if IsMonomial (A i) then 1 else D) := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs with h
        · exact card_support_le_one_of_isMonomial h _
        · exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; exact hd i)
    _ = D ^ nonMonomialCount A := by
        rw [Finset.prod_ite, prod_const_one, one_mul, prod_const, nonMonomialCount,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ D ^ m₀ := Nat.pow_le_pow_right hD hm

end Support

section Rank

variable {n : ℕ}

theorem subRank_le_sum_support (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    (subRank B I J : ℝ) ≤ ∑ x, (if x ∈ I then (1 : ℝ) else 0) *
      (1 - if J ∩ univ.filter (fun y => B x y ≠ 0) = ∅ then 1 else 0) := by
  classical
  have h := B0034.rank_le_of_zero_rows (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n))
    (univ.filter fun x : I => ¬ J ∩ univ.filter (fun y => B x y ≠ 0) = ∅) (fun x hx y => by
      simp only [mem_filter, mem_univ, true_and, not_not] at hx
      by_contra hxy
      have hy : (y : Fin n) ∈ J ∩ univ.filter (fun y => B x y ≠ 0) := by
        simp only [mem_inter, mem_filter, mem_univ, true_and]
        exact ⟨y.2, hxy⟩
      rw [hx] at hy
      exact Finset.notMem_empty _ hy)
  unfold subRank
  refine (Nat.cast_le.mpr h).trans_eq ?_
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem_eq, ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem bernoulliAvg_subRank_le_support (B : Matrix (Fin n) (Fin n) K) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) ≤
      ∑ x, a * (1 - (1 - b) ^ (univ.filter fun y => B x y ≠ 0).card) := by
  refine (bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J => subRank_le_sum_support B I J).trans_eq ?_
  rw [bernoulliAvg_sum]
  exact Finset.sum_congr rfl fun x _ => bernoulliAvg_mem_mul_inter_eq_empty a b x _

end Rank

theorem half_sub_bernoulliAvg_kronProd_ge {D m₀ : ℕ} (hD : 1 ≤ D) {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hm : nonMonomialCount A ≤ m₀) :
    (1 / 2 : ℝ) ^ (1 + D ^ m₀) ≤
      1 / 2 - bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hd i).1)
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hle : bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd A) I J : ℝ)) ≤
      1 / 2 * (1 - (1 / 2) ^ D ^ m₀) * ((∏ i, d i : ℕ) : ℝ) := by
    refine (bernoulliAvg_subRank_le_support (kronProd A) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans ?_
    rw [h12]
    calc ∑ x, 1 / 2 * (1 - (1 / 2 : ℝ) ^ (univ.filter fun y => kronProd A x y ≠ 0).card)
        ≤ ∑ _x : Fin (∏ i, d i), 1 / 2 * (1 - (1 / 2 : ℝ) ^ D ^ m₀) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (card_support_kronProd_le hD A (fun i => (hd i).2) hm x)
          linarith
      _ = 1 / 2 * (1 - (1 / 2) ^ D ^ m₀) * ((∏ i, d i : ℕ) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hE : bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd A) I J : ℝ)) /
      ((∏ i, d i : ℕ) : ℝ) ≤ 1 / 2 * (1 - (1 / 2) ^ D ^ m₀) := (div_le_iff₀ hNpos).mpr hle
  rw [pow_add, pow_one]
  linarith

end B0157
