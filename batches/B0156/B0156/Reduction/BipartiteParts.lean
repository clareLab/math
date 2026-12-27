module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log
public import B0156.Statements.Main

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

lemma exists_testBit_ne {i j : Fin n} (h : i ≠ j) :
    ∃ b, Nat.testBit i.1 b ≠ Nat.testBit j.1 b := by
  by_contra hb
  push Not at hb
  exact h (Fin.ext (Nat.eq_of_testBit_eq hb))

open Classical in
noncomputable def differingBit (i j : Fin n) : ℕ :=
  if h : i ≠ j then Nat.find (exists_testBit_ne h) else 0

lemma testBit_differingBit {i j : Fin n} (h : i ≠ j) :
    Nat.testBit i.1 (differingBit i j) ≠ Nat.testBit j.1 (differingBit i j) := by
  classical
  unfold differingBit
  split_ifs
  exact Nat.find_spec (exists_testBit_ne h)

lemma differingBit_lt (i j : Fin n) : differingBit i j < Nat.log 2 n + 1 := by
  classical
  by_cases h : i ≠ j
  · by_contra hb
    push Not at hb
    have hn : n < 2 ^ differingBit i j :=
      (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
    have h1 := Nat.testBit_lt_two_pow (i.2.trans hn)
    have h2 := Nat.testBit_lt_two_pow (j.2.trans hn)
    exact testBit_differingBit h (h1.trans h2.symm)
  · unfold differingBit
    split_ifs
    exact Nat.succ_pos _

noncomputable def partIndex (T : Fin n × Fin n) : ℕ × Bool :=
  (differingBit T.1 T.2, Nat.testBit T.1.1 (differingBit T.1 T.2))

def partSet (n : ℕ) : Finset (ℕ × Bool) := range (Nat.log 2 n + 1) ×ˢ univ

def partSide (c : ℕ × Bool) : Finset (Fin n) := univ.filter fun k => Nat.testBit k.1 c.1 = c.2

lemma partIndex_mem (T : Fin n × Fin n) : partIndex T ∈ partSet n := by
  simp only [partSet, partIndex, mem_product, mem_range, mem_univ, and_true]
  exact differingBit_lt _ _

lemma card_partSet : (partSet n).card = 2 * (Nat.log 2 n + 1) := by
  rw [partSet, card_product, card_range, card_univ, Fintype.card_bool, mul_comm]

lemma mem_partSide_of_partIndex {T : Fin n × Fin n} {c : ℕ × Bool} (h : partIndex T = c) :
    T.1 ∈ partSide c := by
  subst h
  rw [partSide, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rfl⟩

lemma not_mem_partSide_of_partIndex {T : Fin n × Fin n} (hT : T.1 ≠ T.2) {c : ℕ × Bool}
    (h : partIndex T = c) : T.2 ∉ partSide c := by
  subst h
  rw [partSide, Finset.mem_filter]
  exact fun e => testBit_differingBit hT e.2.symm

lemma card_partSet_le_log (hn : 1 ≤ n) :
    ((partSet n).card : ℝ) ≤ 3 * Real.log (2 * n) := by
  rw [card_partSet]
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    have h0 : (0 : ℝ) < ((2 : ℝ) ^ Nat.log 2 n) := by positivity
    exact Real.log_le_log h0 (by exact_mod_cast hpow)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn0.ne'
  have hl2 := Real.log_two_gt_d9
  have hℓ : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hm : (Nat.log 2 n : ℝ) * 0.6931471803 ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hℓ
  push_cast
  rw [h2n]
  linarith

end B0156
