module

public import B0116.Words.Types
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace B0116

open Finset
open scoped Nat

noncomputable section

theorem factorial_le_factorial_mul_pow (m k : ℕ) : (m + k)! ≤ m ! * (m + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    calc (m + k + 1) * (m + k)! ≤ (m + k + 1) * (m ! * (m + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + k + 1) * (m ! * (m + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
      _ = m ! * ((m + k + 1) ^ k * (m + k + 1)) := by ring

theorem factorial_mul_pow_le_factorial_mul_pow (l m : ℕ) : l ! * l ^ m ≤ m ! * l ^ l := by
  rcases le_total l m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : l ! * l ^ k ≤ (l + k)! :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ l) k)).trans
        Nat.factorial_mul_pow_le_factorial
    calc l ! * l ^ (l + k) = l ! * l ^ k * l ^ l := by ring
      _ ≤ (l + k)! * l ^ l := Nat.mul_le_mul_right _ h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    calc (m + k)! * (m + k) ^ m ≤ m ! * (m + k) ^ k * (m + k) ^ m :=
          Nat.mul_le_mul_right _ (factorial_le_factorial_mul_pow m k)
      _ = m ! * (m + k) ^ (m + k) := by ring

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem card_piAntidiag_le (n : ℕ) :
    #(piAntidiag (univ : Finset B) n) ≤ (n + 1) ^ Fintype.card B := by
  have hsub : piAntidiag (univ : Finset B) n ⊆ Fintype.piFinset fun _ => range (n + 1) := by
    intro f hf
    rw [mem_piAntidiag] at hf
    rw [Fintype.mem_piFinset]
    intro b
    rw [mem_range, Nat.lt_succ_iff, ← hf.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  calc #(piAntidiag univ n) ≤ #(Fintype.piFinset fun _ : B => range (n + 1)) := card_le_card hsub
    _ = (n + 1) ^ Fintype.card B := by
        rw [Fintype.card_piFinset, prod_const, card_range, card_univ]

theorem factorial_mul_prod_pow_le (k : B → ℕ) :
    (∑ b, k b)! * ∏ b, k b ^ k b ≤ (∏ b, (k b)!) * (∑ b, k b) ^ (∑ b, k b) := by
  set n := ∑ b, k b with hn
  have hmem : k ∈ piAntidiag univ n := by
    rw [mem_piAntidiag]
    exact ⟨hn.symm, fun i _ => mem_univ i⟩
  have hsum := sum_pow_eq_sum_piAntidiag (R := ℕ) univ k n
  rw [← hn] at hsum
  have hle : Nat.multinomial univ k * ∏ b, k b ^ k b ≤ n ^ n := by
    rw [hsum]
    exact single_le_sum (f := fun k' => Nat.multinomial univ k' * ∏ i, k i ^ k' i)
      (fun _ _ => Nat.zero_le _) hmem
  have hspec := Nat.multinomial_spec univ k
  rw [← hn] at hspec
  calc n ! * ∏ b, k b ^ k b = (∏ b, (k b)!) * (Nat.multinomial univ k * ∏ b, k b ^ k b) := by
        rw [← hspec]
        ring
    _ ≤ (∏ b, (k b)!) * n ^ n := Nat.mul_le_mul_left _ hle

omit [DecidableEq B] in
theorem prod_factorial_mul_term_le (k k' : B → ℕ) (h : ∑ b, k' b = ∑ b, k b) :
    (∏ b, (k b)!) * (Nat.multinomial univ k' * ∏ b, k b ^ k' b) ≤
      (∑ b, k b)! * ∏ b, k b ^ k b := by
  have hspec := Nat.multinomial_spec univ k'
  rw [h] at hspec
  have hpos : 0 < ∏ b, (k' b)! := prod_pos fun b _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (∏ b, (k' b)!) * ((∏ b, (k b)!) * (Nat.multinomial univ k' * ∏ b, k b ^ k' b))
      = ((∏ b, (k' b)!) * Nat.multinomial univ k') * ∏ b, ((k b)! * k b ^ k' b) := by
        rw [prod_mul_distrib]
        ring
    _ ≤ (∑ b, k b)! * ∏ b, ((k' b)! * k b ^ k b) := by
        rw [hspec]
        exact Nat.mul_le_mul_left _ (prod_le_prod
          fun b _ => factorial_mul_pow_le_factorial_mul_pow _ _)
    _ = (∏ b, (k' b)!) * ((∑ b, k b)! * ∏ b, k b ^ k b) := by
        rw [prod_mul_distrib]
        ring

theorem prod_factorial_mul_pow_le (k : B → ℕ) :
    (∏ b, (k b)!) * (∑ b, k b) ^ (∑ b, k b) ≤
      (∑ b, k b + 1) ^ Fintype.card B * ((∑ b, k b)! * ∏ b, k b ^ k b) := by
  set n := ∑ b, k b with hn
  have hsum := sum_pow_eq_sum_piAntidiag (R := ℕ) univ k n
  rw [← hn] at hsum
  rw [hsum, mul_sum]
  calc ∑ k' ∈ piAntidiag univ n, (∏ b, (k b)!) * (Nat.multinomial univ k' * ∏ b, k b ^ k' b)
      ≤ ∑ k' ∈ piAntidiag univ n, n ! * ∏ b, k b ^ k b :=
        sum_le_sum fun k' hk' => prod_factorial_mul_term_le k k' (by
          rw [mem_piAntidiag] at hk'
          exact hk'.1.trans hn)
    _ = #(piAntidiag univ n) * (n ! * ∏ b, k b ^ k b) := by rw [sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ Fintype.card B * (n ! * ∏ b, k b ^ k b) :=
        Nat.mul_le_mul_right _ (card_piAntidiag_le n)

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

omit [Fintype A] in
theorem letterCount_le (x : Fin N → A) (α : A) : letterCount x α ≤ N := by
  have h := card_filter_le (univ : Finset (Fin N)) fun i => x i = α
  rwa [card_univ, Fintype.card_fin] at h

theorem card_typeClass_mul_prod_pow_le (x y : Fin N → A) :
    #(typeClass x y) * ∏ r, jointType x y r ^ jointType x y r ≤
      ∏ α, letterCount x α ^ letterCount x α := by
  have hrow : ∀ α, (letterCount x α)! * ∏ β, jointType x y (α, β) ^ jointType x y (α, β) ≤
      (∏ β, (jointType x y (α, β))!) * letterCount x α ^ letterCount x α := by
    intro α
    have h := factorial_mul_prod_pow_le fun β => jointType x y (α, β)
    rwa [sum_jointType_snd] at h
  have hc := card_typeClass_mul x y
  have hpos : 0 < ∏ r, (jointType x y r)! := prod_pos fun r _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (∏ r, (jointType x y r)!) * (#(typeClass x y) * ∏ r, jointType x y r ^ jointType x y r)
      = (#(typeClass x y) * ∏ r, (jointType x y r)!) * ∏ r, jointType x y r ^ jointType x y r := by
        ring
    _ = ∏ α, ((letterCount x α)! * ∏ β, jointType x y (α, β) ^ jointType x y (α, β)) := by
        rw [hc, prod_mul_distrib, Fintype.prod_prod_type]
    _ ≤ ∏ α, ((∏ β, (jointType x y (α, β))!) * letterCount x α ^ letterCount x α) :=
        prod_le_prod fun α _ => hrow α
    _ = (∏ r, (jointType x y r)!) * ∏ α, letterCount x α ^ letterCount x α := by
        rw [prod_mul_distrib, Fintype.prod_prod_type]

theorem prod_pow_le_card_typeClass_mul (x y : Fin N → A) :
    ∏ α, letterCount x α ^ letterCount x α ≤
      (N + 1) ^ (Fintype.card A * Fintype.card A) *
        (#(typeClass x y) * ∏ r, jointType x y r ^ jointType x y r) := by
  have hrow : ∀ α, (∏ β, (jointType x y (α, β))!) * letterCount x α ^ letterCount x α ≤
      (N + 1) ^ Fintype.card A *
        ((letterCount x α)! * ∏ β, jointType x y (α, β) ^ jointType x y (α, β)) := by
    intro α
    have h := prod_factorial_mul_pow_le fun β => jointType x y (α, β)
    rw [sum_jointType_snd] at h
    refine h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _))
    exact Nat.succ_le_succ (letterCount_le x α)
  have hc := card_typeClass_mul x y
  have hpos : 0 < ∏ r, (jointType x y r)! := prod_pos fun r _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (∏ r, (jointType x y r)!) * ∏ α, letterCount x α ^ letterCount x α
      = ∏ α, ((∏ β, (jointType x y (α, β))!) * letterCount x α ^ letterCount x α) := by
        rw [prod_mul_distrib, Fintype.prod_prod_type]
    _ ≤ ∏ α, ((N + 1) ^ Fintype.card A *
          ((letterCount x α)! * ∏ β, jointType x y (α, β) ^ jointType x y (α, β))) :=
        prod_le_prod fun α _ => hrow α
    _ = (N + 1) ^ (Fintype.card A * Fintype.card A) *
          ((∏ α, (letterCount x α)!) * ∏ r, jointType x y r ^ jointType x y r) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, ← pow_mul,
          Fintype.prod_prod_type]
    _ = (∏ r, (jointType x y r)!) * ((N + 1) ^ (Fintype.card A * Fintype.card A) *
          (#(typeClass x y) * ∏ r, jointType x y r ^ jointType x y r)) := by
        rw [← hc]
        ring

def jointTypeCondEntropy (x y : Fin N → A) : ℝ :=
  ∑ r, Real.negMulLog (jointType x y r) - ∑ α, Real.negMulLog (letterCount x α)

theorem log_prod_pow_self {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    Real.log ((∏ i ∈ s, k i ^ k i : ℕ) : ℝ) = ∑ i ∈ s, (k i : ℝ) * Real.log (k i) := by
  have hne : ∀ i ∈ s, ((k i : ℝ) ^ k i) ≠ 0 := fun i _ => by
    rcases Nat.eq_zero_or_pos (k i) with h | h
    · rw [h]
      simp
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 h.ne')
  push_cast
  rw [Real.log_prod hne]
  exact sum_congr rfl fun i _ => Real.log_pow _ _

theorem jointTypeCondEntropy_eq (x y : Fin N → A) :
    jointTypeCondEntropy x y =
      Real.log ((∏ α, letterCount x α ^ letterCount x α : ℕ) : ℝ) -
        Real.log ((∏ r, jointType x y r ^ jointType x y r : ℕ) : ℝ) := by
  rw [log_prod_pow_self, log_prod_pow_self, jointTypeCondEntropy]
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib]
  ring

theorem prod_pow_self_pos {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    (0 : ℝ) < ((∏ i ∈ s, k i ^ k i : ℕ) : ℝ) := by
  refine Nat.cast_pos.2 (prod_pos fun i _ => ?_)
  rcases Nat.eq_zero_or_pos (k i) with h | h
  · rw [h]
    simp
  · exact pow_pos h _

theorem log_card_typeClass_le (x y : Fin N → A) :
    Real.log #(typeClass x y) ≤ jointTypeCondEntropy x y := by
  have h := card_typeClass_mul_prod_pow_le x y
  have hc : (0 : ℝ) < #(typeClass x y) := Nat.cast_pos.2 (typeClass_card_pos x y)
  have hP := prod_pow_self_pos univ (jointType x y)
  have hl := Real.log_le_log (by rw [Nat.cast_mul]; exact mul_pos hc hP) (Nat.cast_le.2 h)
  rw [Nat.cast_mul, Real.log_mul hc.ne' hP.ne'] at hl
  rw [jointTypeCondEntropy_eq]
  linarith

theorem jointTypeCondEntropy_le (x y : Fin N → A) :
    jointTypeCondEntropy x y ≤
      (Fintype.card A * Fintype.card A : ℕ) * Real.log (N + 1) + Real.log #(typeClass x y) := by
  have h := prod_pow_le_card_typeClass_mul x y
  have hc : (0 : ℝ) < #(typeClass x y) := Nat.cast_pos.2 (typeClass_card_pos x y)
  have hP := prod_pow_self_pos univ (jointType x y)
  have hQ := prod_pow_self_pos univ (letterCount x)
  have hN : (0 : ℝ) < ((N + 1) ^ (Fintype.card A * Fintype.card A) : ℕ) := by positivity
  have hl := Real.log_le_log hQ (Nat.cast_le.2 h)
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hN.ne' (mul_pos hc hP).ne',
    Real.log_mul hc.ne' hP.ne'] at hl
  have e : Real.log (((N + 1) ^ (Fintype.card A * Fintype.card A) : ℕ) : ℝ) =
      (Fintype.card A * Fintype.card A : ℕ) * Real.log (N + 1) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [jointTypeCondEntropy_eq]
  linarith

end

end B0116
