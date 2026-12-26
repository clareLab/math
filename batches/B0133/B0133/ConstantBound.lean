module

public import B0133.Recurrence

@[expose] public section

namespace B0133

open Finset
open scoped BigOperators

theorem binomialRecurrence_le (p : ℕ) [hp : Fact p.Prime] :
    ∀ j, 1 ≤ j → binomialRecurrence p j ≤ p * 2 ^ (p * (p + 1 - j) + (j - p)) := by
  have hp2 := hp.out.two_le
  suffices H : ∀ d j, p - j = d → 1 ≤ j →
      binomialRecurrence p j ≤ p * 2 ^ (p * (p + 1 - j) + (j - p)) from
    fun j hj => H _ j rfl hj
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih j hd hj1
  by_cases hpj : p ≤ j
  · rw [binomialRecurrence_of_le hpj]
    exact Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  rw [not_le] at hpj
  obtain ⟨E, hE⟩ : ∃ E, E = p * (p - j) := ⟨_, rfl⟩
  have hterm : ∀ m ∈ Ico 2 p, p.choose m / p * binomialRecurrence p (m + (j - 1)) ≤
      p.choose m * 2 ^ E := by
    intro m hm
    have hm' := mem_Ico.1 hm
    have h1 := ih (p - (m + (j - 1))) (by omega) (m + (j - 1)) rfl (by omega)
    have hexp : p * (p + 1 - (m + (j - 1))) + (m + (j - 1) - p) ≤ E := by
      rw [hE]
      rcases le_or_gt (m + (j - 1)) p with h | h
      · rw [show m + (j - 1) - p = 0 by omega, add_zero]
        exact Nat.mul_le_mul_left p (by omega)
      · rw [show p + 1 - (m + (j - 1)) = 0 by omega, mul_zero, zero_add]
        calc m + (j - 1) - p ≤ p := by omega
          _ ≤ p * (p - j) := Nat.le_mul_of_pos_right p (by omega)
    calc p.choose m / p * binomialRecurrence p (m + (j - 1))
        ≤ p.choose m / p * (p * 2 ^ E) := Nat.mul_le_mul_left _
          (h1.trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) hexp)))
      _ = p * (p.choose m / p) * 2 ^ E := by ring
      _ ≤ p.choose m * 2 ^ E := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have hchoose : 1 + ∑ m ∈ Ico 2 p, p.choose m ≤ 2 ^ p := by
    have h0 : (0 : ℕ) ∉ Ico 2 p := by simp
    have hsub : insert 0 (Ico 2 p) ⊆ range (p + 1) := by
      intro x hx
      simp only [mem_insert, mem_Ico, mem_range] at hx ⊢
      omega
    have := sum_le_sum_of_subset (f := fun m => p.choose m) hsub
    rw [sum_insert h0, Nat.choose_zero_right, Nat.sum_range_choose] at this
    exact this
  have hj : 2 ^ (j - 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by
    rw [hE]
    calc j - 1 ≤ p := by omega
      _ ≤ p * (p - j) := Nat.le_mul_of_pos_right p (by omega))
  have hexp : p * (p + 1 - j) + (j - p) = E + p := by
    rw [hE, show p + 1 - j = p - j + 1 by omega, show j - p = 0 by omega]
    ring
  rw [binomialRecurrence_of_lt hpj, hexp]
  calc 2 ^ (j - 1) + ∑ m ∈ Ico 2 p, p.choose m / p * binomialRecurrence p (m + (j - 1))
      ≤ 2 ^ E + ∑ m ∈ Ico 2 p, p.choose m * 2 ^ E := add_le_add hj (sum_le_sum hterm)
    _ = (1 + ∑ m ∈ Ico 2 p, p.choose m) * 2 ^ E := by rw [add_mul, one_mul, sum_mul]
    _ ≤ 2 ^ p * 2 ^ E := Nat.mul_le_mul_right _ hchoose
    _ = 1 * 2 ^ (E + p) := by rw [pow_add, one_mul, mul_comm]
    _ ≤ p * 2 ^ (E + p) := Nat.mul_le_mul_right _ (by omega)

theorem two_mul_mul_sum_le (p : ℕ) :
    2 * p * ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1) ≤ 3 ^ p := by
  have h3 : 3 ^ p = ∑ i ∈ range (p + 1), p.choose i * 2 ^ i := by
    have := add_pow (2 : ℕ) 1 p
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at this
    rw [this]
    exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm, Nat.cast_id]
  rw [h3, mul_sum]
  calc ∑ i ∈ Ico 1 p, 2 * p * (p.choose i / p * 2 ^ (i - 1))
      ≤ ∑ i ∈ Ico 1 p, p.choose i * 2 ^ i := sum_le_sum fun i hi => by
        have hi' := (mem_Ico.1 hi).1
        have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [e]
        calc 2 * p * (p.choose i / p * 2 ^ (i - 1)) =
            p * (p.choose i / p) * (2 * 2 ^ (i - 1)) := by ring
          _ ≤ p.choose i * (2 * 2 ^ (i - 1)) := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ ≤ ∑ i ∈ range (p + 1), p.choose i * 2 ^ i :=
        sum_le_sum_of_subset_of_nonneg (by
          intro x
          simp only [mem_Ico, mem_range]
          omega) (fun _ _ _ => Nat.zero_le _)

theorem one_add_le_two_pow (p : ℕ) [hp : Fact p.Prime] :
    1 + p * (2 ^ p * (1 + binomialRecurrence p 1 *
      ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1)) + 2 * p * (p - 1)) ≤
      2 ^ (p ^ 2 + 4 * p) := by
  have hp2 := hp.out.two_le
  obtain ⟨B, hB⟩ : ∃ B, B = binomialRecurrence p 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (p ^ 2) := ⟨_, rfl⟩
  rw [← hB, ← hS, ← ha]
  have hBle : B ≤ p * X := by
    have := binomialRecurrence_le p 1 le_rfl
    rw [show p * (p + 1 - 1) + (1 - p) = p ^ 2 by
      rw [show 1 - p = 0 by omega, Nat.add_sub_cancel, add_zero, sq]] at this
    rw [hB, hX]
    exact this
  have hSle : 2 * p * S ≤ 3 ^ p := by
    rw [hS]
    exact two_mul_mul_sum_le p
  have hpa : p ≤ a := by
    rw [ha]
    exact Nat.lt_two_pow_self.le
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Nat.one_le_two_pow
  have h34 : 3 ^ p ≤ a ^ 2 := by
    calc 3 ^ p ≤ 4 ^ p := Nat.pow_le_pow_left (by norm_num) p
      _ = a ^ 2 := by rw [ha, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hBS : 2 * (B * S) ≤ X * a ^ 2 := by
    calc 2 * (B * S) ≤ 2 * (p * X * S) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hBle)
      _ = X * (2 * p * S) := by ring
      _ ≤ X * a ^ 2 := Nat.mul_le_mul_left _ (hSle.trans h34)
  have h16 : 16 ≤ X := by
    rw [hX]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (p ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hfin : 2 ^ (p ^ 2 + 4 * p) = X * a ^ 4 := by
    rw [pow_add, hX, ha, ← pow_mul, mul_comm 4 p]
  rw [hfin]
  have t1 : 2 * (p * a * (B * S)) ≤ X * a ^ 4 := by
    calc 2 * (p * a * (B * S)) = p * a * (2 * (B * S)) := by ring
      _ ≤ a * a * (X * a ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_right a hpa) hBS
      _ = X * a ^ 4 := by ring
  have t2 : p * a ≤ a ^ 2 := by
    calc p * a ≤ a * a := Nat.mul_le_mul_right a hpa
      _ = a ^ 2 := by ring
  have t3 : 2 * p * p * (p - 1) ≤ 2 * a ^ 3 := by
    calc 2 * p * p * (p - 1) ≤ 2 * a * a * a :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpa) hpa)
            ((Nat.sub_le p 1).trans hpa)
      _ = 2 * a ^ 3 := by ring
  have h23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha1 (by norm_num)
  have h34' : a ^ 3 ≤ a ^ 4 := Nat.pow_le_pow_right ha1 (by norm_num)
  have h03 : 1 ≤ a ^ 3 := Nat.one_le_pow _ _ ha1
  have h16a : 16 * a ^ 4 ≤ X * a ^ 4 := Nat.mul_le_mul_right _ h16
  have e : 1 + p * (a * (1 + B * S) + 2 * p * (p - 1)) =
      1 + p * a + p * a * (B * S) + 2 * p * p * (p - 1) := by ring
  rw [e]
  linarith

theorem two_mul_denominator_eq (p k : ℕ) [hp : Fact p.Prime] :
    2 * (2 + 2 ^ (k + 2) * cubeCorrelationConstant p k) =
      4 + 2 ^ (2 * k + 2) * ((p * (2 ^ p * (1 + binomialRecurrence p 1 *
        ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1)) + 2 * p * (p - 1)) : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rw [cubeCorrelationConstant]
  push_cast [Nat.cast_sub hp1]
  ring

theorem failureConstant_bounds (p k : ℕ) [hp : Fact p.Prime] :
    1 / (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / (2 : ℝ) ^ (2 * k + 5) := by
  have hp2 := hp.out.two_le
  obtain ⟨R, hR⟩ : ∃ R, R = p * (2 ^ p * (1 + binomialRecurrence p 1 *
      ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1)) + 2 * p * (p - 1)) := ⟨_, rfl⟩
  have hc : failureConstant p k = 1 / (4 + 2 ^ (2 * k + 2) * (R : ℝ)) := by
    rw [failureConstant, two_mul_denominator_eq, ← hR]
  have hG : 1 + R ≤ 2 ^ (p ^ 2 + 4 * p) := by
    rw [hR]
    exact one_add_le_two_pow p
  have hlow : 4 + 2 ^ (2 * k + 2) * R ≤ 2 ^ (p ^ 2 + 4 * p + 2 * k + 2) := by
    have h4 : 4 ≤ 2 ^ (2 * k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 + 2 ^ (2 * k + 2) * R ≤ 2 ^ (2 * k + 2) * (1 + R) := by rw [mul_add, mul_one]; omega
      _ ≤ 2 ^ (2 * k + 2) * 2 ^ (p ^ 2 + 4 * p) := Nat.mul_le_mul_left _ hG
      _ = 2 ^ (p ^ 2 + 4 * p + 2 * k + 2) := by rw [← pow_add]; congr 1; ring
  have hR8 : 8 ≤ R := by
    have h4p : 4 ≤ 2 ^ p := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp2
    have hin : 4 ≤ 2 ^ p * (1 + binomialRecurrence p 1 *
        ∑ i ∈ Ico 1 p, p.choose i / p * 2 ^ (i - 1)) + 2 * p * (p - 1) :=
      le_add_right (h4p.trans (Nat.le_mul_of_pos_right _ (by omega)))
    rw [hR]
    calc 8 = 2 * 4 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hp2 hin
  have hup : 2 ^ (2 * k + 5) ≤ 4 + 2 ^ (2 * k + 2) * R := by
    have e : 2 ^ (2 * k + 5) = 2 ^ (2 * k + 2) * 8 := by
      rw [show 2 * k + 5 = 2 * k + 2 + 3 by ring, pow_add]
      norm_num
    rw [e]
    exact (Nat.mul_le_mul_left _ hR8).trans (Nat.le_add_left _ _)
  have hlowR : (4 + 2 ^ (2 * k + 2) * (R : ℝ)) ≤ (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) := by
    exact_mod_cast hlow
  have hupR : (2 : ℝ) ^ (2 * k + 5) ≤ 4 + 2 ^ (2 * k + 2) * (R : ℝ) := by
    exact_mod_cast hup
  rw [hc]
  exact ⟨one_div_le_one_div_of_le (by positivity) hlowR,
    one_div_le_one_div_of_le (by positivity) hupR⟩

end B0133
