module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace B0101

open Finset Filter

theorem prod_le_one_of_le_one {s : Finset ℕ} {f : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod₀ h0 h1).trans_eq prod_const_one

theorem prod_le_prod_of_subset_of_le_one {s t : Finset ℕ} (h : s ⊆ t) {f : ℕ → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← prod_sdiff h]
  have hs : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => h0 i (h hi)
  have hr : ∏ i ∈ t \ s, f i ≤ 1 :=
    prod_le_one_of_le_one (fun i hi => h0 i (mem_sdiff.1 hi).1)
      (fun i hi => h1 i (mem_sdiff.1 hi).1)
  nlinarith

theorem prod_Icc_one_sub_four_div (B : ℕ) (hB : 4 ≤ B) :
    ∏ n ∈ Icc 5 B, (1 - 4 / (n : ℝ)) =
      24 / ((B : ℝ) * (B - 1) * (B - 2) * (B - 3)) := by
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ B hB ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have h1 : (4 : ℝ) ≤ B := by exact_mod_cast hB
    have h2 : (B : ℝ) - 3 ≠ 0 := by linarith
    have h3 : (B : ℝ) - 2 ≠ 0 := by linarith
    have h4 : (B : ℝ) - 1 ≠ 0 := by linarith
    have h5 : (B : ℝ) ≠ 0 := by linarith
    have h6 : (B : ℝ) + 1 ≠ 0 := by linarith
    have e1 : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := Nat.cast_succ B
    rw [e1]
    have e2 : (B : ℝ) + 1 - 1 = B := by ring
    have e3 : (B : ℝ) + 1 - 2 = B - 1 := by ring
    have e4 : (B : ℝ) + 1 - 3 = B - 2 := by ring
    rw [e2, e3, e4]
    have e5 : (1 - 4 / ((B : ℝ) + 1)) = ((B : ℝ) - 3) / ((B : ℝ) + 1) := by
      field_simp; ring
    rw [e5]
    field_simp

theorem prod_one_sub_div_ge {B : ℕ} (hB : 4 ≤ B) (T : Finset ℕ) (D : ℕ → Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ B ∧ #(D p) ≤ 4 ∧ (p = 2 → #(D p) ≤ 1) ∧ (p = 3 → #(D p) ≤ 2)) :
    4 / (B : ℝ) ^ 4 ≤ ∏ p ∈ T, (1 - (#(D p) : ℝ) / p) := by
  have hB' : (4 : ℝ) ≤ B := by exact_mod_cast hB
  rw [← prod_filter_mul_prod_filter_not T (fun p => p ≤ 3)]
  have hsmall : 1 / 6 ≤ ∏ p ∈ T with p ≤ 3, (1 - (#(D p) : ℝ) / p) := by
    let h : ℕ → ℝ := fun p => if p = 2 then 1 / 2 else 1 / 3
    have hsub : {p ∈ T | p ≤ 3} ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpT, hp3⟩ := mem_filter.1 hp
      have hpp := (hT p hpT).1
      have : 2 ≤ p := hpp.two_le
      rw [mem_insert, mem_singleton]
      omega
    have hge : ∀ p ∈ {p ∈ T | p ≤ 3}, h p ≤ 1 - (#(D p) : ℝ) / p := by
      intro p hp
      obtain ⟨hpT, hp3⟩ := mem_filter.1 hp
      obtain ⟨hpp, _, _, h2, h3⟩ := hT p hpT
      have hp23 := hsub hp
      rw [mem_insert, mem_singleton] at hp23
      rcases hp23 with rfl | rfl
      · simp only [h, ite_eq_left rfl]
        have : (#(D 2) : ℝ) ≤ 1 := by exact_mod_cast h2 rfl
        push_cast
        linarith
      · simp only [h, ite_eq_right (by norm_num : (3 : ℕ) ≠ 2)]
        have : (#(D 3) : ℝ) ≤ 2 := by exact_mod_cast h3 rfl
        push_cast
        linarith
    calc (1 : ℝ) / 6 = ∏ p ∈ ({2, 3} : Finset ℕ), h p := by
          rw [prod_pair (by norm_num)]
          simp only [h]
          norm_num
      _ ≤ ∏ p ∈ T with p ≤ 3, h p := by
          refine prod_le_prod_of_subset_of_le_one hsub (fun i hi => ?_) (fun i hi => ?_)
          · simp only [h]
            split_ifs <;> norm_num
          · simp only [h]
            split_ifs <;> norm_num
      _ ≤ ∏ p ∈ T with p ≤ 3, (1 - (#(D p) : ℝ) / p) :=
          prod_le_prod₀ (fun i hi => by
            simp only [h]
            split_ifs <;> norm_num) hge
  have hlarge : 24 / (B : ℝ) ^ 4 ≤ ∏ p ∈ T with ¬ p ≤ 3, (1 - (#(D p) : ℝ) / p) := by
    have hsub : {p ∈ T | ¬ p ≤ 3} ⊆ Icc 5 B := by
      intro p hp
      obtain ⟨hpT, hp3⟩ := mem_filter.1 hp
      obtain ⟨hpp, hpB, _⟩ := hT p hpT
      have hp4 : p ≠ 4 := by
        rintro rfl
        exact absurd hpp (by decide)
      rw [mem_Icc]
      omega
    have hge : ∀ p ∈ {p ∈ T | ¬ p ≤ 3}, 1 - 4 / (p : ℝ) ≤ 1 - (#(D p) : ℝ) / p := by
      intro p hp
      obtain ⟨hpT, _⟩ := mem_filter.1 hp
      obtain ⟨hpp, _, h4, _⟩ := hT p hpT
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have : (#(D p) : ℝ) ≤ 4 := by exact_mod_cast h4
      have : (#(D p) : ℝ) / p ≤ 4 / p := div_le_div_of_nonneg_right this hp0.le
      linarith
    have hIcc : ∀ n ∈ Icc 5 B, 0 ≤ 1 - 4 / (n : ℝ) ∧ 1 - 4 / (n : ℝ) ≤ 1 := by
      intro n hn
      have h5 : (5 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
      have hn0 : (0 : ℝ) < n := by linarith
      constructor
      · rw [sub_nonneg, div_le_one hn0]
        linarith
      · have : 0 ≤ 4 / (n : ℝ) := by positivity
        linarith
    have hden : (B : ℝ) * (B - 1) * (B - 2) * (B - 3) ≤ (B : ℝ) ^ 4 := by
      have h1 : (0 : ℝ) ≤ (B - 1) * (B - 2) * (B - 3) := by
        apply mul_nonneg
        apply mul_nonneg <;> linarith
        linarith
      have h2 : (B - 1) * (B - 2) * (B - 3) ≤ (B : ℝ) ^ 3 := by
        have a1 : (0 : ℝ) ≤ B - 1 := by linarith
        have a2 : (0 : ℝ) ≤ B - 2 := by linarith
        have a3 : (0 : ℝ) ≤ B - 3 := by linarith
        calc (B - 1) * (B - 2) * (B - 3) ≤ (B : ℝ) * B * B := by
              apply mul_le_mul (mul_le_mul (by linarith) (by linarith) a2 (by linarith))
                (by linarith) a3 (by positivity)
          _ = (B : ℝ) ^ 3 := by ring
      nlinarith
    have hdpos : (0 : ℝ) < (B : ℝ) * (B - 1) * (B - 2) * (B - 3) := by
      apply mul_pos
      apply mul_pos
      apply mul_pos <;> linarith
      linarith
      linarith
    calc 24 / (B : ℝ) ^ 4 ≤ 24 / ((B : ℝ) * (B - 1) * (B - 2) * (B - 3)) :=
          div_le_div_of_nonneg_left (by norm_num) hdpos hden
      _ = ∏ n ∈ Icc 5 B, (1 - 4 / (n : ℝ)) := (prod_Icc_one_sub_four_div B hB).symm
      _ ≤ ∏ p ∈ T with ¬ p ≤ 3, (1 - 4 / (p : ℝ)) :=
          prod_le_prod_of_subset_of_le_one hsub (fun i hi => (hIcc i hi).1)
            (fun i hi => (hIcc i hi).2)
      _ ≤ ∏ p ∈ T with ¬ p ≤ 3, (1 - (#(D p) : ℝ) / p) :=
          prod_le_prod₀ (fun i hi => (hIcc i (hsub hi)).1) hge
  have hB4 : (0 : ℝ) < (B : ℝ) ^ 4 := by positivity
  calc 4 / (B : ℝ) ^ 4 = 1 / 6 * (24 / (B : ℝ) ^ 4) := by ring
    _ ≤ (∏ p ∈ T with p ≤ 3, (1 - (#(D p) : ℝ) / p)) *
        ∏ p ∈ T with ¬ p ≤ 3, (1 - (#(D p) : ℝ) / p) :=
        mul_le_mul hsmall hlarge (by positivity) (by linarith)

theorem eventually_mul_pow_le_two_pow (c : ℝ) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ^ m ≤ 2 ^ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt m (one_lt_two : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  have hpos : (0 : ℝ) < 1 / (2 * (|c| + 1)) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos)] with k hk
  simp only [Function.comp] at hk
  push_cast at hk
  rw [div_lt_iff₀ (by positivity)] at hk
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [h2] at hk
  have h1 : c * ((k : ℝ) + 1) ^ m ≤ |c| * ((k : ℝ) + 1) ^ m :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h3 : |c| * ((k : ℝ) + 1) ^ m ≤ |c| * (1 / (2 * (|c| + 1)) * (2 * 2 ^ k)) :=
    mul_le_mul_of_nonneg_left hk.le (abs_nonneg c)
  have h4 : |c| * (1 / (2 * (|c| + 1)) * (2 * 2 ^ k)) = |c| / (|c| + 1) * 2 ^ k := by
    field_simp
  have h5 : |c| / (|c| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h6 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

theorem tendsto_nat_log_two_atTop : Tendsto (fun B : ℕ => Nat.log 2 B) atTop atTop :=
  tendsto_atTop_atTop.2 fun M => ⟨2 ^ M, fun B hB => Nat.le_log_of_pow_le (by norm_num) hB⟩

end B0101
