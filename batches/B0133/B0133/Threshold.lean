module

public import B0133.ParameterCount
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0133

open Finset

theorem threshold_condition (p k : ℕ) [hp : Fact p.Prime] (hk : 2 ≤ k) (C : ℝ) (γ : ℕ)
    (hγ : (1 + 2 * C) ^ 2 ≤ 2 ^ γ) (M : ℕ) {η : ℝ} (hη : 0 < η) (n : ℕ)
    (hn : ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ : ℕ) : ℝ) *
      (((M : ℝ) + 1) ^ (k - 1) + max 0 (Real.log (1 / η))) ≤ n) :
    8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
      (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤ η * (p : ℝ) ^ n := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = cubeParameterExponent k M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = M + 2 * k + 4 := ⟨_, rfl⟩
  rw [← hD, ← hr]
  obtain ⟨u, hu⟩ : ∃ u, u = max 0 (Real.log (1 / η)) := ⟨_, rfl⟩
  rw [← hu] at hn
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact le_max_left _ _
  have hlu : Real.log (1 / η) ≤ u := by
    rw [hu]
    exact le_max_right _ _
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2' : 0 < Real.log 2 := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = ⌈u / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hl1 : (l : ℝ) ≤ 2 * u + 1 := by
    have h1 : (l : ℝ) < u / Real.log 2 + 1 := by
      rw [hl]
      exact Nat.ceil_lt_add_one (div_nonneg hu0 hlog2'.le)
    have h2 : u / Real.log 2 ≤ 2 * u := by
      rw [div_le_iff₀ hlog2']
      nlinarith
    linarith
  have hηl : 1 ≤ η * (p : ℝ) ^ l := by
    have h1 : u ≤ l * Real.log 2 := by
      have := Nat.le_ceil (u / Real.log 2)
      rw [← hl, div_le_iff₀ hlog2'] at this
      exact this
    have h2 : Real.log (1 / η) ≤ Real.log ((2 : ℝ) ^ l) := by
      rw [Real.log_pow]
      exact hlu.trans h1
    have h3 : 1 / η ≤ (2 : ℝ) ^ l := (Real.log_le_log_iff (by positivity) (by positivity)).1 h2
    have h4 : (2 : ℝ) ^ l ≤ (p : ℝ) ^ l := pow_le_pow_left₀ (by norm_num) hp2 l
    have h5 : η * (1 / η) = 1 := by field_simp
    calc (1 : ℝ) = η * (1 / η) := h5.symm
      _ ≤ η * (p : ℝ) ^ l := mul_le_mul_of_nonneg_left (h3.trans h4) hη.le
  have hM : ((M : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * M) := by
    have h1 : (M : ℝ) + 1 ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M))
    calc ((M : ℝ) + 1) ^ 2 ≤ (2 ^ M) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 2 ^ (2 * M) := by rw [← pow_mul, mul_comm]
  have hrr : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hX : 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * (r : ℝ) ≤
      (p : ℝ) ^ (3 + γ + 2 * M + r) := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    calc 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * (r : ℝ)
        ≤ 2 ^ 3 * 2 ^ γ * 2 ^ (2 * M) * 2 ^ r := by
          rw [h8]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hγ (by positivity)) hM
            (by positivity) (by positivity)) hrr (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 + γ + 2 * M + r) := by rw [pow_add, pow_add, pow_add]
      _ ≤ (p : ℝ) ^ (3 + γ + 2 * M + r) := pow_le_pow_left₀ (by norm_num) hp2 _
  have hDle : (D : ℝ) ≤ (k : ℝ) ^ 2 * (2 * (k : ℝ) + 4) ^ k * ((M : ℝ) + 1) ^ (k - 1) := by
    have := cubeParameterExponent_le k M (by omega)
    rw [← hD] at this
    exact_mod_cast this
  have hMk : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ (k - 1) := by
    calc (M : ℝ) + 1 = ((M : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((M : ℝ) + 1) ^ (k - 1) :=
        pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (by omega)
  have f1 : (4 * (k : ℝ) + 14 + γ) * ((M : ℝ) + 1) ≤
      (4 * (k : ℝ) + 14 + γ) * ((M : ℝ) + 1) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left hMk (by positivity)
  have f2 : 0 ≤ (4 * (k : ℝ) + 10 + γ) * M := by positivity
  have f3 : 2 * u ≤ (5 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + 4) ^ k + 4 * k + 14 + γ) * u := by
    refine mul_le_mul_of_nonneg_right ?_ hu0
    have : 0 ≤ 5 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + 4) ^ k := by positivity
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
    linarith
  have hsum : ((3 + γ + 2 * M + r + (r + 5 * D) + l : ℕ) : ℝ) ≤ n := by
    refine le_trans ?_ hn
    rw [hr]
    push_cast
    linarith
  have hfinal : (p : ℝ) ^ (3 + γ + 2 * M + r) * (p : ℝ) ^ (r + 5 * D) ≤ η * (p : ℝ) ^ n := by
    rw [← pow_add]
    calc (p : ℝ) ^ (3 + γ + 2 * M + r + (r + 5 * D))
        = (p : ℝ) ^ (3 + γ + 2 * M + r + (r + 5 * D)) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ (3 + γ + 2 * M + r + (r + 5 * D)) * (η * (p : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_left hηl (by positivity)
      _ = η * (p : ℝ) ^ (3 + γ + 2 * M + r + (r + 5 * D) + l) := by rw [pow_add]; ring
      _ ≤ η * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hp1 (by exact_mod_cast hsum)) hη.le
  calc 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * (r : ℝ) * (p : ℝ) ^ (r + 5 * D)
      ≤ (p : ℝ) ^ (3 + γ + 2 * M + r) * (p : ℝ) ^ (r + 5 * D) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ ≤ η * (p : ℝ) ^ n := hfinal

end B0133
