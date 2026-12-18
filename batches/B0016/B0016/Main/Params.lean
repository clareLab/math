module

public import B0016.QueryFormula.Count
public import B0016.Defs.Reduction
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0016

open Filter Topology

theorem le_sOf (s₀ n m : ℕ) : s₀ ≤ sOf s₀ n m := le_max_left _ _

theorem le_two_pow_sOf (s₀ n m : ℕ) : n + m + 2 ≤ 2 ^ sOf s₀ n m :=
  le_trans (Nat.le_pow_clog one_lt_two _) (Nat.pow_le_pow_right two_pos (le_max_right _ _))

theorem qfVars_le_sq (s n m : ℕ) (h : n + m + 2 ≤ 2 ^ s) :
    qfVars s n m ≤ 2 ^ (3 * s) + 64 * 2 ^ (2 * s) * (s + 1) ^ 2 := by
  have h1 := qfVars_le s n m
  have hX : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h4 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have hn : n * s ≤ 2 ^ s * s := Nat.mul_le_mul_right s (by omega)
  have hm : m + n + 1 ≤ 2 ^ s := by omega
  have ha : n * s + m + n + 1 ≤ 2 ^ s * (s + 1) := by
    have : 2 ^ s * (s + 1) = 2 ^ s * s + 2 ^ s := by ring
    omega
  have hb : 2 ^ s * (s + 1) ≤ 2 ^ (2 * s) * (s + 1) ^ 2 := by
    rw [h4]
    apply Nat.mul_le_mul
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · nlinarith
  have hc : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hd : 2 ^ (2 * s) * s ^ 2 ≤ 2 ^ (2 * s) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ hc
  calc qfVars s n m ≤ 2 ^ (3 * s) + 32 * 2 ^ (2 * s) * s ^ 2 + 32 * (n * s + m + n + 1) := h1
    _ ≤ 2 ^ (3 * s) + 32 * (2 ^ (2 * s) * (s + 1) ^ 2) + 32 * (2 ^ (2 * s) * (s + 1) ^ 2) := by
      rw [mul_assoc 32]
      omega
    _ = 2 ^ (3 * s) + 64 * 2 ^ (2 * s) * (s + 1) ^ 2 := by ring

theorem queryFormula_thresholds (c : ℝ) (hc : √(Real.log 2) < c) (N₀ : ℕ) :
    ∃ s₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ s n m : ℕ, s₀ ≤ s → n + m + 2 ≤ 2 ^ s →
      N₀ ≤ qfVars s n m ∧
      (∀ β : ℝ, 1 / 2 + c / √(qfVars s n m : ℝ) ≤ β →
        (1 + η) * (qfVars s n m : ℝ) ≤
          (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (β - 1 / 2) ^ 2) ∧
      (∀ U : ℝ, (1 + η) * (qfVars s n m : ℝ) ≤ U →
        (n : ℝ) * (8 / ((η / (1 + η)) ^ 2 * U)) ≤ 1 / 1000) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 < c := lt_of_le_of_lt (Real.sqrt_nonneg _) hc
  have hcc : Real.log 2 < c ^ 2 := by
    have := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hL.le] at this
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = c ^ 2 / Real.log 2 := ⟨_, rfl⟩
  have ha : 1 < a := by
    rw [ha_def, lt_div_iff₀ hL]
    linarith
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = (a - 1) / 4 := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hη_def]
    linarith
  have hκ : 0 < η / (1 + η) := div_pos hη (by linarith)
  have T1 : Tendsto (fun s : ℕ => (1 + η) * (1 + 256 * ((s : ℝ) ^ 2 / (2 : ℝ) ^ s)) ^ 2) atTop
      (𝓝 ((1 + η) * (1 + 256 * 0) ^ 2)) :=
    (((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).const_mul 256).const_add 1
      |>.pow 2).const_mul (1 + η)
  have T2 : Tendsto (fun s : ℕ => a * (1 - 2 * (1 / 64 : ℝ) ^ s)) atTop
      (𝓝 (a * (1 - 2 * 0))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2).const_sub
      1).const_mul a
  have hlt : (1 + η) * (1 + 256 * 0) ^ 2 < a * (1 - 2 * 0) := by
    simp only [mul_zero, add_zero, sub_zero, one_pow, mul_one]
    rw [hη_def]
    linarith
  have E2 := T1.eventually_lt T2 hlt
  have E3 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually_ge_atTop
    (8000 / (η / (1 + η)) ^ 2)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop N₀).and (E2.and E3)))
  refine ⟨s₀, η, hη, fun s n m hs hnm => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hs₀ s hs
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ s := ⟨_, rfl⟩
  rw [← hX] at h2
  have hX0 : 0 < X := by
    rw [hX]
    positivity
  have hX2 : X ^ 2 = (4 : ℝ) ^ s := by
    rw [hX, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hX3 : (2 : ℝ) ^ (3 * s) = X ^ 3 := by rw [hX, ← pow_mul, mul_comm]
  have hX2' : (2 : ℝ) ^ (2 * s) = X ^ 2 := by rw [hX, ← pow_mul, mul_comm]
  have hX6 : X ^ 6 = (64 : ℝ) ^ s := by
    rw [hX, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h64 : (1 / 64 : ℝ) ^ s * X ^ 6 = 1 := by
    rw [hX6, ← mul_pow]
    norm_num
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h0
  have hNlo : X ^ 3 ≤ (qfVars s n m : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 (qfVars_ge s n m)
    push_cast at this
    rwa [hX3] at this
  have hNhi : (qfVars s n m : ℝ) ≤ X ^ 3 + 64 * X ^ 2 * ((s : ℝ) + 1) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 (qfVars_le_sq s n m hnm)
    push_cast at this
    rwa [hX3, hX2'] at this
  have hNB : (qfVars s n m : ℝ) ≤ X ^ 3 * (1 + 256 * ((s : ℝ) ^ 2 / X)) := by
    have hq : ((s : ℝ) + 1) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by nlinarith
    have hm : 64 * X ^ 2 * ((s : ℝ) + 1) ^ 2 ≤ 256 * X ^ 2 * (s : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 64 * X ^ 2)
      linarith
    have he : X ^ 3 * (1 + 256 * ((s : ℝ) ^ 2 / X)) = X ^ 3 + 256 * X ^ 2 * (s : ℝ) ^ 2 := by
      field_simp
    rw [he]
    linarith
  have hNpos : 0 < (qfVars s n m : ℝ) := lt_of_lt_of_le (by positivity) hNlo
  refine ⟨?_, ?_, ?_⟩
  · have e1 : s < 2 ^ s := Nat.lt_two_pow_self
    have e2 : 2 ^ s ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right two_pos (by omega)
    have e3 := qfVars_ge s n m
    omega
  · intro β hβ
    have hq : (((2 ^ deg s : ℕ) : ℝ) - 1) * 2 = X ^ 6 - 2 := by
      have hd : deg s + 1 = 6 * s := by
        unfold deg
        omega
      have : (2 : ℝ) ^ deg s * 2 = X ^ 6 := by
        rw [← pow_succ, hd, hX, ← pow_mul, mul_comm]
      push_cast
      linarith
    have hq1 : (1 : ℝ) ≤ ((2 ^ deg s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hk0 : 0 ≤ (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) :=
      mul_nonneg (by linarith) (div_nonneg (by norm_num) hL.le)
    have hD0 : 0 ≤ c / √(qfVars s n m : ℝ) := div_nonneg hc0.le (Real.sqrt_nonneg _)
    have hD : c ^ 2 / (qfVars s n m : ℝ) ≤ (β - 1 / 2) ^ 2 := by
      have := pow_le_pow_left₀ hD0 (by linarith : c / √(qfVars s n m : ℝ) ≤ β - 1 / 2) 2
      rwa [div_pow, Real.sq_sqrt hNpos.le] at this
    have key : (1 + η) * (qfVars s n m : ℝ) * (qfVars s n m : ℝ) ≤ a * (X ^ 6 - 2) := by
      have hB : (qfVars s n m : ℝ) ^ 2 ≤ (X ^ 3 * (1 + 256 * ((s : ℝ) ^ 2 / X))) ^ 2 :=
        pow_le_pow_left₀ hNpos.le hNB 2
      calc (1 + η) * (qfVars s n m : ℝ) * (qfVars s n m : ℝ)
          = (1 + η) * (qfVars s n m : ℝ) ^ 2 := by ring
        _ ≤ (1 + η) * (X ^ 3 * (1 + 256 * ((s : ℝ) ^ 2 / X))) ^ 2 :=
          mul_le_mul_of_nonneg_left hB (by linarith)
        _ = X ^ 6 * ((1 + η) * (1 + 256 * ((s : ℝ) ^ 2 / X)) ^ 2) := by ring
        _ ≤ X ^ 6 * (a * (1 - 2 * (1 / 64 : ℝ) ^ s)) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ = a * (X ^ 6 - 2) := by linear_combination (-2 * a) * h64
    calc (1 + η) * (qfVars s n m : ℝ) ≤ a * (X ^ 6 - 2) / (qfVars s n m : ℝ) := by
          rw [le_div_iff₀ hNpos]
          exact key
      _ = (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (c ^ 2 / (qfVars s n m : ℝ)) := by
          rw [show (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (c ^ 2 / (qfVars s n m : ℝ))
              = ((((2 ^ deg s : ℕ) : ℝ) - 1) * 2) * (c ^ 2 / Real.log 2) / (qfVars s n m : ℝ)
              by ring, hq, ← ha_def]
          ring
      _ ≤ (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (β - 1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hD hk0
  · intro U hU
    have hU1 : X ^ 3 ≤ U := by nlinarith
    have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
    have hn : (n : ℝ) ≤ X := by
      rw [hX]
      exact_mod_cast (by omega : n ≤ 2 ^ s)
    have h3' : 8000 ≤ (η / (1 + η)) ^ 2 * X ^ 2 := by
      rw [hX2]
      have := (div_le_iff₀ (pow_pos hκ 2)).1 h3
      linarith
    have hA : (η / (1 + η)) ^ 2 * X ^ 3 ≤ (η / (1 + η)) ^ 2 * U :=
      mul_le_mul_of_nonneg_left hU1 (by positivity)
    have hB : 8000 * X ≤ (η / (1 + η)) ^ 2 * X ^ 3 := by
      calc 8000 * X ≤ (η / (1 + η)) ^ 2 * X ^ 2 * X := mul_le_mul_of_nonneg_right h3' hX0.le
        _ = (η / (1 + η)) ^ 2 * X ^ 3 := by ring
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

theorem queryFormula_thresholds_sOf (c : ℝ) (hc : √(Real.log 2) < c) (N₀ : ℕ) :
    ∃ s₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ s₁ n m : ℕ, s₀ ≤ s₁ →
      N₀ ≤ qfVars (sOf s₁ n m) n m ∧
      (∀ β : ℝ, 1 / 2 + c / √(qfVars (sOf s₁ n m) n m : ℝ) ≤ β →
        (1 + η) * (qfVars (sOf s₁ n m) n m : ℝ) ≤
          (((2 ^ deg (sOf s₁ n m) : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (β - 1 / 2) ^ 2) ∧
      (∀ U : ℝ, (1 + η) * (qfVars (sOf s₁ n m) n m : ℝ) ≤ U →
        (n : ℝ) * (8 / ((η / (1 + η)) ^ 2 * U)) ≤ 1 / 1000) := by
  obtain ⟨s₀, η, hη, h⟩ := queryFormula_thresholds c hc N₀
  exact ⟨s₀, η, hη, fun s₁ n m hs =>
    h _ n m (le_trans hs (le_sOf s₁ n m)) (le_two_pow_sOf s₁ n m)⟩

end B0016
