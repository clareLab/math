module

public import SelbergDefinitions.Interpolation.Operators
public import SelbergOrthogonality.Interpolation.Pieces
public import SelbergOrthogonality.Interpolation.Moments
public import SelbergOrthogonality.Interpolation.Kappa
public import SelbergOrthogonality.Recovery.Kernel
public import SelbergOrthogonality.Interpolation.TwSigns
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import PrimeNumberTheoremAnd.BrunTitchmarsh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Finset Real Filter

namespace Selberg.Interpolation

theorem card_primesIn_le_primesBetween {X H : ℝ} (_hX : 0 ≤ X) (_hH : 0 ≤ H) :
    (primesIn X H).card ≤ BrunTitchmarsh.primesBetween X (X + H) := by
  unfold primesIn BrunTitchmarsh.primesBetween
  refine card_le_card fun n hn => ?_
  simp only [mem_filter, mem_Ico, mem_Icc] at hn ⊢
  refine ⟨⟨hn.1.1, ?_⟩, hn.2⟩
  have h1 : (n : ℝ) < X + H := Nat.lt_ceil.mp hn.1.2
  exact Nat.le_floor h1.le

theorem bt_bound : ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → X ^ (1 / 4 : ℝ) ≤ H →
    ((primesIn X H).card : ℝ) ≤ 17 * H / Real.log X := by
  have ev1 := (isLittleO_log_rpow_atTop (r := 1 / 32) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (ev1.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨max X₀ 3, lt_max_of_lt_right (by norm_num), fun X H hX hH => ?_⟩
  obtain ⟨e1, e2⟩ := hX₀ X ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) e2
  have hlog0 : 0 < Real.log X := by linarith
  have hp32 : 0 < X ^ (1 / 32 : ℝ) := rpow_pos_of_pos hX0 _
  have hlc : Real.log X ≤ 1 / 4 * X ^ (1 / 32 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog0, abs_of_pos hp32] at e1
    exact e1
  have hH0 : 0 < H := (rpow_pos_of_pos hX0 _).trans_le hH
  set z := X ^ (1 / 8 : ℝ) with hz
  have hz1 : 1 < z := one_lt_rpow (by linarith) (by norm_num)
  have hlogz : Real.log z = Real.log X / 8 := by
    rw [hz, Real.log_rpow hX0]; ring
  have hbt := BrunTitchmarsh.primesBetween_le X H z hX0 hH0 hz1
  have hc := card_primesIn_le_primesBetween hX0.le hH0.le
  have hc' : ((primesIn X H).card : ℝ) ≤ BrunTitchmarsh.primesBetween X (X + H) := by exact_mod_cast hc
  rw [hlogz] at hbt
  have h1 : 2 * H / (Real.log X / 8) = 16 * H / Real.log X := by field_simp; ring
  rw [h1] at hbt
  have h2 : 6 * z * (1 + Real.log X / 8) ^ 3 ≤ H / Real.log X := by
    rw [le_div_iff₀ hlog0]
    have hA : 1 + Real.log X / 8 ≤ 2 * Real.log X := by linarith
    have hB : (1 + Real.log X / 8) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hA 3
    have hL4 : Real.log X ^ 4 ≤ (1 / 4) ^ 4 * X ^ (1 / 8 : ℝ) := by
      have := pow_le_pow_left₀ hlog0.le hlc 4
      rw [mul_pow, ← rpow_natCast (X ^ (1 / 32 : ℝ)), ← rpow_mul hX0.le] at this
      norm_num at this ⊢
      linarith
    have hzz : z * z = X ^ (1 / 4 : ℝ) := by
      rw [hz, ← rpow_add hX0]; norm_num
    calc 6 * z * (1 + Real.log X / 8) ^ 3 * Real.log X ≤ 6 * z * (2 * Real.log X) ^ 3 * Real.log X := by
          gcongr
      _ = 48 * z * Real.log X ^ 4 := by ring
      _ ≤ 48 * z * ((1 / 4) ^ 4 * X ^ (1 / 8 : ℝ)) := by gcongr
      _ = 48 / 256 * (z * z) := by rw [hz]; ring
      _ ≤ H := by rw [hzz]; nlinarith
  calc ((primesIn X H).card : ℝ) ≤ 16 * H / Real.log X + 6 * z * (1 + Real.log X / 8) ^ 3 := hc'.trans hbt
    _ ≤ 16 * H / Real.log X + H / Real.log X := by linarith
    _ = 17 * H / Real.log X := by ring

theorem len_ge_rpow {P : ℝ} (hP : 1 ≤ P) (i : ℕ) :
    P ^ (1 - mainLevels.u i) ≤ mainLevels.len P i := by
  have hP0 : 0 < P := by linarith
  have h := mainLevels.rpow_expo_le hP i
  unfold Levels.len
  rw [rpow_sub hP0, rpow_one]
  exact div_le_div_of_nonneg_left hP0.le (by positivity) h

theorem u_le (i : ℕ) (hi : i ≤ 7) : mainLevels.u i ≤ 7 / 10 := by
  show 49 / 100 + 3 / 100 * (i : ℝ) ≤ 7 / 10
  have : (i : ℝ) ≤ 7 := by exact_mod_cast hi
  linarith

theorem quarter_le {P X : ℝ} (hP : 32 ≤ P) (hX : X ≤ 2 * P) (hX0 : 0 ≤ X) :
    X ^ (1 / 4 : ℝ) ≤ P ^ (3 / 10 : ℝ) := by
  have hP0 : 0 < P := by linarith
  calc X ^ (1 / 4 : ℝ) ≤ (2 * P) ^ (1 / 4 : ℝ) := rpow_le_rpow hX0 hX (by norm_num)
    _ = 2 ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := mul_rpow (by norm_num) hP0.le
    _ ≤ P ^ (1 / 20 : ℝ) * P ^ (1 / 4 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (1 / 4 : ℝ) = (32 : ℝ) ^ (1 / 20 : ℝ) := by
              rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
          _ ≤ P ^ (1 / 20 : ℝ) := rpow_le_rpow (by norm_num) hP (by norm_num)
    _ = P ^ (3 / 10 : ℝ) := by rw [← rpow_add hP0]; norm_num

def gramK : ℝ := 9 * 17 / (1 / 25) ^ 2

theorem piece_gram : ∃ P₀ : ℝ, 1 < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ i j, i ≤ 7 → j < mainLevels.count P i →
    mainLevels.Admissible P i j →
    IsUnit (gram 2 (mainLevels.left P i j) (mainLevels.len P i)).det ∧
      (∀ r r', |(gram 2 (mainLevels.left P i j) (mainLevels.len P i))⁻¹ r r'| ≤ gramK) ∧
      ((primesIn (mainLevels.left P i j) (mainLevels.len P i)).card : ℝ) ≤
        17 * mainLevels.len P i / Real.log (mainLevels.left P i j) := by
  obtain ⟨X₀, hX₀1, hbt⟩ := bt_bound
  refine ⟨max X₀ 32, lt_max_of_lt_right (by norm_num), fun P hP i j hi hj hadm => ?_⟩
  have hP32 : 32 ≤ P := (le_max_right _ _).trans hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  set X := mainLevels.left P i j with hXdef
  set H := mainLevels.len P i with hHdef
  have hH0 : 0 < H := mainLevels.len_pos hP0 i
  have hXP : P ≤ X := mainLevels.left_ge hP0 i j
  have hXH : X + H ≤ 2 * P := mainLevels.right_le hP0 hj
  have hX1 : 1 < X := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogPX : Real.log P ≤ Real.log X := Real.log_le_log hP0 hXP
  have hHq : X ^ (1 / 4 : ℝ) ≤ H := by
    refine (quarter_le hP32 (by linarith) (by linarith)).trans ?_
    refine le_trans ?_ (len_ge_rpow hP1 i)
    exact rpow_le_rpow_of_exponent_le hP1 (by linarith [u_le i hi])
  have hcard := hbt X H ((le_max_left _ _).trans (hP.trans hXP)) hHq
  have hk : ((mainLevels.k : ℕ) : ℝ) = 2 := rfl
  have hthird : ∀ r : ℕ, mainLevels.third P i j r = X + r * H / 2 + H / 6 := by
    intro r
    unfold Levels.third
    rw [hk]; ring
  have hlenk : H / (3 * ((mainLevels.k : ℕ) : ℝ)) = H / 6 := by rw [hk]; ring
  let A (r : ℕ) : Finset ℕ :=
    (Ico ⌈X + r * H / 2 + H / 6⌉₊ ⌈X + r * H / 2 + H / 6 + H / 6⌉₊).filter Nat.Prime
  have hAsub : ∀ r : ℕ, r ≤ 1 → A r ⊆ primesIn X H := by
    intro r hr p hp
    have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    simp only [A, mem_filter, mem_Ico] at hp
    unfold primesIn
    simp only [mem_filter, mem_Ico]
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨⟨(Nat.ceil_mono (by nlinarith)).trans hp.1.1, hp.1.2.trans_le (Nat.ceil_mono ?_)⟩, hp.2⟩
    nlinarith
  have hAmem : ∀ r : ℕ, ∀ p ∈ A r, X + r * H / 2 + H / 6 ≤ p ∧ (p : ℝ) < X + r * H / 2 + H / 3 := by
    intro r p hp
    simp only [A, mem_filter, mem_Ico] at hp
    refine ⟨Nat.ceil_le.mp hp.1.1, ?_⟩
    have := Nat.lt_ceil.mp hp.1.2
    linarith
  have hAcard : ∀ r : ℕ, r < 2 → (1 / 25 : ℝ) * H / Real.log X ≤ (A r).card := by
    intro r hr
    have h := hadm r hr
    rw [hthird r, hlenk] at h
    have h' : (1 / 25 : ℝ) * H / Real.log X ≤ (1 / 25 : ℝ) * H / Real.log P :=
      div_le_div_of_nonneg_left (by positivity) hlogP hlogPX
    exact h'.trans h
  have hsep : ∀ p ∈ A 0, ∀ q ∈ A 1, coord X H p + 1 / 3 ≤ coord X H q := by
    intro p hp q hq
    have h1 := hAmem 0 p hp
    have h2 := hAmem 1 q hq
    push_cast at h1 h2
    unfold coord
    rw [div_add' _ _ _ hH0.ne', div_le_div_iff_of_pos_right hH0]
    linarith
  obtain ⟨hdet, hinv⟩ := gram_two_inv_le (B := 17) (c := 1 / 25) hX1 hH0 (by norm_num)
    (by rw [mul_div_assoc] at hcard ⊢; exact hcard) (hAsub 0 (by norm_num)) (hAsub 1 le_rfl) hsep
    (hAcard 0 (by norm_num)) (hAcard 1 (by norm_num))
  exact ⟨hdet, hinv, hcard⟩

theorem dinfty {X H G x : ℝ} (hX : 1 < X) (hH : 0 < H) (hG : 0 ≤ G)
    (hinv : ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn X H).card : ℝ) ≤ 17 * H / Real.log X) (g : ℕ → ℂ)
    (hg : ∀ p ∈ primesIn X H, ‖g p‖ ≤ G) (h₀ : X ≤ x) (h₁ : x < X + H) :
    ‖recover 2 X H (moment 2 X H g) x‖ ≤ 68 * gramK * G := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hz : ∀ r, ‖moment 2 X H g r‖ ≤ 17 * H / Real.log X * G := fun r =>
    (moment_norm_le 2 (by linarith) hH g hg r).trans (mul_le_mul_of_nonneg_right hcard hG)
  refine (recover_norm_le 2 hX hH hK hinv _ hz h₀ h₁).trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

end Selberg.Interpolation
