module

public import B0118.Sparsification.Step
public import B0118.Sparsification.Hamiltonian
public import B0118.SwapEnergy.TriangleInequality

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem sum_mul_swapEnergy_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (ψ : (Fin n → Fin p) → ℂ) : 0 ≤ ∑ i, ∑ j, w i j * swapEnergy p ψ i j :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw.2.2 i j) (swapEnergy_nonneg ψ i j)

theorem le_div_sqrt_of_sq_mul_le {η m c : ℝ} (hη : 0 ≤ η) (hm : 0 < m)
    (h : η ^ 2 * m ≤ c ^ 2) (hc : 0 ≤ c) : η ≤ c / Real.sqrt m := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm)]
  have e : η * Real.sqrt m = Real.sqrt (η ^ 2 * m) := by
    rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
  rw [e]
  calc Real.sqrt (η ^ 2 * m) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

theorem div_sqrt_le_div_sqrt {m m' : ℝ} (hm' : 0 < m') (h : 32 * m' ≤ 23 * m) :
    9 / Real.sqrt m ≤ 8 / Real.sqrt m' := by
  have hm : 0 < m := by linarith
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hm) (Real.sqrt_pos.2 hm')]
  have e9 : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have e8 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [← e9, ← e8, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem interchangeEnergy_sub_smul (a : ℝ) (v w : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin p) → ℂ) :
    interchangeEnergy p (v - a • w) ψ = interchangeEnergy p v ψ - a * interchangeEnergy p w ψ := by
  simp only [interchangeEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp

theorem exists_iterated_sparsification (hn : 2 ≤ n) {M : ℝ} (hM : 64 * (n : ℝ) ≤ M) (m : ℕ) :
    ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → supportSize w = m →
      ∃ (w' : Matrix (Fin n) (Fin n) ℝ) (s : ℝ), IsWeight w' ∧
        (∀ i j, w i j = 0 → w' i j = 0) ∧ (supportSize w' : ℝ) ≤ M ∧ 0 ≤ s ∧
        (M ≤ m → s ≤ 2400 * Real.sqrt n * (9 / Real.sqrt M - 8 / Real.sqrt m)) ∧
        ((m : ℝ) < M → s = 0) ∧
        ∀ p, 2 ≤ p → ∀ ψ : (Fin n → Fin p) → ℂ, (2920 * p + 1) * s ≤ 1 / 2 →
          (1 - (2920 * p + 1) * s) * ∑ i, ∑ j, w i j * swapEnergy p ψ i j ≤
              ∑ i, ∑ j, w' i j * swapEnergy p ψ i j ∧
            ∑ i, ∑ j, w' i j * swapEnergy p ψ i j ≤
              (1 + 2 * ((2920 * p + 1) * s)) * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
  refine Nat.strong_induction_on m ?_
  intro m ih w hw hm
  by_cases hlt : (m : ℝ) < M
  · refine ⟨w, 0, hw, fun i j h => h, by rw [hm]; exact hlt.le, le_rfl,
      fun h => absurd h (not_le.2 hlt), fun _ => rfl, fun p _ ψ _ => by simp⟩
  have hMm := not_lt.1 hlt
  have h64 : 64 * n ≤ supportSize w := by
    rw [hm]
    exact_mod_cast hM.trans hMm
  obtain ⟨w₁, η, hw₁, hsupp₁, hcard₁, hη, hηm, hE₁⟩ := exists_sparsification_step hn hw h64
  rw [hm] at hcard₁ hηm
  have hm0 : 0 < m := by omega
  have hlt₁ : supportSize w₁ < m := by omega
  obtain ⟨w', s', hw', hsupp', hcard', hs'0, hs'1, hs'2, hE'⟩ := ih _ hlt₁ w₁ hw₁ rfl
  have hq0 : 0 ≤ 2400 * Real.sqrt n := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hηq : η ≤ 2400 * Real.sqrt n / Real.sqrt m := by
    refine le_div_sqrt_of_sq_mul_le hη.le hmR ?_ hq0
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  refine ⟨w', η + s', hw', fun i j h => hsupp' i j (hsupp₁ i j h), hcard', by linarith,
    fun _ => ?_, fun h => absurd h hlt, ?_⟩
  · have hM0 : 0 < M := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    by_cases hlt' : (supportSize w₁ : ℝ) < M
    · rw [hs'2 hlt', add_zero]
      have hinv : 1 / Real.sqrt m ≤ 1 / Real.sqrt M :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 hM0) (Real.sqrt_le_sqrt hMm)
      have e : 2400 * Real.sqrt n * (9 / Real.sqrt M - 8 / Real.sqrt m) -
          2400 * Real.sqrt n / Real.sqrt m =
            9 * (2400 * Real.sqrt n) * (1 / Real.sqrt M - 1 / Real.sqrt m) := by ring
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hq0) (sub_nonneg.2 hinv)
      linarith
    · have hM1 := not_lt.1 hlt'
      have hb := hs'1 hM1
      have hc : (32 : ℝ) * supportSize w₁ ≤ 23 * m := by exact_mod_cast hcard₁
      have hdiv := div_sqrt_le_div_sqrt (lt_of_lt_of_le hM0 hM1) hc
      have h9 := mul_le_mul_of_nonneg_left hdiv hq0
      have e : 2400 * Real.sqrt n * (9 / Real.sqrt M - 8 / Real.sqrt m) =
          2400 * Real.sqrt n * (9 / Real.sqrt M - 8 / Real.sqrt (supportSize w₁)) +
            (2400 * Real.sqrt n * (8 / Real.sqrt (supportSize w₁)) -
              2400 * Real.sqrt n * (9 / Real.sqrt m)) + 2400 * Real.sqrt n / Real.sqrt m := by
        ring
      rw [e]
      linarith
  · intro p hp ψ hS
    have hc : (0 : ℝ) ≤ 2920 * p + 1 := by positivity
    have ha := mul_nonneg hc hη.le
    have hS0 := mul_nonneg hc hs'0
    rw [show (2920 * (p : ℝ) + 1) * (η + s') = (2920 * (p : ℝ) + 1) * η +
      (2920 * (p : ℝ) + 1) * s' by ring] at hS ⊢
    have hS2 : (2920 * (p : ℝ) + 1) * s' ≤ 1 / 2 := by linarith
    obtain ⟨hlow, hup⟩ := hE' p hp ψ hS2
    have hstep := abs_le.1 (hE₁ p hp ψ)
    have hE0 := sum_mul_swapEnergy_nonneg hw ψ
    generalize (2920 * (p : ℝ) + 1) * η = a at *
    generalize (2920 * (p : ℝ) + 1) * s' = S at *
    generalize ∑ i, ∑ j, w i j * swapEnergy p ψ i j = E at *
    generalize ∑ i, ∑ j, w₁ i j * swapEnergy p ψ i j = E₁ at *
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show E - a * E ≤ E₁ by linarith)
        (show 0 ≤ 1 - S by linarith), mul_nonneg (mul_nonneg ha hS0) hE0]
    · nlinarith [mul_le_mul_of_nonneg_left (show E₁ ≤ E + a * E by linarith)
        (show 0 ≤ 1 + 2 * S by linarith), mul_nonneg (mul_nonneg ha hE0)
          (show 0 ≤ 1 / 2 - S by linarith)]

theorem linear_size_sparsifier : Statements.LinearSizeSparsifier := by
  intro n P hn hP w hw ε hε0 hε1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set M : ℝ := 126187200 ^ 2 * P ^ 2 * n / ε ^ 2 with hMdef
  have hsqM : Real.sqrt M = 126187200 * P * Real.sqrt n / ε := by
    have e : M = (126187200 * P * Real.sqrt n / ε) ^ 2 := by
      rw [hMdef, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn0.le]
    rw [e, Real.sqrt_sq (by positivity)]
  have hM : 64 * (n : ℝ) ≤ M := by
    rw [hMdef, le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hP4 : (4 : ℝ) ≤ P ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hε2 (by positivity : (0 : ℝ) ≤ 64 * n),
      mul_le_mul_of_nonneg_right hP4 hn0.le]
  obtain ⟨w', s, hw', hsupp, hcard, hs0, hs1, hs2, hE⟩ :=
    exists_iterated_sparsification hn hM _ w hw rfl
  have hsb : s ≤ 21600 * Real.sqrt n / Real.sqrt M := by
    by_cases h : (supportSize w : ℝ) < M
    · rw [hs2 h]
      positivity
    · have hb := hs1 (not_lt.1 h)
      have h8 : 0 ≤ 2400 * Real.sqrt n * (8 / Real.sqrt (supportSize w)) := by positivity
      have e : 2400 * Real.sqrt n * (9 / Real.sqrt M - 8 / Real.sqrt (supportSize w)) =
          21600 * Real.sqrt n / Real.sqrt M -
            2400 * Real.sqrt n * (8 / Real.sqrt (supportSize w)) := by ring
      linarith
  refine ⟨w', hw', hsupp, hcard, fun p hp hpP => ?_⟩
  have hpP' : (p : ℝ) ≤ P := by exact_mod_cast hpP
  have hS : (2920 * (p : ℝ) + 1) * s ≤ ε / 2 := by
    have h1 : 2920 * (p : ℝ) + 1 ≤ 2921 * P := by linarith
    have h2 : 21600 * Real.sqrt n / Real.sqrt M = ε / (5842 * P) := by
      rw [hsqM]
      field_simp
      ring
    calc (2920 * (p : ℝ) + 1) * s ≤ 2921 * P * (ε / (5842 * P)) :=
          mul_le_mul h1 (hsb.trans h2.le) hs0 (by positivity)
      _ = ε / 2 := by
          field_simp
          ring
  have hS2 : (2920 * (p : ℝ) + 1) * s ≤ 1 / 2 := by linarith
  constructor
  · rw [quantumCutHamiltonian_sub_smul]
    refine posSemidef_quantumCutHamiltonian _ fun ψ => ?_
    rw [interchangeEnergy_sub_smul]
    have h1 := sum_sum_eq_two_mul_interchangeEnergy w hw.1 ψ
    have h2 := sum_sum_eq_two_mul_interchangeEnergy w' hw'.1 ψ
    have h0 := sum_mul_swapEnergy_nonneg hw ψ
    obtain ⟨hl, -⟩ := hE p hp ψ hS2
    rw [h1, h2] at hl
    rw [h1] at h0
    nlinarith [mul_le_mul_of_nonneg_right hS (show 0 ≤ interchangeEnergy p w ψ by linarith)]
  · rw [smul_quantumCutHamiltonian_sub]
    refine posSemidef_quantumCutHamiltonian _ fun ψ => ?_
    rw [interchangeEnergy_smul_sub]
    have h1 := sum_sum_eq_two_mul_interchangeEnergy w hw.1 ψ
    have h2 := sum_sum_eq_two_mul_interchangeEnergy w' hw'.1 ψ
    have h0 := sum_mul_swapEnergy_nonneg hw ψ
    obtain ⟨-, hu⟩ := hE p hp ψ hS2
    rw [h1, h2] at hu
    rw [h1] at h0
    nlinarith [mul_le_mul_of_nonneg_right hS (show 0 ≤ interchangeEnergy p w ψ by linarith)]

end

end B0118
