module

public import B0150.Fourier.PoissonKernel
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0150

open Finset

theorem exp_mul_sum_floor_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    Real.exp (δ * ∑ i, (⌊Real.log (s i) / δ⌋ : ℝ)) ≤ ∏ i, s i ∧
      ∏ i, s i - Real.exp (δ * ∑ i, (⌊Real.log (s i) / δ⌋ : ℝ)) ≤ n * δ * ∏ i, s i := by
  set g : Fin n → ℝ := fun i => Real.log (s i) - δ * ⌊Real.log (s i) / δ⌋ with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    have := Int.floor_le (Real.log (s i) / δ)
    rw [le_div_iff₀ hδ] at this
    simp only [hg]
    linarith
  have hg1 : ∀ i, g i ≤ δ := fun i => by
    have := Int.lt_floor_add_one (Real.log (s i) / δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [hg]
    linarith
  have hP : ∏ i, s i = Real.exp (∑ i, Real.log (s i)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (hs i)).symm
  have hE : Real.exp (δ * ∑ i, (⌊Real.log (s i) / δ⌋ : ℝ)) =
      (∏ i, s i) * Real.exp (-∑ i, g i) := by
    rw [hP, ← Real.exp_add]
    congr 1
    simp only [hg, sum_sub_distrib, mul_sum]
    ring
  have hG0 : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => hg0 i
  have hG1 : ∑ i, g i ≤ n * δ := by
    calc ∑ i, g i ≤ ∑ _i : Fin n, δ := sum_le_sum fun i _ => hg1 i
      _ = n * δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP0 : 0 ≤ ∏ i, s i := prod_nonneg fun i _ => (hs i).le
  rw [hE]
  constructor
  · calc (∏ i, s i) * Real.exp (-∑ i, g i) ≤ (∏ i, s i) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hP0
      _ = ∏ i, s i := mul_one _
  · have h := Real.add_one_le_exp (-∑ i, g i)
    nlinarith [mul_le_mul_of_nonneg_left h hP0, mul_le_mul_of_nonneg_left hG1 hP0]

theorem exists_diagonal_truncation {n q : ℕ} (hn : 0 < n) {s : Fin n → Fin q → ℝ}
    (hs : ∀ i k, 0 ≤ s i k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {η : ℝ} (hη : 0 < η)
    (T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∃ (N : ℕ) (w : Fin N → ℝ) (z : Fin N → Fin n → Fin q → ℂ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j i k, ‖z j i k‖ = 1) ∧
        ∀ k : Fin n → Fin q, ‖((∏ i, s i (k i) : ℝ) : ℂ) -
          (Real.exp T : ℂ) * ∑ j, (w j : ℂ) * ∏ i, z j i (k i)‖ ≤
            n * δ * ∏ i, s i (k i) + 2 * η + 2 * Real.exp (-T₀) * (∏ i, s i (k i)) ^ 2 := by
  classical
  set i₀ : Fin n := ⟨0, hn⟩
  set m₀ : Fin n → Fin q → ℤ := fun i k => ⌊Real.log (s i k) / δ⌋ with hm₀
  set A : ℤ := ∑ i, ∑ k, |m₀ i k| with hA
  set mT : ℤ := ⌈T₀ / δ⌉ with hmT
  set T : ℝ := δ * mT with hT
  set C : ℤ := ⌈|Real.log η| / δ⌉ with hC
  set B : ℤ := A + |mT| + C with hB
  set m : Fin n → Fin q → ℤ := fun i k => if 0 < s i k then m₀ i k else -B with hm
  set M : (Fin n → Fin q) → ℤ := fun k => ∑ i, m i (k i) with hM
  set u : (Fin n → Fin q) → ℤ := fun k => M k - mT with hu
  set m' : Fin n → Fin q → ℤ := fun i k => m i k - if i = i₀ then mT else 0 with hm'
  have hsum' : ∀ k, ∑ i, m' i (k i) = u k := fun k => by
    simp only [hm', hu, hM, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  set c : ℕ := ⌈(T + |Real.log η|) / δ⌉₊ with hc
  set N : ℕ := 2 * (univ.sup fun k => (u k).natAbs) + 2 * c + 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hsup : ∀ k, (u k).natAbs ≤ univ.sup fun k => (u k).natAbs := fun k =>
    le_sup (f := fun k => (u k).natAbs) (mem_univ k)
  have huN : ∀ k, 2 * (u k).natAbs ≤ N := fun k => by
    have := hsup k
    omega
  have hNa : ∀ k, c ≤ N - (u k).natAbs := fun k => by
    have := hsup k
    omega
  set r : ℝ := Real.exp (-δ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrpow : ∀ b : ℕ, r ^ b = Real.exp (-(δ * b)) := fun b => by
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => sum_nonneg fun k _ => abs_nonneg _
  have hC0 : 0 ≤ C := Int.ceil_nonneg (div_nonneg (abs_nonneg _) hδ0.le)
  have hmle : ∀ i k, m i k ≤ |m₀ i k| := fun i k => by
    simp only [hm]
    split_ifs
    · exact le_abs_self _
    · linarith [abs_nonneg (m₀ i k), abs_nonneg mT]
  have hMbad : ∀ k, (∃ i, ¬ 0 < s i (k i)) → M k ≤ -B + A := fun k ⟨i₁, hi₁⟩ => by
    have e := add_sum_erase univ (fun i => m i (k i)) (mem_univ i₁)
    have h1 : m i₁ (k i₁) = -B := by simp only [hm, hi₁, ↓reduceIte]
    have h2 : ∑ i ∈ univ.erase i₁, m i (k i) ≤ ∑ i, |m₀ i (k i)| :=
      (sum_le_sum fun i _ => hmle i (k i)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => abs_nonneg _)
    have h3 : ∑ i, |m₀ i (k i)| ≤ A :=
      sum_le_sum fun i _ => single_le_sum (f := fun k => |m₀ i k|) (fun k _ => abs_nonneg _)
        (mem_univ (k i))
    simp only [hM]
    rw [← e, h1]
    linarith
  have hTge : T₀ ≤ T := by
    have := Int.le_ceil (T₀ / δ)
    rw [← hmT, div_le_iff₀ hδ0] at this
    simp only [hT]
    linarith
  have hTle : T ≤ T₀ + 1 := by
    have h1 := Int.ceil_lt_add_one (T₀ / δ)
    rw [← hmT] at h1
    have h2 : δ * (mT : ℝ) < δ * (T₀ / δ + 1) := mul_lt_mul_of_pos_left h1 hδ0
    have e : δ * (T₀ / δ + 1) = T₀ + δ := by field_simp
    simp only [hT]
    linarith
  have hCle : |Real.log η| ≤ δ * C := by
    have := Int.le_ceil (|Real.log η| / δ)
    rw [← hC, div_le_iff₀ hδ0] at this
    linarith
  refine ⟨T, hTge, hTle, N, fun j => poissonWeight N r j,
    fun j i k => Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * ((m' i k : ℤ) : ℂ) / N),
    fun j => poissonWeight_nonneg hr0 hr1 j, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun j => poissonWeight N r j) N]
    exact sum_poissonWeight hN0 hr0 hr1
  · intro j i k
    have e : 2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * ((m' i k : ℤ) : ℂ) / N =
        ((2 * Real.pi * (j : ℕ) * (m' i k : ℤ) / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    beta_reduce
    rw [e, Complex.norm_exp_ofReal_mul_I]
  intro k
  beta_reduce
  have hprod : ∀ j : Fin N, ∏ i, Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) *
      ((m' i (k i) : ℤ) : ℂ) / N) =
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * ((u k : ℤ) : ℂ) / N) := by
    intro j
    rw [← Complex.exp_sum]
    congr 1
    rw [← hsum' k, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
  have hD : ∑ j : Fin N, (poissonWeight N r j : ℂ) * ∏ i, Complex.exp (2 * Real.pi * Complex.I *
      ((j : ℕ) : ℂ) * ((m' i (k i) : ℤ) : ℂ) / N) =
        (((r ^ (u k).natAbs + r ^ (N - (u k).natAbs)) / (1 + r ^ N) : ℝ) : ℂ) := by
    simp only [hprod]
    rw [Fin.sum_univ_eq_sum_range (fun j => (poissonWeight N r j : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((u k : ℤ) : ℂ) / N)) N]
    exact sum_poissonWeight_mul_exp hN0 hr0 hr1 (huN k)
  rw [hD]
  set a : ℕ := (u k).natAbs with ha
  set φ : ℝ := (r ^ a + r ^ (N - a)) / (1 + r ^ N) with hφ
  set S : ℝ := ∏ i, s i (k i) with hS
  have haN : a ≤ N := by have := huN k; omega
  have hφ1 := pow_le_poissonKernel hr0 hr1.le haN
  have hφ2 := poissonKernel_le_pow_add_pow hr0 N a
  have hφ3 := poissonKernel_le_one hr0 hr1.le haN
  have hS0 : 0 ≤ S := prod_nonneg fun i _ => hs i (k i)
  have hnorm : ‖((S : ℝ) : ℂ) - (Real.exp T : ℂ) * (φ : ℂ)‖ = |S - Real.exp T * φ| := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hexpT : 0 < Real.exp T := Real.exp_pos T
  have htail : Real.exp T * r ^ (N - a) ≤ η := by
    rw [hrpow, ← Real.exp_add]
    have h1 : (c : ℝ) ≤ ((N - a : ℕ) : ℝ) := by exact_mod_cast hNa k
    have h2 : (T + |Real.log η|) / δ ≤ c := Nat.le_ceil _
    rw [div_le_iff₀ hδ0] at h2
    have h3 : T + -(δ * ((N - a : ℕ) : ℝ)) ≤ Real.log η := by
      linarith [mul_le_mul_of_nonneg_left h1 hδ0.le, neg_abs_le (Real.log η)]
    calc Real.exp (T + -(δ * ((N - a : ℕ) : ℝ))) ≤ Real.exp (Real.log η) :=
          Real.exp_le_exp.mpr h3
      _ = η := Real.exp_log hη
  have hexpT₀ : Real.exp (-T) ≤ Real.exp (-T₀) := Real.exp_le_exp.mpr (by linarith)
  have hnδS : 0 ≤ (n : ℝ) * δ * S := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ0.le) hS0
  rcases le_or_gt (u k) 0 with hu0 | hu0
  · have hau : (a : ℤ) = -u k := by rw [ha, Int.natCast_natAbs, abs_of_nonpos hu0]
    have hau' : (a : ℝ) = -(u k : ℝ) := by exact_mod_cast hau
    have hSt : Real.exp T * r ^ a = Real.exp (δ * (M k : ℝ)) := by
      rw [hrpow, ← Real.exp_add, hau']
      congr 1
      have : (u k : ℝ) = (M k : ℝ) - mT := by simp only [hu, Int.cast_sub]
      rw [this, hT]
      ring
    have h1 : |S - Real.exp (δ * (M k : ℝ))| ≤ n * δ * S + η := by
      by_cases hP : ∀ i, 0 < s i (k i)
      · have hMk : (M k : ℝ) = ∑ i, (⌊Real.log (s i (k i)) / δ⌋ : ℝ) := by
          rw [show M k = ∑ i, m i (k i) from rfl, Int.cast_sum]
          exact sum_congr rfl fun i _ => by
            rw [show m i (k i) = m₀ i (k i) from by simp only [hm, hP i, ↓reduceIte]]
        obtain ⟨h1, h2⟩ := exp_mul_sum_floor_le hδ0 hP
        rw [hMk]
        simp only [hS]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [not_forall, not_lt] at hP
        obtain ⟨i₁, hi₁⟩ := hP
        have hS' : S = 0 := prod_eq_zero (mem_univ i₁) (le_antisymm hi₁ (hs _ _))
        have hMk := hMbad k ⟨i₁, not_lt.mpr hi₁⟩
        have hMk' : (M k : ℝ) ≤ -(|mT| : ℝ) - C := by
          have : M k ≤ -|mT| - C := by linarith
          exact_mod_cast this
        have hle : δ * (M k : ℝ) ≤ Real.log η := by
          nlinarith [mul_le_mul_of_nonneg_left hMk' hδ0.le,
            mul_nonneg hδ0.le (abs_nonneg (mT : ℝ)), neg_abs_le (Real.log η)]
        have h3 : Real.exp (δ * (M k : ℝ)) ≤ η :=
          (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hη)
        rw [hS', zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
        simp only [mul_zero, zero_add]
        exact h3
    have h2 : |Real.exp (δ * (M k : ℝ)) - Real.exp T * φ| ≤ η := by
      have h5 := mul_le_mul_of_nonneg_left hφ1 hexpT.le
      have h6 := mul_le_mul_of_nonneg_left hφ2 hexpT.le
      rw [← hSt, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith
    have h4 : 0 ≤ 2 * Real.exp (-T₀) * S ^ 2 := by positivity
    calc |S - Real.exp T * φ| ≤ |S - Real.exp (δ * (M k : ℝ))| +
          |Real.exp (δ * (M k : ℝ)) - Real.exp T * φ| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · have hP : ∀ i, 0 < s i (k i) := by
      by_contra hP
      simp only [not_forall, not_lt] at hP
      obtain ⟨i₁, hi₁⟩ := hP
      have hMk := hMbad k ⟨i₁, not_lt.mpr hi₁⟩
      have : u k ≤ 0 := by
        simp only [hu]
        linarith [neg_le_abs mT]
      linarith
    have hMk : (M k : ℝ) = ∑ i, (⌊Real.log (s i (k i)) / δ⌋ : ℝ) := by
      rw [show M k = ∑ i, m i (k i) from rfl, Int.cast_sum]
      exact sum_congr rfl fun i _ => by
        rw [show m i (k i) = m₀ i (k i) from by simp only [hm, hP i, ↓reduceIte]]
    obtain ⟨h1, -⟩ := exp_mul_sum_floor_le hδ0 hP
    rw [← hMk] at h1
    have hge : Real.exp T ≤ S := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h1
      have : (mT : ℝ) ≤ M k := by
        have : mT ≤ M k := by simp only [hu] at hu0; linarith
        exact_mod_cast this
      simp only [hT]
      exact mul_le_mul_of_nonneg_left this hδ0.le
    have hS1 : S ≤ Real.exp (-T) * S ^ 2 := by
      have e : Real.exp (-T) * Real.exp T = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h0 : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
      calc S = Real.exp (-T) * S * Real.exp T := by rw [mul_right_comm, e, one_mul]
        _ ≤ Real.exp (-T) * S * S := mul_le_mul_of_nonneg_left hge (mul_nonneg h0 hS0)
        _ = Real.exp (-T) * S ^ 2 := by ring
    have hφ0 : 0 ≤ φ := le_trans (pow_nonneg hr0 a) hφ1
    have hE0 : 0 ≤ Real.exp T * φ := mul_nonneg hexpT.le hφ0
    have hE1 : Real.exp T * φ ≤ Real.exp T := mul_le_of_le_one_right hexpT.le hφ3
    have hfin : |S - Real.exp T * φ| ≤ 2 * S := abs_le.mpr ⟨by linarith, by linarith⟩
    have h7 := mul_le_mul_of_nonneg_right hexpT₀ (sq_nonneg S)
    linarith

end B0150
