module

public import B0077.Determinant.CutRank
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

namespace B0077

open Finset Matrix

theorem frobeniusNorm_sq_of_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) : frobeniusNorm U ^ 2 = Fintype.card m := by
  rw [frobeniusNorm_sq]
  refine sum_norm_sq_of_conjTranspose_mul_self ?_
  have h := mem_unitaryGroup_iff'.mp hU
  rwa [star_eq_conjTranspose] at h

theorem sum_moments_bound {x : ℝ} (hx : 2 ≤ x) :
    2 * (x ^ 2 + 1) * (((x + 1) ^ 12 + 1) / x ^ 20 + 3 * ((x + 1) ^ 2) ^ 2 / x ^ 10) ≤ 10 := by
  have hx0 : 0 < x := by linarith
  have h1 : x + 1 ≤ 3 / 2 * x := by linarith
  have h12 : (x + 1) ^ 12 ≤ (3 / 2 * x) ^ 12 := pow_le_pow_left₀ (by linarith) h1 12
  have h4 : (x + 1) ^ 4 ≤ (3 / 2 * x) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
  have hx12 : (4096 : ℝ) ≤ x ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 12
    norm_num at this
    linarith
  have hx4 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 4
    norm_num at this
    linarith
  have hx6 : (64 : ℝ) ≤ x ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    norm_num at this
    linarith
  have hA : (x + 1) ^ 12 + 1 ≤ 130 * x ^ 12 := by
    have : (3 / 2 * x) ^ 12 = 531441 / 4096 * x ^ 12 := by ring
    nlinarith
  have hB : ((x + 1) ^ 2) ^ 2 ≤ 81 / 16 * x ^ 4 := by
    have : (3 / 2 * x) ^ 4 = 81 / 16 * x ^ 4 := by ring
    rw [← pow_mul]
    nlinarith
  have hC : x ^ 2 + 1 ≤ 5 / 4 * x ^ 2 := by nlinarith
  have t1 : ((x + 1) ^ 12 + 1) / x ^ 20 ≤ 130 / x ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 130 * x ^ 20 = 130 * x ^ 12 * x ^ 8 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have t2 : 3 * ((x + 1) ^ 2) ^ 2 / x ^ 10 ≤ 243 / 16 / x ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 243 / 16 * x ^ 10 = 3 * (81 / 16 * x ^ 4) * x ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs : 0 ≤ ((x + 1) ^ 12 + 1) / x ^ 20 + 3 * ((x + 1) ^ 2) ^ 2 / x ^ 10 := by positivity
  calc 2 * (x ^ 2 + 1) * (((x + 1) ^ 12 + 1) / x ^ 20 + 3 * ((x + 1) ^ 2) ^ 2 / x ^ 10) ≤
      2 * (5 / 4 * x ^ 2) * (130 / x ^ 8 + 243 / 16 / x ^ 6) := by
        gcongr
    _ = 5 / 2 * (130 / x ^ 6 + 243 / 16 / x ^ 4) := by
        field_simp
        ring
    _ ≤ 5 / 2 * (130 / 64 + 243 / 16 / 16) := by
        gcongr
    _ ≤ 10 := by norm_num

theorem logb_rank_le {r : ℕ} (hr : 2 ≤ r) :
    Real.logb 2 (((1 + r ^ 10 * ((2 * r).choose r * (2 * r).choose r)) *
      (r ^ 10 * (2 * r).choose r) : ℕ) : ℝ) ≤ 6 * r + 20 * Real.logb 2 r + 1 := by
  set C := (2 * r).choose r with hCdef
  have hC1 : 1 ≤ C := Nat.choose_pos (by omega)
  have hC4 : C ≤ 4 ^ r := by
    rw [hCdef, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow r
  have hK1 : 1 ≤ r ^ 10 := Nat.one_le_pow _ _ (by omega)
  have hR : (1 + r ^ 10 * (C * C)) * (r ^ 10 * C) ≤ 2 * (r ^ 20 * (4 ^ r) ^ 3) := by
    have h1 : 1 + r ^ 10 * (C * C) ≤ 2 * (r ^ 10 * (C * C)) := by
      have : 1 ≤ r ^ 10 * (C * C) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    calc (1 + r ^ 10 * (C * C)) * (r ^ 10 * C) ≤
        2 * (r ^ 10 * (C * C)) * (r ^ 10 * C) := Nat.mul_le_mul_right _ h1
      _ = 2 * (r ^ 20 * C ^ 3) := by ring
      _ ≤ 2 * (r ^ 20 * (4 ^ r) ^ 3) := by
          gcongr
  have hpos : (0 : ℝ) < (((1 + r ^ 10 * (C * C)) * (r ^ 10 * C) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  calc Real.logb 2 (((1 + r ^ 10 * (C * C)) * (r ^ 10 * C) : ℕ) : ℝ) ≤
      Real.logb 2 ((2 * (r ^ 20 * (4 ^ r) ^ 3) : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hR)
    _ = 1 + 20 * Real.logb 2 r + 6 * r := by
        push_cast
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_mul (by positivity)
          (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), ← pow_mul,
          show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring
    _ = _ := by ring

theorem expectation_blockWeight {r K : ℕ} (G : (Fin K → Fin r → Fin r → Fin 2) → ℝ) :
    expectation (blockWeight r) G = ((1 / 2) ^ (r * r)) ^ K * ∑ c, G c := by
  rw [expectation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [blockWeight, Finset.prod_const]

theorem meanSquare_sub_one {r K : ℕ} (hK : 0 < K) (c : Fin K → Fin r → Fin r → Fin 2) :
    meanSquare c - 1 = (∑ l, amplitudeDeviation (c l)) / K := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [meanSquare, amplitudeDeviation, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

theorem sum_approximationDefect_le {r K : ℕ} (hK : 0 < K) :
    ∑ c : Fin K → Fin r → Fin r → Fin 2, approximationDefect (meanSquare c) ≤
      (2 ^ (r * r)) ^ K * ((∑ X, blockWeight r X * amplitudeDeviation X ^ 4) / K ^ 3 +
        3 * (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) ^ 2 / K ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨-, -, -, h4⟩ := expectation_sum_moments (sum_blockWeight r)
    (sum_blockWeight_mul_amplitudeDeviation r) K
  rw [expectation_blockWeight] at h4
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  set M4 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 4
  have hsum : ∑ c : Fin K → Fin r → Fin r → Fin 2, (∑ l, amplitudeDeviation (c l)) ^ 4 =
      (2 ^ (r * r)) ^ K * (K * M4 + 3 * K * (K - 1) * M2 ^ 2) := by
    rw [← h4, ← mul_assoc, ← mul_pow, ← mul_pow]
    norm_num
  have hP : (0 : ℝ) < (2 ^ (r * r)) ^ K := by positivity
  calc ∑ c : Fin K → Fin r → Fin r → Fin 2, approximationDefect (meanSquare c) ≤
      ∑ c : Fin K → Fin r → Fin r → Fin 2, (meanSquare c - 1) ^ 4 :=
        Finset.sum_le_sum fun c _ => approximationDefect_le (meanSquare_nonneg c)
    _ = (∑ c : Fin K → Fin r → Fin r → Fin 2, (∑ l, amplitudeDeviation (c l)) ^ 4) / K ^ 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [meanSquare_sub_one hK, div_pow]
    _ = (2 ^ (r * r)) ^ K * ((K * M4 + 3 * K * (K - 1) * M2 ^ 2) / K ^ 4) := by
        rw [hsum, mul_div_assoc]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hP.le
        have e : (K * M4 + 3 * K * (K - 1) * M2 ^ 2) / K ^ 4 =
            M4 / K ^ 3 + 3 * M2 ^ 2 / K ^ 2 - 3 * M2 ^ 2 / K ^ 3 := by
          field_simp
          ring
        rw [e]
        have : 0 ≤ 3 * M2 ^ 2 / (K : ℝ) ^ 3 := by positivity
        linarith

theorem frobeniusNorm_determinantUnitary_sub_bound {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    (frobeniusNorm (determinantUnitary hn - determinantApproximant hn) /
      Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1)))) ^ 2 * (2 * ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤
      10 := by
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < r := by linarith
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  set M4 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 4
  have hM2le := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have hM4le := sum_blockWeight_mul_amplitudeDeviation_pow_four_le r
  have hM20 : 0 ≤ M2 := Finset.sum_nonneg fun X _ =>
    mul_nonneg (by unfold blockWeight; positivity) (sq_nonneg _)
  have hS := sum_approximationDefect_le (r := r) hK
  have hF := frobeniusNorm_sq_determinantUnitary_sub hn
  have h2n : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) = 2 ^ (r ^ 10) * (2 ^ (r * r)) ^ (r ^ 10) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hQ : (0 : ℝ) < 2 ^ (r ^ 10) * (2 ^ (r * r)) ^ (r ^ 10) := by positivity
  push_cast at hS ⊢
  rw [div_pow, Real.sq_sqrt (by positivity), hF, h2n]
  have hK' : (0 : ℝ) < (r : ℝ) ^ 10 := by positivity
  calc (2 ^ r ^ 10 * ∑ c : Fin (r ^ 10) → Fin r → Fin r → Fin 2,
        approximationDefect (meanSquare c)) /
        (2 ^ r ^ 10 * (2 ^ (r * r)) ^ r ^ 10) * (2 * ((r : ℝ) ^ 10 * ((r : ℝ) ^ 2 + 1))) ≤
      2 ^ r ^ 10 * ((2 ^ (r * r)) ^ r ^ 10 * (M4 / ((r : ℝ) ^ 10) ^ 3 +
        3 * M2 ^ 2 / ((r : ℝ) ^ 10) ^ 2)) / (2 ^ r ^ 10 * (2 ^ (r * r)) ^ r ^ 10) *
        (2 * ((r : ℝ) ^ 10 * ((r : ℝ) ^ 2 + 1))) := by
        gcongr
    _ = 2 * ((r : ℝ) ^ 2 + 1) * (M4 / (r : ℝ) ^ 20 + 3 * M2 ^ 2 / (r : ℝ) ^ 10) := by
        field_simp
    _ ≤ 2 * ((r : ℝ) ^ 2 + 1) * ((((r : ℝ) + 1) ^ 12 + 1) / (r : ℝ) ^ 20 +
        3 * (((r : ℝ) + 1) ^ 2) ^ 2 / (r : ℝ) ^ 10) := by
        gcongr
    _ ≤ 10 := sum_moments_bound hx

theorem vonNeumannEntropy_choiVector_determinantUnitary_le {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (A : Finset (Fin (r ^ 10 * (r ^ 2 + 1)))) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (determinantUnitary hn))
      (A.disjSum A)) ≤ 6 * r + 20 * Real.logb 2 r + 12 := by
  have h := vonNeumannEntropy_choiVector_le (q := 2) two_pos (determinantUnitary hn)
    (determinantApproximant hn)
    (choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)) A
    (schmidtRankLE_approximantFunction hn A) (determinantApproximant_apply hn)
  have hb := frobeniusNorm_determinantUnitary_sub_bound hr hn
  have hR := logb_rank_le hr
  have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  rw [hl] at h
  simp only [mul_one] at h
  push_cast at h hb hR ⊢
  linarith

end B0077
