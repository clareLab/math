module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace B0150

open Complex Finset

noncomputable def poissonWeight (N : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (1 - r ^ N) * (1 - r ^ 2) /
    (N * (1 + r ^ N) * ‖1 - (r : ℂ) * exp (2 * Real.pi * I / N) ^ j‖ ^ 2)

theorem poissonWeight_nonneg {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    0 ≤ poissonWeight N r j := by
  unfold poissonWeight
  have h1 : 0 ≤ 1 - r ^ N := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
  have h2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
  have h3 : 0 ≤ 1 + r ^ N := by linarith [pow_nonneg hr0 N]
  exact div_nonneg (mul_nonneg h1 h2)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) (sq_nonneg _))

theorem conj_mul_self_of_pow_eq_one {N : ℕ} {z : ℂ} (hz : z ^ N = 1) (hN : N ≠ 0) :
    starRingEnd ℂ z * z = 1 := by
  rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hz hN]
  simp

theorem conj_pow_eq_pow_sub {N : ℕ} {z : ℂ} (hz : z ^ N = 1) (hN : N ≠ 0) {m : ℕ}
    (hm : m ≤ N) : starRingEnd ℂ z ^ m = z ^ (N - m) := by
  calc starRingEnd ℂ z ^ m = starRingEnd ℂ z ^ m * z ^ N := by rw [hz, mul_one]
    _ = (starRingEnd ℂ z * z) ^ m * z ^ (N - m) := by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
    _ = z ^ (N - m) := by rw [conj_mul_self_of_pow_eq_one hz hN, one_pow, one_mul]

theorem sum_pow_add_pow_mul_conj_pow {N : ℕ} {z : ℂ} (hz : z ^ N = 1) (hN : N ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ m ∈ range N, ((r ^ m + r ^ (N - m) : ℝ) : ℂ) * starRingEnd ℂ z ^ m =
      (((1 - r ^ N) * (1 - r ^ 2) / ‖1 - (r : ℂ) * z‖ ^ 2 : ℝ) : ℂ) := by
  have hn1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hN
  have hcz := conj_mul_self_of_pow_eq_one hz hN
  set x : ℂ := r * starRingEnd ℂ z with hx
  set y : ℂ := r * z with hy
  have hxy : x * y = (r : ℂ) ^ 2 := by
    rw [hx, hy]
    linear_combination (r : ℂ) ^ 2 * hcz
  have hxN : x ^ N = (r : ℂ) ^ N := by
    rw [hx, mul_pow, ← map_pow, hz, map_one, mul_one]
  have hyN : y ^ N = (r : ℂ) ^ N := by rw [hy, mul_pow, hz, mul_one]
  have hS1 : ∑ m ∈ range N, ((r ^ m : ℝ) : ℂ) * starRingEnd ℂ z ^ m =
      ∑ m ∈ range N, x ^ m := by
    refine sum_congr rfl fun m _ => ?_
    rw [hx, mul_pow, Complex.ofReal_pow]
  have hS2 : ∑ m ∈ range N, ((r ^ (N - m) : ℝ) : ℂ) * starRingEnd ℂ z ^ m =
      y * ∑ m ∈ range N, y ^ m := by
    have e := sum_range_reflect (fun m => ((r ^ (N - m) : ℝ) : ℂ) * starRingEnd ℂ z ^ m) N
    beta_reduce at e
    rw [← e, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m < N := mem_range.mp hm
    rw [conj_pow_eq_pow_sub hz hN (by omega : N - 1 - m ≤ N),
      show N - (N - 1 - m) = m + 1 by omega, hy]
    push_cast
    ring
  have hG1 := geom_sum_mul x N
  have hG2 := geom_sum_mul y N
  rw [hxN] at hG1
  rw [hyN] at hG2
  have hsplit : ∑ m ∈ range N, ((r ^ m + r ^ (N - m) : ℝ) : ℂ) * starRingEnd ℂ z ^ m =
      ∑ m ∈ range N, x ^ m + y * ∑ m ∈ range N, y ^ m := by
    rw [← hS1, ← hS2, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    ring
  have hd : (1 - x) * (1 - y) = ((‖1 - (r : ℂ) * z‖ ^ 2 : ℝ) : ℂ) := by
    have e : 1 - x = starRingEnd ℂ (1 - y) := by
      rw [hx, hy, map_sub, map_one, map_mul, Complex.conj_ofReal]
    rw [e, Complex.conj_mul', hy, Complex.ofReal_pow]
  have hy1 : ‖y‖ < 1 := by
    rw [hy, norm_mul, hn1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hne : (1 : ℂ) - r * z ≠ 0 := by
    intro h0
    have : y = 1 := by rw [hy]; linear_combination -h0
    rw [this, norm_one] at hy1
    exact lt_irrefl _ hy1
  have hd0 : ‖1 - (r : ℂ) * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have key : (∑ m ∈ range N, x ^ m + y * ∑ m ∈ range N, y ^ m) * ((1 - x) * (1 - y)) =
      (1 - (r : ℂ) ^ N) * (1 - (r : ℂ) ^ 2) := by
    linear_combination (-(1 - y)) * hG1 + (-(y * (1 - x))) * hG2 + ((r : ℂ) ^ N - 1) * hxy
  rw [hd] at key
  rw [hsplit, Complex.ofReal_div, eq_div_iff (by exact_mod_cast hd0), key]
  norm_cast

theorem sum_pow_pow_eq_ite {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    ∑ j ∈ range N, (exp (2 * Real.pi * I / N) ^ k) ^ j = if N ∣ k then (N : ℂ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp N hN
  split_ifs with hk
  · rw [(hω.pow_eq_one_iff_dvd k).mpr hk]
    simp
  · have h1 : exp (2 * Real.pi * I / N) ^ k ≠ 1 := fun h => hk ((hω.pow_eq_one_iff_dvd k).mp h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm k N, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

theorem sum_conj_pow_mul_pow {N : ℕ} (hN : N ≠ 0) {m a : ℕ} (hm : m < N) (ha : a < N) :
    ∑ j ∈ range N, starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ j) ^ m *
      (exp (2 * Real.pi * I / N) ^ j) ^ a = if m = a then (N : ℂ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp N hN
  have hzN : ∀ j, (exp (2 * Real.pi * I / N) ^ j) ^ N = 1 := fun j => by
    rw [← pow_mul, mul_comm j N, pow_mul, hω.pow_eq_one, one_pow]
  have e : ∀ j, starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ j) ^ m *
      (exp (2 * Real.pi * I / N) ^ j) ^ a = (exp (2 * Real.pi * I / N) ^ (N - m + a)) ^ j := by
    intro j
    rw [conj_pow_eq_pow_sub (hzN j) hN hm.le, ← pow_add, ← pow_mul, ← pow_mul, mul_comm j]
  simp only [e]
  rw [sum_pow_pow_eq_ite hN]
  by_cases hma : m = a
  · subst hma
    simp [Nat.sub_add_cancel hm.le]
  · have hnd : ¬ N ∣ N - m + a := by
      rintro ⟨t, ht⟩
      have h1 : N * t < N * 2 := by rw [← ht]; omega
      have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left h1
      interval_cases t <;> omega
    simp only [hma, hnd, ↓reduceIte]

theorem sum_poissonWeight_mul_pow {N : ℕ} (hN : N ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ} (ha : a < N) :
    ∑ j ∈ range N, (poissonWeight N r j : ℂ) * (exp (2 * Real.pi * I / N) ^ j) ^ a =
      (((r ^ a + r ^ (N - a)) / (1 + r ^ N) : ℝ) : ℂ) := by
  have hω := Complex.isPrimitiveRoot_exp N hN
  have hzN : ∀ j, (exp (2 * Real.pi * I / N) ^ j) ^ N = 1 := fun j => by
    rw [← pow_mul, mul_comm j N, pow_mul, hω.pow_eq_one, one_pow]
  have hR : (1 : ℝ) + r ^ N ≠ 0 := by linarith [pow_nonneg hr0 N]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hw : ∀ j, (poissonWeight N r j : ℂ) = (((N : ℝ) * (1 + r ^ N))⁻¹ : ℝ) *
      ∑ m ∈ range N, ((r ^ m + r ^ (N - m) : ℝ) : ℂ) *
        starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ j) ^ m := by
    intro j
    rw [sum_pow_add_pow_mul_conj_pow (hzN j) hN hr0 hr1, ← Complex.ofReal_mul]
    congr 1
    simp only [poissonWeight, div_eq_mul_inv, mul_inv]
    ring
  have hR' : (1 : ℂ) + (r : ℂ) ^ N ≠ 0 := by exact_mod_cast hR
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  calc ∑ j ∈ range N, (poissonWeight N r j : ℂ) * (exp (2 * Real.pi * I / N) ^ j) ^ a
      = ∑ j ∈ range N, ∑ m ∈ range N, (((N : ℝ) * (1 + r ^ N))⁻¹ : ℝ) *
          (((r ^ m + r ^ (N - m) : ℝ) : ℂ) * (starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ j) ^ m *
            (exp (2 * Real.pi * I / N) ^ j) ^ a)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hw, mul_assoc, sum_mul, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ m ∈ range N, ∑ j ∈ range N, (((N : ℝ) * (1 + r ^ N))⁻¹ : ℝ) *
          (((r ^ m + r ^ (N - m) : ℝ) : ℂ) * (starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ j) ^ m *
            (exp (2 * Real.pi * I / N) ^ j) ^ a)) := sum_comm
    _ = ∑ m ∈ range N, (((N : ℝ) * (1 + r ^ N))⁻¹ : ℝ) *
          (((r ^ m + r ^ (N - m) : ℝ) : ℂ) * if m = a then (N : ℂ) else 0) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← mul_sum, ← mul_sum, sum_conj_pow_mul_pow hN (mem_range.mp hm) ha]
    _ = (((N : ℝ) * (1 + r ^ N))⁻¹ : ℝ) * (((r ^ a + r ^ (N - a) : ℝ) : ℂ) * N) := by
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, ha, ↓reduceIte]
    _ = (((r ^ a + r ^ (N - a)) / (1 + r ^ N) : ℝ) : ℂ) := by
        push_cast
        field_simp

theorem sum_poissonWeight {N : ℕ} (hN : N ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ j ∈ range N, poissonWeight N r j = 1 := by
  have hR : (1 : ℝ) + r ^ N ≠ 0 := by linarith [pow_nonneg hr0 N]
  have h := sum_poissonWeight_mul_pow hN hr0 hr1 (Nat.pos_of_ne_zero hN)
  simp only [pow_zero, mul_one, Nat.sub_zero, div_self hR, Complex.ofReal_one] at h
  exact_mod_cast h

theorem sum_poissonWeight_mul_exp {N : ℕ} (hN : N ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : ℤ} (hu : 2 * u.natAbs ≤ N) :
    ∑ j ∈ range N, (poissonWeight N r j : ℂ) * exp (2 * Real.pi * I * j * u / N) =
      (((r ^ u.natAbs + r ^ (N - u.natAbs)) / (1 + r ^ N) : ℝ) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hpow : ∀ j a : ℕ, (exp (2 * Real.pi * I / N) ^ j) ^ a =
      exp (2 * Real.pi * I * j * a / N) := fun j a => by
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have habs : (u.natAbs : ℤ) = |u| := Int.natCast_natAbs u
  rcases le_or_gt 0 u with h0 | h0
  · have hua : (u.natAbs : ℤ) = u := by rw [habs, abs_of_nonneg h0]
    have hu' : ((u.natAbs : ℕ) : ℂ) = (u : ℂ) := by rw [← Int.cast_natCast, hua]
    have ha : u.natAbs < N := by omega
    rw [← sum_poissonWeight_mul_pow hN hr0 hr1 ha]
    refine sum_congr rfl fun j _ => ?_
    rw [hpow, hu']
  · have hua : (u.natAbs : ℤ) = -u := by rw [habs, abs_of_neg h0]
    have hu' : ((u.natAbs : ℕ) : ℂ) = -(u : ℂ) := by
      rw [← Int.cast_natCast, hua, Int.cast_neg]
    have hpos : 0 < u.natAbs := Int.natAbs_pos.mpr h0.ne
    have ha : N - u.natAbs < N := by omega
    have hle : u.natAbs ≤ N := by omega
    have e : (r ^ u.natAbs + r ^ (N - u.natAbs)) / (1 + r ^ N) =
        (r ^ (N - u.natAbs) + r ^ (N - (N - u.natAbs))) / (1 + r ^ N) := by
      rw [Nat.sub_sub_self hle, add_comm]
    rw [e, ← sum_poissonWeight_mul_pow hN hr0 hr1 ha]
    refine sum_congr rfl fun j _ => ?_
    have h2 : 2 * Real.pi * I * j * ((N - u.natAbs : ℕ) : ℂ) / N =
        2 * Real.pi * I * j * u / N + j * (2 * Real.pi * I) := by
      rw [Nat.cast_sub hle, hu']
      field_simp
      ring
    rw [hpow, h2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem pow_le_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {N a : ℕ} (ha : a ≤ N) :
    r ^ a ≤ (r ^ a + r ^ (N - a)) / (1 + r ^ N) := by
  have hR : 0 < 1 + r ^ N := by linarith [pow_nonneg hr0 N]
  rw [le_div_iff₀ hR, mul_add, mul_one, ← pow_add]
  have := pow_le_pow_of_le_one hr0 hr1 (by omega : N - a ≤ a + N)
  linarith

theorem poissonKernel_le_pow_add_pow {r : ℝ} (hr0 : 0 ≤ r) (N a : ℕ) :
    (r ^ a + r ^ (N - a)) / (1 + r ^ N) ≤ r ^ a + r ^ (N - a) :=
  div_le_self (add_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)) (by linarith [pow_nonneg hr0 N])

theorem poissonKernel_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {N a : ℕ} (ha : a ≤ N) :
    (r ^ a + r ^ (N - a)) / (1 + r ^ N) ≤ 1 := by
  have hR : 0 < 1 + r ^ N := by linarith [pow_nonneg hr0 N]
  rw [div_le_one hR]
  have e : r ^ a * r ^ (N - a) = r ^ N := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have h1 := pow_le_one₀ hr0 hr1 (n := a)
  have h2 := pow_le_one₀ hr0 hr1 (n := N - a)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

end B0150
