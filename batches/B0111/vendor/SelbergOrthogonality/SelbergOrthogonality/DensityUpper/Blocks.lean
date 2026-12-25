module

public import SelbergOrthogonality.DensityUpper.Majorant
public import SelbergOrthogonality.DensityUpper.LargeValues.Estimate

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex ArithmeticFunction
namespace Selberg

theorem pow_support_real {f : Coeff} {P : ℝ} (hP : 0 ≤ P)
    (hf : ∀ n, f n ≠ 0 → P < n ∧ (n : ℝ) ≤ 2 * P) :
    ∀ k : ℕ, ∀ n, (f ^ (k + 1)) n ≠ 0 → P ^ (k + 1) < n ∧ (n : ℝ) ≤ 2 ^ (k + 1) * P ^ (k + 1)
  | 0 => by simpa using hf
  | k + 1 => fun n hn => by
    rw [pow_succ, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 := pow_support_real hP hf k x.1 (left_ne_zero_of_mul hne)
    have h2 := hf x.2 (right_ne_zero_of_mul hne)
    have hn' : (n : ℝ) = (x.1 : ℝ) * x.2 := by rw [← hx.1]; push_cast; ring
    rw [hn']
    have hPk : 0 ≤ P ^ (k + 1) := by positivity
    constructor
    · rw [pow_succ]
      exact mul_lt_mul'' h1.1 h2.1 hPk hP
    · calc (x.1 : ℝ) * x.2 ≤ (2 ^ (k + 1) * P ^ (k + 1)) * (2 * P) :=
            mul_le_mul h1.2 h2.2 (by positivity) (by positivity)
        _ = 2 ^ (k + 1 + 1) * P ^ (k + 1 + 1) := by ring

def lineCoeff (f : Coeff) (v : ℝ) (n : ℕ) : ℂ := f n * (n : ℂ) ^ (-(v : ℂ))

theorem lseries_line_eq {f : Coeff} {M : ℕ} {L : ℝ} (hM : ∀ n, M ≤ n → f n = 0)
    (hL : ∀ n, f n ≠ 0 → L < n) (v t : ℝ) :
    LSeries ⇑f (line v t) = ∑ n ∈ (Finset.range M).filter (fun n : ℕ => L < (n : ℝ)),
      lineCoeff f v n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  rw [lseries_eq_sum hM, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lineCoeff]
    rw [LSeries.term_of_ne_zero hn.ne', lineCoeff]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_eq_mul_inv, mul_assoc, ← Complex.cpow_add _ _ hn0, ← Complex.cpow_neg]
    congr 2
    simp [line]
    ring
  · have : f n = 0 := by
      by_contra hne
      exact h (hL n hne)
    rw [LSeries.term_def, this]
    simp

theorem sum_le_weighted {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) {S : Finset ℕ} {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ M)
    (hsum : Summable fun n : ℕ => F n / (n : ℝ) ^ (1 + η)) :
    ∑ n ∈ S, F n ≤ M ^ (1 + η) * ∑' n : ℕ, F n / (n : ℝ) ^ (1 + η) := by
  calc ∑ n ∈ S, F n ≤ ∑ n ∈ S, M ^ (1 + η) * (F n / (n : ℝ) ^ (1 + η)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := hS n hn
        have hn0 : (0:ℝ) < n := by exact_mod_cast h1
        have hpow : (n : ℝ) ^ (1 + η) ≤ M ^ (1 + η) :=
          Real.rpow_le_rpow hn0.le h2 (by linarith)
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        calc F n * (n : ℝ) ^ (1 + η) ≤ F n * M ^ (1 + η) := mul_le_mul_of_nonneg_left hpow (hF n)
          _ = M ^ (1 + η) * F n := by ring
    _ = M ^ (1 + η) * ∑ n ∈ S, F n / (n : ℝ) ^ (1 + η) := by rw [Finset.mul_sum]
    _ ≤ M ^ (1 + η) * ∑' n : ℕ, F n / (n : ℝ) ^ (1 + η) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum S (fun n _ => div_nonneg (hF n) (by positivity))

theorem lineCoeff_norm_le {f F : Coeff} (hf : ∀ n, ‖f n‖ ≤ ‖F n‖) {N v : ℝ} (hN : 0 < N)
    (hv : 0 ≤ v) {n : ℕ} (hn : N < n) : ‖lineCoeff f v n‖ ≤ ‖F n‖ * N ^ (-v) := by
  have hn0 : (0:ℝ) < n := hN.trans hn
  rw [lineCoeff, norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn0)]
  simp only [Complex.neg_re, Complex.ofReal_re]
  exact mul_le_mul (hf n) (Real.rpow_le_rpow_of_nonpos hN hn.le (by linarith)) (by positivity)
    (norm_nonneg _)

theorem block_measure {H : Coeff} (hH : NR H) (hHm : MeanSquare H) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Coeff) (P T v W : ℝ), (∀ n, ‖f n‖ ≤ ‖H n‖) →
      (∀ n, f n ≠ 0 → P < n ∧ (n : ℝ) ≤ 2 * P) → 1 ≤ P → 1 ≤ T → 0 ≤ v → 1 ≤ W →
      volume {t | t ∈ Icc (T/2) (4*T) ∧ W⁻¹ < ‖LSeries ⇑f (line v t)‖} ≤
        ENNReal.ofReal (K * Real.log (2 * T) *
          ((P ^ (k + 1)) ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) +
            T * (P ^ (k + 1)) ^ (4 + 3 * η - 6 * v) * W ^ (6 * (k + 1)))) := by
  classical
  obtain ⟨K₀, hK₀⟩ := LargeValues.large_values (2 ^ (k + 1)) 4
    (one_lt_pow₀ (by norm_num) (by omega)) (by norm_num)
  set Sg := ∑' n : ℕ, ‖(H ^ (k + 1)) n‖ ^ 2 / (n : ℝ) ^ (1 + η) with hSgdef
  have hsum := (hHm.pow (k + 1)) η hη
  have hSg0 : 0 ≤ Sg := tsum_nonneg fun n => by positivity
  set c₁ := ((2:ℝ) ^ (k + 1)) ^ (1 + η) * Sg with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨max K₀ 0 * (c₁ + c₁ ^ 3), by positivity, ?_⟩
  intro f P T v W hf hsupp hP hT hv hW
  have hP0 : 0 < P := by linarith
  set N := P ^ (k + 1) with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ hP
  have hN0 : 0 < N := by linarith
  set fk := f ^ (k + 1) with hfk
  have hsk := pow_support_real hP0.le hsupp k
  set M := ⌊(2:ℝ) ^ (k + 1) * N⌋₊ + 1 with hM
  have hfkM : ∀ n, M ≤ n → fk n = 0 := by
    intro n hn
    by_contra hne
    have h1 := (hsk n hne).2
    have h2 : (2:ℝ) ^ (k + 1) * N < n := by
      have := Nat.lt_floor_add_one ((2:ℝ) ^ (k + 1) * N)
      have h3 : ((⌊(2:ℝ) ^ (k + 1) * N⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast at h3
      linarith
    linarith
  have hfM : ∀ n, ⌊2 * P⌋₊ + 1 ≤ n → f n = 0 := by
    intro n hn
    by_contra hne
    have h1 := (hsupp n hne).2
    have := Nat.lt_floor_add_one (2 * P)
    have h3 : ((⌊2 * P⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h3
    linarith
  set S := (Finset.range M).filter (fun n : ℕ => N < (n : ℝ)) with hS
  have hSprop : ∀ n ∈ S, N < n ∧ (n : ℝ) ≤ 2 ^ (k + 1) * N := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨hn.2, ?_⟩
    have : n ≤ ⌊(2:ℝ) ^ (k + 1) * N⌋₊ := by omega
    exact (Nat.le_floor_iff (by positivity)).mp this
  set V := (W⁻¹) ^ (k + 1) with hV
  have hW0 : 0 < W := by linarith
  have hV0 : 0 < V := by positivity
  have hlv := (hK₀ N T V (T/2) (4*T) S (lineCoeff fk v) hT hV0 (by linarith) hSprop).2
  have hsub : {t | t ∈ Icc (T/2) (4*T) ∧ W⁻¹ < ‖LSeries ⇑f (line v t)‖} ⊆
      {t | t ∈ Icc (T/2) (4*T) ∧ V ≤ ‖∑ n ∈ S, lineCoeff fk v n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖} := by
    intro t ⟨ht, hlt⟩
    refine ⟨ht, ?_⟩
    rw [← lseries_line_eq hfkM (fun n hn => (hsk n hn).1) v t, hfk,
      lseries_pow_of_support hfM, norm_pow]
    exact pow_le_pow_left₀ (by positivity) hlt.le _
  set A := ∑ n ∈ S, ‖lineCoeff fk v n‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => by positivity
  have hmaj := maj_pow hH hf (k + 1)
  have hAle : A ≤ c₁ * N ^ (1 + η - 2 * v) := by
    have h1 : A ≤ ∑ n ∈ S, ‖(H ^ (k + 1)) n‖ ^ 2 * (N ^ (-v)) ^ 2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (lineCoeff_norm_le hmaj hN0 hv (hSprop n hn).1) 2
    have h2 : ∑ n ∈ S, ‖(H ^ (k + 1)) n‖ ^ 2 ≤
        ((2:ℝ) ^ (k + 1) * N) ^ (1 + η) * Sg :=
      sum_le_weighted (fun n => by positivity) (by positivity) hη.le
        (fun n hn => ⟨by
          have := (hSprop n hn).1
          have : (1:ℝ) < n := by linarith
          exact_mod_cast this.le, (hSprop n hn).2⟩) hsum
    rw [← Finset.sum_mul] at h1
    have e1 : (N ^ (-v)) ^ 2 = N ^ (-2 * v) := by
      rw [← Real.rpow_natCast (N ^ (-v)) 2, ← Real.rpow_mul hN0.le]
      congr 1; push_cast; ring
    have e2 : ((2:ℝ) ^ (k + 1) * N) ^ (1 + η) = ((2:ℝ) ^ (k + 1)) ^ (1 + η) * N ^ (1 + η) :=
      Real.mul_rpow (by positivity) hN0.le
    have e3 : N ^ (-2 * v) * N ^ (1 + η) = N ^ (1 + η - 2 * v) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h3 : (N ^ (-v)) ^ 2 * ((2:ℝ) ^ (k + 1) * N) ^ (1 + η) = ((2:ℝ) ^ (k + 1)) ^ (1 + η) *
        N ^ (1 + η - 2 * v) := by
      rw [e1, e2, ← e3]; ring
    calc A ≤ (∑ n ∈ S, ‖(H ^ (k + 1)) n‖ ^ 2) * (N ^ (-v)) ^ 2 := h1
      _ ≤ (((2:ℝ) ^ (k + 1) * N) ^ (1 + η) * Sg) * (N ^ (-v)) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c₁ * N ^ (1 + η - 2 * v) := by
          rw [hc₁, mul_comm _ Sg, mul_assoc, mul_comm _ ((N ^ (-v)) ^ 2), h3]; ring
  have hVsq : 1 / V ^ 2 = W ^ (2 * (k + 1)) := by
    rw [hV, inv_pow, inv_pow, one_div, inv_inv, ← pow_mul, mul_comm (k + 1) 2]
  have hV6 : 1 / V ^ 6 = W ^ (6 * (k + 1)) := by
    rw [hV, inv_pow, inv_pow, one_div, inv_inv, ← pow_mul, mul_comm (k + 1) 6]
  have hNa : c₁ * N ^ (1 + η - 2 * v) * N = c₁ * N ^ (2 + η - 2 * v) := by
    rw [mul_assoc, ← Real.rpow_add_one hN0.ne']; ring_nf
  have hNb : (c₁ * N ^ (1 + η - 2 * v)) ^ 3 * N = c₁ ^ 3 * N ^ (4 + 3 * η - 6 * v) := by
    have e : (N ^ (1 + η - 2 * v)) ^ 3 * N = N ^ (4 + 3 * η - 6 * v) := by
      rw [← Real.rpow_natCast (N ^ (1 + η - 2 * v)) 3, ← Real.rpow_mul hN0.le,
        ← Real.rpow_add_one hN0.ne']
      congr 1; push_cast; ring
    rw [mul_pow, mul_assoc, e]
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hT0 : 0 ≤ T := by linarith
  refine (measure_mono hsub).trans (hlv.trans (ENNReal.ofReal_le_ofReal ?_))
  have hA3 : A ^ 3 ≤ (c₁ * N ^ (1 + η - 2 * v)) ^ 3 := pow_le_pow_left₀ hA0 hAle 3
  have hX : A * N / V ^ 2 ≤ c₁ * N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) := by
    calc A * N / V ^ 2 = A * N * W ^ (2 * (k + 1)) := by rw [div_eq_mul_one_div, hVsq]
      _ ≤ (c₁ * N ^ (1 + η - 2 * v)) * N * W ^ (2 * (k + 1)) := by gcongr
      _ = _ := by rw [hNa]
  have hY : T * A ^ 3 * N / V ^ 6 ≤ T * (c₁ ^ 3 * N ^ (4 + 3 * η - 6 * v)) * W ^ (6 * (k + 1)) := by
    calc T * A ^ 3 * N / V ^ 6 = T * (A ^ 3 * N) * W ^ (6 * (k + 1)) := by
          rw [div_eq_mul_one_div, hV6]; ring
      _ ≤ T * ((c₁ * N ^ (1 + η - 2 * v)) ^ 3 * N) * W ^ (6 * (k + 1)) := by gcongr
      _ = _ := by rw [hNb]
  have hE1 : 0 ≤ N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) := by positivity
  have hE2 : 0 ≤ T * N ^ (4 + 3 * η - 6 * v) * W ^ (6 * (k + 1)) := by positivity
  calc K₀ * Real.log (2 * T) * (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6)
      ≤ max K₀ 0 * Real.log (2 * T) * (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6) := by
        have hpos : 0 ≤ A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hpos
    _ ≤ max K₀ 0 * Real.log (2 * T) * (c₁ * N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) +
          T * (c₁ ^ 3 * N ^ (4 + 3 * η - 6 * v)) * W ^ (6 * (k + 1))) := by
        gcongr
    _ ≤ max K₀ 0 * (c₁ + c₁ ^ 3) * Real.log (2 * T) *
          (N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) +
            T * N ^ (4 + 3 * η - 6 * v) * W ^ (6 * (k + 1))) := by
        have hm : 0 ≤ max K₀ 0 := le_max_right _ _
        have hc3 : 0 ≤ c₁ ^ 3 := by positivity
        nlinarith [mul_nonneg (mul_nonneg hm hlog) (mul_nonneg hc3 hE1),
          mul_nonneg (mul_nonneg hm hlog) (mul_nonneg hc₁0 hE2)]

end Selberg
