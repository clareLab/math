module

public import B0111.LocalFactor
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset

def inverseRootPowerSum (q : ℕ) (n : ℕ) : ℂ :=
  ((((q : ℝ) ^ (3 / 4 : ℝ)) ^ n : ℝ) : ℂ) + ((((q : ℝ) ^ (1 / 4 : ℝ)) ^ n : ℝ) : ℂ)

def pairSequence (q : ℕ) (F : ℕ → ℕ) (e : ℕ → ℂ) (n : ℕ) : ℂ × ℂ :=
  unimodularPair ((-inverseRootPowerSum q n - ∑ d ∈ n.properDivisors.attach,
      ((d : ℕ) : ℂ) * F d * powerSum (pairSequence q F e d) (n / d) - e n) / (n * F n))
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.2).2

theorem pairSequence_eq (q : ℕ) (F : ℕ → ℕ) (e : ℕ → ℂ) (n : ℕ) :
    pairSequence q F e n = unimodularPair ((-inverseRootPowerSum q n - ∑ d ∈ n.properDivisors,
      (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d) - e n) / (n * F n)) := by
  rw [pairSequence, sum_attach n.properDivisors
    fun d => (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)]

theorem sum_Icc_pow_add_two_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Icc 1 m, q ^ d + 2 ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ]
    have : 0 ≤ q ^ m := by positivity
    nlinarith

theorem sqrt_two_ge : (1.414 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1.414 : ℝ) = Real.sqrt (1.414 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem rpow_quarter_pow_four {q : ℝ} (hq : 0 ≤ q) : (q ^ (1 / 4 : ℝ)) ^ 4 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

theorem rpow_three_quarters {q : ℝ} (hq : 0 ≤ q) : q ^ (3 / 4 : ℝ) = (q ^ (1 / 4 : ℝ)) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

theorem inverseRootPowerSum_bound_aux_one {b : ℝ} (hb : 1 ≤ b) : b ^ 3 + b ≤ 2.828 * b ^ 4 := by
  nlinarith [pow_le_pow_right₀ hb (by norm_num : 3 ≤ 4), pow_le_pow_right₀ hb (by norm_num : 1 ≤ 4)]

theorem inverseRootPowerSum_bound_aux_two {Z : ℝ} (hZ : 1.414 ≤ Z) :
    Z ^ 3 + Z ≤ 2.828 * (Z ^ 4 - 2 * Z ^ 2 + 2) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ Z = 1.414 + t := ⟨Z - 1.414, by linarith, by ring⟩
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

theorem inverseRootPowerSum_bound_aux_three {q x y : ℝ} (hq : 2 ≤ q) (hx : x * 1.68 ≤ q ^ 3)
    (hy : y * 1.189 ≤ q) : x + y + 4 * (2 * q - 2) ≤ 2.828 * (q ^ 3 - 2 * q + 2) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ q = 2 + t := ⟨q - 2, by linarith, by ring⟩
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3]

theorem inverseRootPowerSum_bound_aux_four {q : ℝ} (hq : 2 ≤ q) :
    q ^ 3 + q + 4 * (2 * q - 2) + 4 ≤ 2.828 * (q ^ 4 - 2 * q ^ 2 + 2) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ q = 2 + t := ⟨q - 2, by linarith, by ring⟩
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

theorem inverseRootPowerSum_bound_aux_large {Z A B E : ℝ} (hZ : 2.378 ≤ Z) (hA : A ≤ Z ^ 2)
    (hB : B ≤ Z ^ 2) (hE : E ≤ 4) :
    Z ^ 3 + Z + 4 * (2 * A - 2) + E ≤ 2.828 * (Z ^ 4 - 2 * B + 2) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ Z = 2.378 + t := ⟨Z - 2.378, by linarith, by ring⟩
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

theorem inverseRootPowerSum_add_le {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    ((q : ℝ) ^ (3 / 4 : ℝ)) ^ n + ((q : ℝ) ^ (1 / 4 : ℝ)) ^ n +
        4 * (2 * (q : ℝ) ^ (n / 3) - 2) + (if 4 ∣ n then 4 else 0) ≤
      2 * Real.sqrt 2 * ((q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by linarith
  set b := (q : ℝ) ^ (1 / 4 : ℝ) with hb
  have hb0 : 0 ≤ b := by positivity
  have hb4 : b ^ 4 = q := rpow_quarter_pow_four hq0
  rw [rpow_three_quarters hq0, ← hb]
  have hb1 : 1.189 ≤ b := by
    by_contra h
    replace h := lt_of_not_ge h
    have : b ^ 4 < 1.189 ^ 4 := pow_lt_pow_left₀ h hb0 (by norm_num)
    nlinarith
  have hs := sqrt_two_ge
  have hBpos : 0 < (q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2 := by
    have h1 : (q : ℝ) ^ (n / 2) * 2 ≤ (q : ℝ) ^ n := by
      have : (q : ℝ) ^ (n / 2) * q ≤ (q : ℝ) ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [pow_nonneg hq0 (n / 2)]
    linarith
  suffices h : ((b ^ 3) ^ n + b ^ n + 4 * (2 * (q : ℝ) ^ (n / 3) - 2) +
      (if 4 ∣ n then 4 else 0)) ≤ 2.828 * ((q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2) by
    refine h.trans (mul_le_mul_of_nonneg_right (by linarith) hBpos.le)
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | rfl | h5
  · have key := inverseRootPowerSum_bound_aux_one (by linarith : (1 : ℝ) ≤ b)
    norm_num
    linarith
  · have hZ : 1.414 ≤ b ^ 2 := by nlinarith
    have key := inverseRootPowerSum_bound_aux_two hZ
    have hq2 : (q : ℝ) ^ 2 = b ^ 8 := by rw [← hb4]; ring
    norm_num
    nlinarith
  · have h9 : (b ^ 3) ^ 3 * 1.68 ≤ (q : ℝ) ^ 3 := by
      have hb3 : 1.68 ≤ b ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.189) hb1 3)
      have e : (q : ℝ) ^ 3 = (b ^ 4) ^ 3 := by rw [hb4]
      rw [e]
      nlinarith [mul_nonneg (pow_nonneg hb0 9) (by linarith : (0 : ℝ) ≤ b ^ 3 - 1.68)]
    have h3 : b ^ 3 * 1.189 ≤ (q : ℝ) := by
      rw [← hb4]
      have : 0 ≤ b ^ 3 := by positivity
      nlinarith
    have key := inverseRootPowerSum_bound_aux_three hq' h9 h3
    norm_num
    linarith
  · have key := inverseRootPowerSum_bound_aux_four hq'
    have hq3 : (q : ℝ) ^ 3 = (b ^ 3) ^ 4 := by rw [← hb4]; ring
    norm_num
    nlinarith
  · set Z := b ^ n with hZ
    have hb1' : (1 : ℝ) ≤ b := by linarith
    have hZ4 : Z ^ 4 = (q : ℝ) ^ n := by rw [hZ, ← pow_mul, mul_comm, pow_mul, hb4]
    have hZ32 : 32 ≤ Z ^ 4 := by
      rw [hZ4]
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ (q : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hq' 5
        _ ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) h5
    have hZ0 : 0 ≤ Z := by positivity
    have hZ1 : 2.378 ≤ Z := by
      by_contra h
      replace h := lt_of_not_ge h
      have : Z ^ 4 < 2.378 ^ 4 := pow_lt_pow_left₀ h hZ0 (by norm_num)
      nlinarith
    have hpow : ∀ m : ℕ, 4 * m ≤ 2 * n → (q : ℝ) ^ m ≤ Z ^ 2 := fun m hm => by
      rw [← hb4, ← pow_mul, hZ, ← pow_mul]
      exact pow_le_pow_right₀ hb1' (by omega)
    have h3 := hpow (n / 3) (by omega)
    have h2 := hpow (n / 2) (by omega)
    have e1 : (b ^ 3) ^ n = Z ^ 3 := by rw [hZ, ← pow_mul, ← pow_mul, mul_comm]
    rw [e1, ← hZ4]
    have he : (if 4 ∣ n then (4 : ℝ) else 0) ≤ 4 := by split_ifs <;> norm_num
    exact inverseRootPowerSum_bound_aux_large hZ1 h3 h2 he

variable {q : ℕ} {F : ℕ → ℕ} {e : ℕ → ℂ}

theorem mul_le_of_sum_divisors (hF : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = q ^ n) {d : ℕ}
    (hd : 0 < d) : d * F d ≤ q ^ d := by
  rw [← hF d hd]
  exact single_le_sum (f := fun d => d * F d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self d hd.ne')

theorem le_div_two_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) : d ≤ n / 2 := by
  obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨k, rfl⟩ := hdn
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases k with _ | _ | k
  · simp at hlt
  · simp at hlt
  · nlinarith

theorem norm_pairSequence_fst (q : ℕ) (F : ℕ → ℕ) (e : ℕ → ℂ) (n : ℕ) :
    ‖(pairSequence q F e n).1‖ = 1 := by
  rw [pairSequence_eq]
  exact norm_unimodularPair_fst _

theorem norm_pairSequence_snd (q : ℕ) (F : ℕ → ℕ) (e : ℕ → ℂ) (n : ℕ) :
    ‖(pairSequence q F e n).2‖ = 1 := by
  rw [pairSequence_eq]
  exact norm_unimodularPair_snd _

theorem card_mul_ge (hq : 2 ≤ q) (hF : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = q ^ n) {n : ℕ}
    (hn : 0 < n) : (q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2 ≤ (n : ℝ) * F n := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsum := hF n hn
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert (by simp)] at hsum
  have hsum' : (n : ℝ) * F n + ∑ d ∈ n.properDivisors, (d : ℝ) * F d = (q : ℝ) ^ n := by
    exact_mod_cast hsum
  have hle : ∑ d ∈ n.properDivisors, (d : ℝ) * F d ≤ ∑ d ∈ Icc 1 (n / 2), (q : ℝ) ^ d := by
    refine (sum_le_sum fun (d : ℕ) hd => (show (d : ℝ) * F d ≤ (q : ℝ) ^ d by
      exact_mod_cast mul_le_of_sum_divisors hF
        (Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd)))).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
    rw [mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd),
      le_div_two_of_mem_properDivisors hd⟩
  have := sum_Icc_pow_add_two_le hq' (n / 2)
  linarith

theorem norm_properDivisors_sum_le (hq : 2 ≤ q)
    (hF : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = q ^ n) (n : ℕ) :
    ‖∑ d ∈ n.properDivisors, (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)‖ ≤
      4 * (2 * (q : ℝ) ^ (n / 3) - 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpt : ∀ d ∈ n.properDivisors,
      ‖(d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)‖ ≤
        if d ≤ n / 3 then 4 * (q : ℝ) ^ d else 0 := by
    intro d hd
    obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd)
    have hnorm : ‖(d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)‖ =
        (d * F d : ℝ) * ‖powerSum (pairSequence q F e d) (n / d)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnorm]
    have hk : 2 ≤ n / d := by
      obtain ⟨k, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left _ hd0]
      rcases k with _ | _ | k
      · simp at hlt
      · simp at hlt
      · omega
    by_cases h2 : n / d = 2
    · rw [h2, powerSum_two, norm_zero, mul_zero]
      split_ifs <;> positivity
    · have h3 : d ≤ n / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        obtain ⟨k, hk'⟩ := hdn
        rw [hk', Nat.mul_div_cancel_left _ hd0] at hk h2
        rw [hk']
        have : 3 ≤ k := by omega
        nlinarith
      simp only [h3, ↓reduceIte]
      have hP := norm_powerSum_le (norm_pairSequence_fst q F e d) (norm_pairSequence_snd q F e d)
        (n / d)
      have hdF : (d * F d : ℝ) ≤ (q : ℝ) ^ d := by
        exact_mod_cast mul_le_of_sum_divisors hF hd0
      calc (d * F d : ℝ) * ‖powerSum (pairSequence q F e d) (n / d)‖ ≤ (q : ℝ) ^ d * 4 :=
            mul_le_mul hdF hP (norm_nonneg _) (by positivity)
        _ = 4 * (q : ℝ) ^ d := by ring
  calc ‖∑ d ∈ n.properDivisors, (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)‖ ≤
        ∑ d ∈ n.properDivisors, ‖(d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ n.properDivisors, if d ≤ n / 3 then 4 * (q : ℝ) ^ d else 0 := sum_le_sum hpt
    _ = ∑ d ∈ n.properDivisors.filter (· ≤ n / 3), 4 * (q : ℝ) ^ d := (sum_filter _ _).symm
    _ ≤ ∑ d ∈ Icc 1 (n / 3), 4 * (q : ℝ) ^ d := by
        refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
        rw [mem_filter] at hd
        rw [mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd.1), hd.2⟩
    _ = 4 * ∑ d ∈ Icc 1 (n / 3), (q : ℝ) ^ d := by rw [mul_sum]
    _ ≤ 4 * (2 * (q : ℝ) ^ (n / 3) - 2) := by
        have := sum_Icc_pow_add_two_le hq' (n / 3)
        linarith

theorem pairSequence_powerSum (hq : 2 ≤ q) (hF : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = q ^ n)
    (he : ∀ n, ‖e n‖ ≤ if 4 ∣ n then 4 else 0) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d) + e n =
      -inverseRootPowerSum q n := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set R := ∑ d ∈ n.properDivisors, (d : ℂ) * F d * powerSum (pairSequence q F e d) (n / d)
    with hR
  set t := (-inverseRootPowerSum q n - R - e n) / (n * F n) with ht
  have hB := card_mul_ge hq hF hn
  have hBpos : 0 < (q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2 := by
    have h1 : (q : ℝ) ^ (n / 2) * 2 ≤ (q : ℝ) ^ n := by
      have : (q : ℝ) ^ (n / 2) * q ≤ (q : ℝ) ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) (n / 2)]
    linarith
  have hnF : (0 : ℝ) < n * F n := hBpos.trans_le hB
  have hnF' : ((n : ℂ) * F n) ≠ 0 := by
    have : ((n * F n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnF.ne'
    exact_mod_cast this
  have hγ : ‖inverseRootPowerSum q n‖ ≤
      ((q : ℝ) ^ (3 / 4 : ℝ)) ^ n + ((q : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have ht2 : ‖t‖ ≤ 2 * Real.sqrt 2 := by
    rw [ht, norm_div]
    have hden : ‖(n : ℂ) * F n‖ = n * F n := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hden, div_le_iff₀ hnF]
    have hnum : ‖-inverseRootPowerSum q n - R - e n‖ ≤
        ‖inverseRootPowerSum q n‖ + ‖R‖ + ‖e n‖ := by
      calc ‖-inverseRootPowerSum q n - R - e n‖ ≤ ‖-inverseRootPowerSum q n - R‖ + ‖e n‖ :=
            norm_sub_le _ _
        _ ≤ ‖-inverseRootPowerSum q n‖ + ‖R‖ + ‖e n‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖inverseRootPowerSum q n‖ + ‖R‖ + ‖e n‖ := by rw [norm_neg]
    have hRb := norm_properDivisors_sum_le (e := e) hq hF n
    have hnum' := inverseRootPowerSum_add_le hq hn
    have hs : 0 ≤ 2 * Real.sqrt 2 := by positivity
    calc ‖-inverseRootPowerSum q n - R - e n‖ ≤ ‖inverseRootPowerSum q n‖ + ‖R‖ + ‖e n‖ := hnum
      _ ≤ ((q : ℝ) ^ (3 / 4 : ℝ)) ^ n + ((q : ℝ) ^ (1 / 4 : ℝ)) ^ n +
          4 * (2 * (q : ℝ) ^ (n / 3) - 2) + (if 4 ∣ n then 4 else 0) := by
          linarith [he n]
      _ ≤ 2 * Real.sqrt 2 * ((q : ℝ) ^ n - 2 * (q : ℝ) ^ (n / 2) + 2) := hnum'
      _ ≤ 2 * Real.sqrt 2 * (n * F n) := mul_le_mul_of_nonneg_left hB hs
  have hpair : pairSequence q F e n = unimodularPair t := by
    rw [pairSequence_eq]
  have h1 : powerSum (pairSequence q F e n) 1 = t := by
    rw [hpair, powerSum_one, one_add_I_mul_unimodularPair ht2]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hF0 : (F n : ℂ) ≠ 0 := fun h => hnF' (by rw [h, mul_zero])
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert (by simp), Nat.div_self hn, h1, ← hR, ht]
  have key : (n : ℂ) * F n * ((-inverseRootPowerSum q n - R - e n) / (n * F n)) =
      -inverseRootPowerSum q n - R - e n := by
    field_simp
  rw [key]
  ring

end B0111
