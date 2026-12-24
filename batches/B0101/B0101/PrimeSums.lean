module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

namespace B0101

open Finset Filter Real

theorem sum_Ioc_two_pow_eq (f : ℕ → ℝ) (j1 : ℕ) :
    ∀ j2, j1 ≤ j2 → ∑ p ∈ Ioc (2 ^ j1) (2 ^ j2), f p =
      ∑ j ∈ Ico j1 j2, ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)), f p := by
  intro j2 hj
  induction j2, hj using Nat.le_induction with
  | base => simp
  | succ j2 hj ih =>
    rw [← sum_Ioc_consecutive f (Nat.pow_le_pow_right two_pos hj)
      (Nat.pow_le_pow_right two_pos (Nat.le_succ j2)), ih, sum_Ico_succ_top hj]

theorem sum_inv_prime_Ioc_two_pow_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ Ioc (2 ^ k) (2 ^ (k + 1)) with p.Prime, ((p : ℕ) : ℝ)⁻¹ ≤ 4 / k := by
  set F := {p ∈ Ioc (2 ^ k) (2 ^ (k + 1)) | p.Prime}
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have h1 : ∀ p ∈ F, (k : ℝ) * log 2 ≤ log p := by
    intro p hp
    have hp1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast hp1.le
    rw [← log_pow]
    exact log_le_log (by positivity) this
  have h2 : ∑ p ∈ F, log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => log_natCast_nonneg p)
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨hp2.pos, (mem_Ioc.1 hp1).2⟩, hp2⟩
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hcard : (#F : ℝ) * ((k : ℝ) * log 2) ≤ 2 * log 2 * 2 ^ (k + 1) := by
    calc (#F : ℝ) * ((k : ℝ) * log 2) = ∑ p ∈ F, (k : ℝ) * log 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ F, log (p : ℝ) := sum_le_sum h1
      _ ≤ _ := h2.trans h3
      _ = 2 * log 2 * 2 ^ (k + 1) := by rw [hlog4]; push_cast; ring
  have hcard' : (#F : ℝ) * k ≤ 2 * 2 ^ (k + 1) := by
    have := hcard
    nlinarith
  have hsum : ∑ p ∈ F, (p : ℝ)⁻¹ ≤ #F * ((2 : ℝ) ^ k)⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hp1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast hp1.le
    exact inv_anti₀ (by positivity) this
  refine hsum.trans ?_
  rw [le_div_iff₀ (by linarith)]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc (#F : ℝ) * ((2 : ℝ) ^ k)⁻¹ * k = (#F * k) * ((2 : ℝ) ^ k)⁻¹ := by ring
    _ ≤ (2 * 2 ^ (k + 1)) * ((2 : ℝ) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 4 := by
        rw [pow_succ]
        field_simp; ring

theorem sum_inv_prime_le (X : ℕ) :
    ∑ p ∈ Ioc 0 X with p.Prime, (p : ℝ)⁻¹ ≤ 1 / 2 + 4 * (1 + log (Nat.log 2 X)) := by
  set k0 := Nat.log 2 X
  set f : ℕ → ℝ := fun p => if p.Prime then (p : ℝ)⁻¹ else 0 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    split_ifs <;> positivity
  have hX : X < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  rw [sum_filter]
  change ∑ p ∈ Ioc 0 X, f p ≤ _
  have e1 : ∑ p ∈ Ioc 0 X, f p ≤ ∑ p ∈ Ioc 0 (2 ^ (k0 + 1)), f p :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hX.le) (fun p _ _ => hf0 p)
  have e2 : ∑ p ∈ Ioc 0 (2 ^ (k0 + 1)), f p =
      ∑ p ∈ Ioc 0 (2 ^ 1), f p + ∑ p ∈ Ioc (2 ^ 1) (2 ^ (k0 + 1)), f p :=
    (sum_Ioc_consecutive f (Nat.zero_le _) (Nat.pow_le_pow_right two_pos (by omega))).symm
  have e3 : ∑ p ∈ Ioc 0 (2 ^ 1), f p = 1 / 2 := by
    rw [show Ioc 0 (2 ^ 1) = ({1, 2} : Finset ℕ) by decide, sum_pair (by norm_num)]
    simp [hf, Nat.not_prime_one, Nat.prime_two]
  rw [e2, e3, sum_Ioc_two_pow_eq f 1 (k0 + 1) (by omega)] at e1
  have e5 : ∑ j ∈ Ico 1 (k0 + 1), ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)), f p ≤
      ∑ j ∈ Ico 1 (k0 + 1), 4 * (j : ℝ)⁻¹ := by
    refine sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Ico.1 hj).1
    have h := sum_inv_prime_Ioc_two_pow_le j hj1
    rw [sum_filter] at h
    calc ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)), f p ≤ 4 / (j : ℝ) := h
      _ = 4 * (j : ℝ)⁻¹ := div_eq_mul_inv _ _
  have e6 : ∑ j ∈ Ico 1 (k0 + 1), 4 * (j : ℝ)⁻¹ ≤ 4 * (1 + log k0) := by
    rw [← mul_sum, Finset.Ico_add_one_right_eq_Icc]
    have h := harmonic_le_one_add_log k0
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    linarith
  linarith

theorem log_sub_log_le_sum_inv (j1 : ℕ) :
    ∀ j2, j1 ≤ j2 →
      log ((j2 : ℝ) + 1) - log ((j1 : ℝ) + 1) ≤ ∑ j ∈ Ico j1 j2, ((j : ℝ) + 1)⁻¹ := by
  intro j2 hj
  induction j2, hj using Nat.le_induction with
  | base => simp
  | succ j2 hj ih =>
    rw [sum_Ico_succ_top hj]
    have hpos : (0 : ℝ) < (j2 : ℝ) + 1 := by positivity
    have h := log_le_sub_one_of_pos (x := ((j2 : ℝ) + 2) / ((j2 : ℝ) + 1)) (by positivity)
    rw [log_div (by positivity) hpos.ne'] at h
    have e : ((j2 : ℝ) + 2) / ((j2 : ℝ) + 1) - 1 = ((j2 : ℝ) + 1)⁻¹ := by
      field_simp; ring
    rw [e] at h
    push_cast
    have e2 : (j2 : ℝ) + 1 + 1 = (j2 : ℝ) + 2 := by ring
    rw [e2]
    linarith

theorem eventually_sum_inv_prime_block_ge (m : ℕ) [NeZero m] :
    ∀ᶠ j : ℕ in atTop, ((Nat.totient m : ℝ)⁻¹ / 2) * ((j : ℝ) + 1)⁻¹ ≤
      ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)) with p.Prime ∧ p ≡ 1 [MOD m], (p : ℝ)⁻¹ := by
  set c : ℝ := ((Nat.totient m : ℕ) : ℝ)⁻¹ with hc
  have hcpos : 0 < c := by
    rw [hc]
    have : 0 < Nat.totient m := Nat.totient_pos.2 (NeZero.pos m)
    positivity
  set primeCount : ℝ → ℕ := fun x => #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ 1 [MOD m]} with hprimeCount
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := m) (a := 1)
    (Nat.coprime_one_left m)
  have hev : ∀ᶠ x : ℝ in atTop,
      (primeCount x : ℝ) * Real.log x / x ∈ Set.Ioo (19 / 20 * c) (21 / 20 * c) :=
    ht (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hA := h2.eventually hev
  have hB : ∀ᶠ j : ℕ in atTop, (primeCount ((2 : ℝ) ^ (j + 1)) : ℝ) * Real.log ((2 : ℝ) ^ (j + 1)) /
      (2 : ℝ) ^ (j + 1) ∈ Set.Ioo (19 / 20 * c) (21 / 20 * c) :=
    (tendsto_add_atTop_nat 1).eventually hA
  filter_upwards [hA, hB, eventually_ge_atTop 20] with j hj hj1 hj20
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog2' : log 2 < 0.6931471808 := log_two_lt_d9
  have hjR : (20 : ℝ) ≤ j := by exact_mod_cast hj20
  have hpow : ∀ i : ℕ, ⌊(2 : ℝ) ^ i⌋₊ = 2 ^ i := fun i => by
    rw [show ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hl : ∀ i : ℕ, Real.log ((2 : ℝ) ^ i) = i * log 2 := fun i => log_pow 2 i
  have hu := hj.2
  have hlo := hj1.1
  rw [hl, div_lt_iff₀ (by positivity)] at hu
  rw [hl, lt_div_iff₀ (by positivity)] at hlo
  simp only [hprimeCount, hpow] at hu hlo
  set A := (#{p ∈ Ioc 0 (2 ^ j) | p.Prime ∧ p ≡ 1 [MOD m]} : ℝ) with hA'
  set A1 := (#{p ∈ Ioc 0 (2 ^ (j + 1)) | p.Prime ∧ p ≡ 1 [MOD m]} : ℝ) with hA1
  set Cb := (#{p ∈ Ioc (2 ^ j) (2 ^ (j + 1)) | p.Prime ∧ p ≡ 1 [MOD m]} : ℝ) with hCb
  have hsplit : A1 = A + Cb := by
    rw [hA1, hA', hCb]
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.pow_le_pow_right two_pos (Nat.le_succ j)),
      filter_union, card_union_of_disjoint]
    · push_cast
      ring
    · exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hjpos : (0 : ℝ) < j := by linarith
  have hcount : 79 / 100 * c * 2 ^ j / log 2 * ((j : ℝ) + 1)⁻¹ ≤ Cb := by
    have e1 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e1] at hlo
    push_cast at hu hlo
    have hA1ge : 19 / 20 * c * (2 * 2 ^ j) / (((j : ℝ) + 1) * log 2) < A1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hAle : A < 21 / 20 * c * 2 ^ j / ((j : ℝ) * log 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hjj : (j : ℝ) + 1 ≤ 21 / 20 * j := by linarith
    have key : 21 / 20 * c * 2 ^ j / ((j : ℝ) * log 2) ≤
        (21 / 20) * (21 / 20) * c * 2 ^ j / (((j : ℝ) + 1) * log 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hc2 : 0 ≤ c * 2 ^ j * log 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hjj hc2]
    have e2 : 79 / 100 * c * 2 ^ j / log 2 * ((j : ℝ) + 1)⁻¹ ≤
        19 / 20 * c * (2 * 2 ^ j) / (((j : ℝ) + 1) * log 2) -
          (21 / 20) * (21 / 20) * c * 2 ^ j / (((j : ℝ) + 1) * log 2) := by
      have hden : (0 : ℝ) < ((j : ℝ) + 1) * log 2 := by positivity
      rw [← sub_div, le_div_iff₀ hden]
      have e : 79 / 100 * c * 2 ^ j / log 2 * ((j : ℝ) + 1)⁻¹ * (((j : ℝ) + 1) * log 2) =
          79 / 100 * c * 2 ^ j := by
        field_simp
      rw [e]
      have : 0 ≤ c * 2 ^ j := by positivity
      nlinarith
    linarith
  have hsum : Cb * ((2 : ℝ) ^ (j + 1))⁻¹ ≤
      ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)) with p.Prime ∧ p ≡ 1 [MOD m], (p : ℝ)⁻¹ := by
    rw [hCb, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hp1 := (mem_Ioc.1 (mem_filter.1 hp).1).2
    have hp0 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have : (p : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast hp1
    have hp0' : (0 : ℝ) < p := by
      have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp0
      exact_mod_cast this
    exact inv_anti₀ hp0' this
  refine le_trans ?_ hsum
  have e3 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [e3]
  have hj1 : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  have e4 : 79 / 100 * c * 2 ^ j / log 2 * ((j : ℝ) + 1)⁻¹ * (2 * 2 ^ j)⁻¹ =
      (79 / 200 / log 2) * (c * ((j : ℝ) + 1)⁻¹) := by
    field_simp; ring
  have h79 : 1 / 2 ≤ 79 / 200 / log 2 := by
    rw [le_div_iff₀ hlog2]
    linarith
  calc c / 2 * ((j : ℝ) + 1)⁻¹ = 1 / 2 * (c * ((j : ℝ) + 1)⁻¹) := by ring
    _ ≤ (79 / 200 / log 2) * (c * ((j : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_right h79 (mul_nonneg hcpos.le hj1.le)
    _ = 79 / 100 * c * 2 ^ j / log 2 * ((j : ℝ) + 1)⁻¹ * (2 * 2 ^ j)⁻¹ := e4.symm
    _ ≤ Cb * (2 * 2 ^ j)⁻¹ := mul_le_mul_of_nonneg_right hcount (by positivity)

theorem eventually_sum_inv_prime_Ioc_pow_ge (m : ℕ) [NeZero m] (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ B : ℕ in atTop, ((Nat.totient m : ℝ)⁻¹ / 2) * log ((d : ℝ) / 2) ≤
      ∑ p ∈ Ioc (B ^ 2) (B ^ (2 * d)) with p.Prime ∧ p ≡ 1 [MOD m], (p : ℝ)⁻¹ := by
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (eventually_sum_inv_prime_block_ge m)
  set c : ℝ := ((Nat.totient m : ℕ) : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine eventually_atTop.2 ⟨2 ^ (j0 + 2), fun B hB => ?_⟩
  have hB0 : B ≠ 0 := by
    have : 0 < 2 ^ (j0 + 2) := by positivity
    omega
  set k := Nat.log 2 B with hk
  have hk0 : j0 + 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) hB
  have hBk : 2 ^ k ≤ B := Nat.pow_log_le_self 2 hB0
  have hBk1 : B < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  set f : ℕ → ℝ := fun p => if p.Prime ∧ p ≡ 1 [MOD m] then (p : ℝ)⁻¹ else 0 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    split_ifs <;> positivity
  have hdk : 2 * k + 2 ≤ 2 * d * k := by nlinarith
  have hsub : Ioc (2 ^ (2 * k + 2)) (2 ^ (2 * d * k)) ⊆ Ioc (B ^ 2) (B ^ (2 * d)) := by
    apply Ioc_subset_Ioc
    · calc B ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hBk1.le 2
        _ = 2 ^ (2 * k + 2) := by ring
    · calc 2 ^ (2 * d * k) = (2 ^ k) ^ (2 * d) := by ring
        _ ≤ B ^ (2 * d) := Nat.pow_le_pow_left hBk _
  rw [sum_filter]
  change _ ≤ ∑ p ∈ Ioc (B ^ 2) (B ^ (2 * d)), f p
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p))
  rw [sum_Ioc_two_pow_eq f _ _ hdk]
  have hblock : ∀ j ∈ Ico (2 * k + 2) (2 * d * k),
      c / 2 * ((j : ℝ) + 1)⁻¹ ≤ ∑ p ∈ Ioc (2 ^ j) (2 ^ (j + 1)), f p := by
    intro j hj
    have := hj0 j (by have := (mem_Ico.1 hj).1; omega)
    rw [sum_filter] at this
    exact this
  refine le_trans ?_ (sum_le_sum hblock)
  rw [← mul_sum]
  have hlog := log_sub_log_le_sum_inv (2 * k + 2) (2 * d * k) hdk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio : (d : ℝ) / 2 ≤ (((2 * d * k : ℕ) : ℝ) + 1) / (((2 * k + 2 : ℕ) : ℝ) + 1) := by
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hlog2 : log ((d : ℝ) / 2) ≤
      log (((2 * d * k : ℕ) : ℝ) + 1) - log (((2 * k + 2 : ℕ) : ℝ) + 1) := by
    rw [← log_div (by positivity) (by positivity)]
    exact log_le_log (by positivity) hratio
  exact mul_le_mul_of_nonneg_left (hlog2.trans hlog) (by positivity)

end B0101
