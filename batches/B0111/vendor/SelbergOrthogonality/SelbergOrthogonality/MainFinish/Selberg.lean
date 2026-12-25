module

public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.Boundary.EulerFactor
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.DivisorBound
public import SelbergOrthogonality.MellinGrowth
public import SelbergOrthogonality.MainFinish.LocalExp
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.MainFinish

theorem poly_le_pow (K : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (l : ℕ) (p : ℝ), 2 ≤ p →
      (1 + (l : ℝ)) ^ K ≤ M * p ^ ((l : ℝ) * θ) := by
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = θ * Real.log 2 := ⟨_, rfl⟩
  have hb : 0 < b := hbd ▸ mul_pos hθ (Real.log_pos (by norm_num))
  refine ⟨exp (|K| ^ 2 / b + b), exp_pos _, fun l p hp => ?_⟩
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h1 : (1 + (l : ℝ)) ^ K ≤ (1 + (l : ℝ)) ^ |K| :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self K)
  have h2 := rpow_exp_bound (u := 1 + (l : ℝ)) (by linarith) (abs_nonneg K) hb
  have h3 : exp (b * l) ≤ p ^ ((l : ℝ) * θ) := by
    calc exp (b * l) = (2 : ℝ) ^ ((l : ℝ) * θ) := by
          rw [rpow_def_of_pos (by norm_num), hbd]
          ring_nf
      _ ≤ p ^ ((l : ℝ) * θ) := rpow_le_rpow (by norm_num) hp (by positivity)
  calc (1 + (l : ℝ)) ^ K ≤ (1 + (l : ℝ)) ^ |K| := h1
    _ = (1 + (l : ℝ)) ^ |K| * exp (-b * (1 + l)) * exp (b * (1 + l)) := by
        rw [mul_assoc, ← exp_add]
        simp
    _ ≤ exp (|K| ^ 2 / b) * exp (b * (1 + l)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = exp (|K| ^ 2 / b + b) * exp (b * l) := by
        rw [← exp_add, ← exp_add]
        ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le

theorem eta0_bounds {d : ℕ} (hd : 2 ≤ d) : 0 ≤ eta0 d ∧ eta0 d ≤ 1 / 8 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (200 : ℝ) ≤ 100 * (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have h0 : 0 ≤ tau d := by
    unfold tau
    exact div_nonneg zero_le_one (by linarith)
  have h2 : tau d ≤ 1 / 200 := by
    unfold tau
    exact one_div_le_one_div_of_le (by norm_num) h1
  unfold eta0
  constructor
  · exact div_nonneg h0 (by norm_num)
  · rw [div_le_iff₀ (by norm_num)]
    linarith

theorem constantCoeff_signed (ε : ℤˣ) (A : PowerSeries ℂ) :
    PowerSeries.constantCoeff (signed ε A) = PowerSeries.constantCoeff A := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, signed, PowerSeries.coeff_rescale]
  simp

theorem coeff_zero_inv {Q : PowerSeries ℂ} (h : PowerSeries.constantCoeff Q = 1) :
    PowerSeries.coeff 0 Q⁻¹ = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h, inv_one]

theorem coeff_zero_neg_logSeries (Q : PowerSeries ℂ) :
    PowerSeries.coeff 0 (-logSeries Q) = 0 := by
  simp [logSeries]

theorem derivative_logSeries (Q : PowerSeries ℂ) :
    PowerSeries.derivative (logSeries Q) = Q⁻¹ * PowerSeries.derivative Q := by
  ext n
  rw [PowerSeries.coeff_derivative, logSeries, PowerSeries.coeff_mk,
    ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

theorem inv_recurrence (Q : PowerSeries ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) Q⁻¹ =
      ∑ x ∈ antidiagonal n, ((x.1 + 1 : ℕ) : ℂ) * PowerSeries.coeff (x.1 + 1) (-logSeries Q) *
        PowerSeries.coeff x.2 Q⁻¹ := by
  have h : PowerSeries.derivative Q⁻¹ = PowerSeries.derivative (-logSeries Q) * Q⁻¹ := by
    rw [PowerSeries.derivative_inv', map_neg, derivative_logSeries]
    ring
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hc
  rw [mul_comm, Nat.cast_succ, hc]
  refine sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_derivative]
  push_cast
  ring

theorem coeffBound_le {d : ℕ} {C₀ : ℝ} {p : ℕ} {B : PowerSeries ℂ} (h : CoeffBound d C₀ p B)
    (hp : 1 ≤ p) {l : ℕ} (hl : 1 ≤ l) :
    ‖PowerSeries.coeff l B‖ ≤ |C₀| * (1 + (l : ℝ)) ^ |C₀| * (p : ℝ) ^ (eta0 d * l) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hm0 : 0 ≤ min ((1 + Real.log p) ^ (C₀ * l)) ((p : ℝ) ^ (eta0 d * l)) :=
    le_min (by positivity) (by positivity)
  refine (h l hl).trans (mul_le_mul (mul_le_mul (le_abs_self _)
    (rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      (le_abs_self _)) (by positivity) (abs_nonneg _)) (min_le_right _ _) hm0 (by positivity))

theorem inverseBound_le {C₀ : ℝ} {p : ℕ} {B : PowerSeries ℂ} (h : InverseBound C₀ p B)
    (hp : 1 ≤ p) {l : ℕ} (hl : 1 ≤ l) :
    ‖PowerSeries.coeff l B‖ ≤ |C₀| * (1 + (l : ℝ)) ^ |C₀| * (1 + Real.log p) ^ |C₀| := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hbase : 1 ≤ (1 + (l : ℝ)) * (1 + Real.log p) := by nlinarith
  refine (h l hl).trans ?_
  rw [mul_assoc, ← mul_rpow (by linarith) (by linarith)]
  exact mul_le_mul (le_abs_self _) (rpow_le_rpow_of_exponent_le hbase (le_abs_self _))
    (by positivity) (abs_nonneg _)

theorem eulerCoeff_norm_eq (P : ℕ → PowerSeries ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖eulerCoeff P n‖ = ∏ p ∈ n.primeFactors, ‖PowerSeries.coeff (n.factorization p) (P p)‖ := by
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn, Finsupp.prod, Nat.support_factorization,
    norm_prod]

theorem ramanujan_eulerCoeff {Qs : ℕ → PowerSeries ℂ} {C₀ : ℝ}
    (h0 : ∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (Qs p) = 1)
    (hinv : ∀ p : ℕ, p.Prime → InverseBound C₀ p (Qs p)⁻¹) :
    Ramanujan (eulerCoeff fun p => (Qs p)⁻¹) := by
  intro ε hε
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = |C₀| := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKd ▸ abs_nonneg _
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = ε / (2 * (K + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = max 1 (K * (1 + 1 / η) ^ K) := ⟨_, rfl⟩
  have hB : 1 ≤ B := hBd ▸ le_max_left _ _
  have hBK : K * (1 + 1 / η) ^ K ≤ B := hBd ▸ le_max_right _ _
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = K + Real.logb 2 B := ⟨_, rfl⟩
  have hlb : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB
  have hD : 0 ≤ D := hDd ▸ add_nonneg hK hlb
  have hpp : ∀ p : ℕ, p.Prime → ∀ l : ℕ,
      ‖PowerSeries.coeff l (Qs p)⁻¹‖ ≤ (1 + (l : ℝ)) ^ D * ((p : ℝ) ^ l) ^ (η * K) := by
    intro p hp l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [coeff_zero_inv (h0 p hp)]
      simp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlog : 1 + Real.log p ≤ (1 + 1 / η) * (p : ℝ) ^ η := by
      have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ p) hη
      have h2 : 1 ≤ (p : ℝ) ^ η := one_le_rpow hp1 hη.le
      calc 1 + Real.log p ≤ (p : ℝ) ^ η + (p : ℝ) ^ η / η := add_le_add h2 h1
        _ = _ := by field_simp
    have hl1 : (2 : ℝ) ≤ 1 + l := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hBl : B ≤ (1 + (l : ℝ)) ^ Real.logb 2 B := by
      calc B = (2 : ℝ) ^ Real.logb 2 B :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ _ := rpow_le_rpow (by norm_num) hl1 hlb
    have hX : 0 ≤ (1 + (l : ℝ)) ^ K := by positivity
    have hP : (p : ℝ) ^ (η * K) ≤ ((p : ℝ) ^ l) ^ (η * K) :=
      rpow_le_rpow (by linarith) (le_self_pow₀ hp1 hl.ne') (by positivity)
    have hlogK : (1 + Real.log p) ^ K ≤ (1 + 1 / η) ^ K * (p : ℝ) ^ (η * K) := by
      calc (1 + Real.log p) ^ K ≤ ((1 + 1 / η) * (p : ℝ) ^ η) ^ K :=
            rpow_le_rpow (by linarith) hlog hK
        _ = _ := by rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by linarith)]
    have hi := inverseBound_le (hinv p hp) hp.one_lt.le (l := l) hl
    rw [← hKd] at hi
    calc ‖PowerSeries.coeff l (Qs p)⁻¹‖
        ≤ K * (1 + (l : ℝ)) ^ K * (1 + Real.log p) ^ K := hi
      _ ≤ K * (1 + (l : ℝ)) ^ K * ((1 + 1 / η) ^ K * (p : ℝ) ^ (η * K)) :=
          mul_le_mul_of_nonneg_left hlogK (by positivity)
      _ = (K * (1 + 1 / η) ^ K) * (1 + (l : ℝ)) ^ K * (p : ℝ) ^ (η * K) := by ring
      _ ≤ B * (1 + (l : ℝ)) ^ K * ((p : ℝ) ^ l) ^ (η * K) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBK hX) hP (by positivity) (by positivity)
      _ ≤ (1 + (l : ℝ)) ^ Real.logb 2 B * (1 + (l : ℝ)) ^ K * ((p : ℝ) ^ l) ^ (η * K) := by
          gcongr
      _ = _ := by rw [← rpow_add (by linarith), hDd, add_comm K]
  obtain ⟨B', hB', hdiv⟩ := divisor_bound (ε := ε / (2 * (D + 1))) (by positivity)
  refine ⟨B' ^ D, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (1 + (n.factorization p : ℝ)) := by
    rw [Nat.card_divisors hn]
    push_cast
    exact prod_congr rfl fun _ _ => add_comm _ _
  have hself : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hprod : ‖eulerCoeff (fun p => (Qs p)⁻¹) n‖ ≤
      (n.divisors.card : ℝ) ^ D * (n : ℝ) ^ (η * K) := by
    rw [eulerCoeff_norm_eq _ hn, hcard, hself,
      ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
      ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun p hp => hpp p (Nat.prime_of_mem_primeFactors hp) _
  refine hprod.trans ?_
  have hdn := hdiv n
  have hεD : ε / (2 * (D + 1)) * D ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηK : η * K ≤ ε / 2 := by
    rw [hηd, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc (n.divisors.card : ℝ) ^ D * (n : ℝ) ^ (η * K)
      ≤ (B' * (n : ℝ) ^ (ε / (2 * (D + 1)))) ^ D * (n : ℝ) ^ (η * K) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hdn hD) (by positivity)
    _ = B' ^ D * (n : ℝ) ^ (ε / (2 * (D + 1)) * D + η * K) := by
        rw [mul_rpow hB'.le (by positivity), ← rpow_mul (by positivity), mul_assoc,
          ← rpow_add (by linarith)]
    _ ≤ B' ^ D * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (by positivity)

theorem rpow_le_pow_nat {p θ : ℝ} (hp : 1 ≤ p) (hθ : θ ≤ 1) (n : ℕ) :
    p ^ ((n : ℝ) * θ) ≤ p ^ n := by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hp
    (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem euler_eulerCoeff {Qs : ℕ → PowerSeries ℂ} {C₀ : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (h0 : ∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (Qs p) = 1)
    (hinv : ∀ p : ℕ, p.Prime → InverseBound C₀ p (Qs p)⁻¹)
    (hlog : ∀ p : ℕ, p.Prime → CoeffBound d C₀ p (logSeries (Qs p))) :
    Euler (eulerCoeff fun p => (Qs p)⁻¹) := by
  obtain ⟨he0, he1⟩ := eta0_bounds hd
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = |C₀| := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKd ▸ abs_nonneg _
  obtain ⟨M, hM, hMb⟩ := poly_le_pow K (θ := 1 / 4) (by norm_num)
  refine ⟨1 / 4 + eta0 d, K * M + 1, by linarith, by positivity, fun p hp => ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hvb : ∀ j : ℕ, 0 < j → ‖PowerSeries.coeff j (-logSeries (Qs p))‖ ≤
      (K * M + 1) * (p : ℝ) ^ ((j : ℝ) * (1 / 4 + eta0 d)) := by
    intro j hj
    rw [map_neg, norm_neg]
    have hc := coeffBound_le (hlog p hp) hp.one_lt.le (l := j) hj
    rw [← hKd] at hc
    refine hc.trans ?_
    calc K * (1 + (j : ℝ)) ^ K * (p : ℝ) ^ (eta0 d * j)
        ≤ K * (M * (p : ℝ) ^ ((j : ℝ) * (1 / 4))) * (p : ℝ) ^ (eta0 d * j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb j p hp2) hK)
            (by positivity)
      _ = K * M * (p : ℝ) ^ ((j : ℝ) * (1 / 4 + eta0 d)) := by
          rw [mul_assoc, mul_assoc, ← rpow_add (by linarith)]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hu1 : PowerSeries.coeff 1 (Qs p)⁻¹ = PowerSeries.coeff 1 (-logSeries (Qs p)) := by
    have h := inv_recurrence (Qs p) 0
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton, coeff_zero_inv (h0 p hp)] at h
    simpa using h
  have hc0 : PowerSeries.constantCoeff (Qs p)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, h0 p hp, inv_one]
  refine ⟨fun j => PowerSeries.coeff j (-logSeries (Qs p)), ?_, hvb, fun z hz => ?_⟩
  · show PowerSeries.coeff 1 (-logSeries (Qs p)) = _
    rw [← hu1, ← Boundary.eulerCoeff_prime_pow (fun p => (Qs p)⁻¹) hp hc0 1, pow_one]
  obtain ⟨Cp, hCpd⟩ : ∃ Cp : ℝ, Cp = 1 + K * M + K * M * (1 + Real.log p) ^ K := ⟨_, rfl⟩
  have hu : ∀ n : ℕ, ‖PowerSeries.coeff n (Qs p)⁻¹‖ ≤ Cp * (p : ℝ) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_inv (h0 p hp), hCpd]
      simp only [norm_one, pow_zero, mul_one]
      have : 0 ≤ K * M * (1 + Real.log p) ^ K := by positivity
      nlinarith [mul_nonneg hK hM.le]
    have hi := inverseBound_le (hinv p hp) hp.one_lt.le (l := n) hn
    rw [← hKd] at hi
    refine hi.trans ?_
    have hq := rpow_le_pow_nat hp1 (θ := 1 / 4) (by norm_num) n
    calc K * (1 + (n : ℝ)) ^ K * (1 + Real.log p) ^ K
        ≤ K * (M * (p : ℝ) ^ ((n : ℝ) * (1 / 4))) * (1 + Real.log p) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb n p hp2) hK)
            (by positivity)
      _ ≤ K * (M * (p : ℝ) ^ n) * (1 + Real.log p) ^ K := by gcongr
      _ = K * M * (1 + Real.log p) ^ K * (p : ℝ) ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hCpd]; nlinarith [mul_nonneg hK hM.le])
          (by positivity)
  have hv : ∀ n : ℕ, ‖PowerSeries.coeff n (-logSeries (Qs p))‖ ≤ Cp * (p : ℝ) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_neg_logSeries, norm_zero]
      have : 0 ≤ K * M * (1 + Real.log p) ^ K := by positivity
      rw [hCpd]
      positivity
    refine (hvb n hn).trans ?_
    have hq := rpow_le_pow_nat hp1 (θ := 1 / 4 + eta0 d) (by linarith) n
    calc (K * M + 1) * (p : ℝ) ^ ((n : ℝ) * (1 / 4 + eta0 d)) ≤ (K * M + 1) * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          rw [hCpd]
          have : 0 ≤ K * M * (1 + Real.log p) ^ K := by positivity
          linarith) (by positivity)
  have hpR : (0 : ℝ) < p := by linarith
  have hexp := local_exp hpR hu hv (coeff_zero_inv (h0 p hp)) (coeff_zero_neg_logSeries _)
    (inv_recurrence (Qs p)) hz
  have hzp : ‖z‖ * p < 1 := by
    calc ‖z‖ * p < (p : ℝ)⁻¹ * p := mul_lt_mul_of_pos_right hz hpR
      _ = 1 := inv_mul_cancel₀ hpR.ne'
  have hsum := (geom_summable hpR hv (norm_nonneg z) hzp le_rfl).of_norm
  refine ⟨∑' n, PowerSeries.coeff n (-logSeries (Qs p)) * z ^ n, ?_, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    rw [Finset.sum_range_one, pow_zero, mul_one, coeff_zero_neg_logSeries, sub_zero] at h
    exact h
  · refine hexp.congr_fun fun j => ?_
    rw [Boundary.eulerCoeff_prime_pow _ hp hc0 j]

def locSeries (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) (p : ℕ) : PowerSeries ℂ :=
  if p < L then signed (ε p) (S.A0 p) else S.Q (ε p) p (c p)

theorem localCoeff_eq_locSeries (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) :
    localCoeff S L ε c = eulerCoeff fun p => (locSeries S L ε c p)⁻¹ := by
  unfold localCoeff locSeries
  congr 1
  funext p
  split_ifs <;> rfl

variable {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} {c : ℕ → ℂ}

theorem locSeries_props (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) {p : ℕ} (hp : p.Prime) :
    PowerSeries.constantCoeff (locSeries S L ε c p) = 1 ∧
      InverseBound C₀ p (locSeries S L ε c p)⁻¹ ∧
      CoeffBound d C₀ p (logSeries (locSeries S L ε c p)) := by
  unfold locSeries
  split_ifs with h
  · obtain ⟨-, -, h3, -, h5⟩ := hS.boundA (ε p) p hp
    exact ⟨by rw [constantCoeff_signed, hS.constA p hp], h5, h3⟩
  · have hLp : L ≤ p := not_lt.mp h
    obtain ⟨-, h2, h3⟩ := hS.boundQ (ε p) p (c p) hp (hL.trans hLp) (hc p hp hLp)
    exact ⟨hS.constQ _ _ _ hp (hL.trans hLp) (hc p hp hLp), h3, h2⟩

theorem ramanujan_localCoeff (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) :
    Ramanujan (localCoeff S L ε c) := by
  rw [localCoeff_eq_locSeries]
  exact ramanujan_eulerCoeff (fun p hp => (locSeries_props hS hL ε hc hp).1)
    (fun p hp => (locSeries_props hS hL ε hc hp).2.1)

theorem localCoeff_one (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) :
    localCoeff S L ε c 1 = 1 := by
  rw [localCoeff_eq_locSeries]
  exact Boundary.eulerCoeff_one_apply _

theorem selbergClass_localCoeff (hd : 2 ≤ d) (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L)
    (ε : ℕ → ℤˣ) (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (hcont : Continuation (localCoeff S L ε c) A m g) :
    SelbergClass (localCoeff S L ε c) := by
  have hR := ramanujan_localCoeff hS hL ε hc
  have hE : Euler (localCoeff S L ε c) := by
    rw [localCoeff_eq_locSeries]
    exact euler_eulerCoeff hd (fun p hp => (locSeries_props hS hL ε hc hp).1)
      (fun p hp => (locSeries_props hS hL ε hc hp).2.1)
      (fun p hp => (locSeries_props hS hL ε hc hp).2.2)
  have hM : (localCoeff S L ε c).IsMultiplicative := by
    rw [localCoeff_eq_locSeries]
    exact Boundary.eulerCoeff_isMultiplicative _
  exact ⟨localCoeff_one S L ε c, hR, Member.globalEuler ⟨hM, hR, hE, ⟨A, m, g, hcont⟩⟩,
    A, m, g, hcont⟩

end Selberg.MainFinish
