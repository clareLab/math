module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0206.Base

open Finset Polynomial
open scoped Nat

variable {A : Type*} [Ring A] [Algebra ℝ A]

noncomputable def nilpotentExp (a : A) : A :=
  ∑ i ∈ range (nilpotencyClass a), ((i ! : ℝ)⁻¹) • a ^ i

noncomputable def nilpotentLog (a : A) : A :=
  ∑ i ∈ range (nilpotencyClass a), ((-1 : ℝ) ^ i / (i + 1)) • a ^ (i + 1)

theorem sum_range_eq_of_le {M : Type*} [AddCommMonoid M] {f : ℕ → M} {m k : ℕ} (hmk : m ≤ k)
    (hf : ∀ i, m ≤ i → f i = 0) : ∑ i ∈ range m, f i = ∑ i ∈ range k, f i := by
  rw [← Finset.sum_range_add_sum_Ico f hmk,
    Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_Ico.1 hi).1), add_zero]

theorem nilpotentExp_eq_sum {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentExp a = ∑ i ∈ range k, ((i ! : ℝ)⁻¹) • a ^ i :=
  sum_range_eq_of_le (csInf_le' h) fun i hi => by
    rw [pow_eq_zero_of_le hi (pow_nilpotencyClass ⟨k, h⟩), smul_zero]

theorem nilpotentLog_eq_sum {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentLog a = ∑ i ∈ range k, ((-1 : ℝ) ^ i / (i + 1)) • a ^ (i + 1) :=
  sum_range_eq_of_le (csInf_le' h) fun i hi => by
    rw [pow_eq_zero_of_le (by omega) (pow_nilpotencyClass ⟨k, h⟩), smul_zero]

theorem nilpotentExp_add_of_commute {a b : A} (h₁ : Commute a b) (h₂ : IsNilpotent a)
    (h₃ : IsNilpotent b) : nilpotentExp (a + b) = nilpotentExp a * nilpotentExp b := by
  obtain ⟨n₁, hn₁⟩ := h₂
  obtain ⟨n₂, hn₂⟩ := h₃
  let N := n₁ ⊔ n₂
  have h₄ : a ^ (N + 1) = 0 := pow_eq_zero_of_le (by omega) hn₁
  have h₅ : b ^ (N + 1) = 0 := pow_eq_zero_of_le (by omega) hn₂
  rw [nilpotentExp_eq_sum (k := 2 * N + 1)
    (Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h₁ h₄ h₅ (by lia)),
    nilpotentExp_eq_sum h₄, nilpotentExp_eq_sum h₅]
  set R2N := range (2 * N + 1) with hR2N
  set RN := range (N + 1) with hRN
  have s₁ := by
    calc ∑ i ∈ R2N, (i ! : ℝ)⁻¹ • (a + b) ^ i
        = ∑ i ∈ R2N, (i ! : ℝ)⁻¹ • ∑ j ∈ range (i + 1), a ^ j * b ^ (i - j) * i.choose j := ?_
      _ = ∑ i ∈ R2N, (∑ j ∈ range (i + 1),
            ((j ! : ℝ)⁻¹ * ((i - j) ! : ℝ)⁻¹) • (a ^ j * b ^ (i - j))) := ?_
      _ = ∑ ij ∈ R2N ×ˢ R2N with ij.1 + ij.2 ≤ 2 * N,
            ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := ?_
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [Commute.add_pow h₁ i]
    · simp_rw [smul_sum]
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
      simp only [mem_range] at hi hj
      replace hj := Nat.le_of_lt_succ hj
      have hc : (i ! : ℝ)⁻¹ * (i.choose j) = ((j ! : ℝ)⁻¹ * ((i - j)! : ℝ)⁻¹) := by
        rw [Nat.choose_eq_factorial_div_factorial hj,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj) (by positivity)]
        simp [field]
      rw [← hc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    · rw [hR2N, sum_sigma']
      apply sum_bij (fun ⟨i, j⟩ _ ↦ (j, i - j))
      · simp only [mem_sigma, mem_range, mem_filter, mem_product, and_imp]
        lia
      · simp only [mem_sigma, mem_range, Prod.mk.injEq, and_imp]
        rintro ⟨x₁, y₁⟩ - h₁ ⟨x₂, y₂⟩ - h₂ h₃ h₄
        simp_all
        lia
      · simp only [mem_filter, mem_product, mem_range, mem_sigma, exists_prop, Sigma.exists,
          and_imp, Prod.forall, Prod.mk.injEq]
        exact fun x y _ _ _ ↦ ⟨x + y, x, by lia⟩
      · simp only [mem_sigma, mem_range, implies_true]
  have z₁ : ∑ ij ∈ R2N ×ˢ R2N with ¬ ij.1 + ij.2 ≤ 2 * N,
      ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [mem_filter] at hi
      cases le_or_gt (N + 1) i.1 with
        | inl h => rw [pow_eq_zero_of_le h h₄, zero_mul, smul_zero]
        | inr _ => rw [pow_eq_zero_of_le (by linarith) h₅, mul_zero, smul_zero]
  have split₁ := sum_filter_add_sum_filter_not (R2N ×ˢ R2N)
    (fun ij ↦ ij.1 + ij.2 ≤ 2 * N)
    (fun ij ↦ ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2))
  rw [z₁, add_zero] at split₁
  rw [split₁] at s₁
  have z₂ : ∑ ij ∈ R2N ×ˢ R2N with ¬ (ij.1 ≤ N ∧ ij.2 ≤ N),
      ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) = 0 :=
    sum_eq_zero fun i hi ↦ by
    simp only [not_and, not_le, mem_filter] at hi
    cases le_or_gt (N + 1) i.1 with
      | inl h => rw [pow_eq_zero_of_le h h₄, zero_mul, smul_zero]
      | inr h => rw [pow_eq_zero_of_le (hi.2 (Nat.le_of_lt_succ h)) h₅, mul_zero, smul_zero]
  have split₂ := sum_filter_add_sum_filter_not (R2N ×ˢ R2N)
    (fun ij ↦ ij.1 ≤ N ∧ ij.2 ≤ N)
    (fun ij ↦ ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2))
  rw [z₂, add_zero] at split₂
  rw [← split₂] at s₁
  have restrict : ∑ ij ∈ R2N ×ˢ R2N with ij.1 ≤ N ∧ ij.2 ≤ N,
      ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) =
        ∑ ij ∈ RN ×ˢ RN, ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := by
    apply sum_congr
    · ext x
      simp only [mem_filter, mem_product, mem_range, hR2N, hRN]
      lia
    · tauto
  rw [restrict] at s₁
  have s₂ := by
    calc (∑ i ∈ RN, (i ! : ℝ)⁻¹ • a ^ i) * ∑ i ∈ RN, (i ! : ℝ)⁻¹ • b ^ i
        = ∑ i ∈ RN, ∑ j ∈ RN, ((i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹) • (a ^ i * b ^ j) := ?_
      _ = ∑ ij ∈ RN ×ˢ RN, ((ij.1 ! : ℝ)⁻¹ * (ij.2 ! : ℝ)⁻¹) • (a ^ ij.1 * b ^ ij.2) := ?_
    · rw [sum_mul_sum]
      refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [sum_sigma']
      apply sum_bijective (fun ⟨i, j⟩ ↦ (i, j))
      · exact ⟨fun ⟨i, j⟩ ⟨i', j'⟩ h ↦ by cases h; rfl, fun ⟨i, j⟩ ↦ ⟨⟨i, j⟩, rfl⟩⟩
      · simp only [mem_sigma, mem_product, implies_true]
      · simp only [implies_true]
  rwa [s₂.symm] at s₁

noncomputable def expPolynomial (k : ℕ) : ℝ[X] :=
  ∑ i ∈ range k, C ((i ! : ℝ)⁻¹) * X ^ i

noncomputable def logPolynomial (k : ℕ) : ℝ[X] :=
  ∑ i ∈ range k, C ((-1 : ℝ) ^ i / (i + 1)) * X ^ (i + 1)

theorem aeval_expPolynomial (a : A) (k : ℕ) :
    aeval a (expPolynomial k) = ∑ i ∈ range k, ((i ! : ℝ)⁻¹) • a ^ i := by
  simp [expPolynomial, Algebra.smul_def]

theorem aeval_logPolynomial (a : A) (k : ℕ) :
    aeval a (logPolynomial k) = ∑ i ∈ range k, ((-1 : ℝ) ^ i / (i + 1)) • a ^ (i + 1) := by
  simp [logPolynomial, Algebra.smul_def]

theorem commute_aeval (a : A) (p q : ℝ[X]) : Commute (aeval a p) (aeval a q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

theorem pow_aeval_eq_zero {b : A} {k : ℕ} (hb : b ^ k = 0) {Q : ℝ[X]} (hQ : X ∣ Q) :
    (aeval b Q) ^ k = 0 := by
  obtain ⟨Q', rfl⟩ := hQ
  have hc := commute_aeval b X Q'
  rw [aeval_X] at hc
  rw [map_mul, aeval_X, hc.mul_pow, hb, zero_mul]

theorem X_dvd_logPolynomial (k : ℕ) : X ∣ logPolynomial k :=
  Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero i)) _

theorem derivative_expPolynomial (k : ℕ) :
    derivative (expPolynomial (k + 1)) = expPolynomial (k + 1) - C ((k ! : ℝ)⁻¹) * X ^ k := by
  have h : derivative (expPolynomial (k + 1)) = expPolynomial k := by
    rw [expPolynomial, map_sum, Finset.sum_range_succ', expPolynomial]
    simp only [derivative_C_mul_X_pow, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
  rw [h, expPolynomial, expPolynomial, Finset.sum_range_succ, add_sub_cancel_right]

theorem one_add_X_mul_derivative_logPolynomial (k : ℕ) :
    (1 + X) * derivative (logPolynomial k) = 1 - (-X) ^ k := by
  have h : derivative (logPolynomial k) = ∑ i ∈ range k, (-X) ^ i := by
    rw [logPolynomial, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, neg_pow (X : ℝ[X]) i]
    congr 1
    rw [show ((-1 : ℝ) ^ i / (i + 1) * ((i + 1 : ℕ) : ℝ)) = (-1) ^ i by
      push_cast
      field_simp]
    simp
  rw [h, mul_comm, ← geom_sum_mul_neg, sub_neg_eq_add]

theorem coeff_one_add_X_mul (q : ℝ[X]) (i : ℕ) :
    ((1 + X) * q).coeff (i + 1) = q.coeff (i + 1) + q.coeff i := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul]

theorem X_pow_dvd_expPolynomial_comp_logPolynomial (k : ℕ) :
    X ^ k ∣ (expPolynomial k).comp (logPolynomial k) - (1 + X) := by
  rcases k with _ | k
  · simp
  set p := (expPolynomial (k + 1)).comp (logPolynomial (k + 1)) with hp
  set L := logPolynomial (k + 1)
  have hL : X ∣ L := X_dvd_logPolynomial (k + 1)
  have hkey : X ^ k ∣ (1 + X) * derivative p - p := by
    have hd : derivative p = derivative L * (p - (C ((k ! : ℝ)⁻¹) * X ^ k).comp L) := by
      rw [hp, derivative_comp, derivative_expPolynomial, sub_comp]
    have h1 : (1 + X) * derivative p - p =
        -((-X) ^ (k + 1) * p + (1 - (-X) ^ (k + 1)) * (C ((k ! : ℝ)⁻¹) * L ^ k)) := by
      rw [hd, ← mul_assoc, one_add_X_mul_derivative_logPolynomial, mul_comp, C_comp, X_pow_comp]
      ring
    rw [h1, dvd_neg]
    refine dvd_add (Dvd.dvd.mul_right ?_ _) (Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (pow_dvd_pow_of_dvd hL k) _) _)
    rw [neg_pow]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (Nat.le_succ k)) _
  set r := p - (1 + X) with hr
  have hrel : X ^ k ∣ (1 + X) * derivative r - r := by
    have : (1 + X) * derivative r - r = (1 + X) * derivative p - p := by
      rw [hr, derivative_sub, derivative_add, derivative_one, derivative_X]
      ring
    rwa [this]
  have hr0 : r.coeff 0 = 0 := by
    have hL0 : L.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact X_dvd_iff.1 hL
    have hp0 : p.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, hp, eval_comp, hL0, ← coeff_zero_eq_eval_zero]
      simp [expPolynomial, Finset.sum_range_succ', coeff_X_pow]
    rw [hr, coeff_sub, hp0]
    simp
  have hrec : ∀ i < k, (i + 1 : ℝ) * r.coeff (i + 1) + i * r.coeff i = r.coeff i := by
    intro i hi
    have h := (X_pow_dvd_iff.1 hrel) i hi
    rw [coeff_sub, sub_eq_zero] at h
    rcases i with _ | i
    · rw [add_mul, one_mul, coeff_add, coeff_derivative, coeff_X_mul_zero, add_zero] at h
      push_cast at h ⊢
      linear_combination h
    · rw [coeff_one_add_X_mul, coeff_derivative, coeff_derivative] at h
      push_cast at h ⊢
      linear_combination h
  have hall : ∀ i ≤ k, r.coeff i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hr0
    | succ i ih =>
      intro hi
      have h := hrec i (by omega)
      rw [ih (by omega), mul_zero, add_zero] at h
      have hpos : (i + 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 h).resolve_left hpos
  exact X_pow_dvd_iff.2 fun i hi => hall i (by omega)

theorem nilpotentLog_eq_aeval {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentLog a = aeval a (logPolynomial k) := by
  rw [nilpotentLog_eq_sum h, aeval_logPolynomial]

theorem nilpotentExp_eq_aeval {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentExp a = aeval a (expPolynomial k) := by
  rw [nilpotentExp_eq_sum h, aeval_expPolynomial]

theorem nilpotentExp_nilpotentLog {a : A} (ha : IsNilpotent a) :
    nilpotentExp (nilpotentLog a) = 1 + a := by
  obtain ⟨k, hk⟩ := ha
  have hl : (nilpotentLog a) ^ k = 0 := by
    rw [nilpotentLog_eq_aeval hk]
    exact pow_aeval_eq_zero hk (X_dvd_logPolynomial k)
  rw [nilpotentExp_eq_aeval hl, nilpotentLog_eq_aeval hk, ← aeval_comp]
  obtain ⟨Q, hQ⟩ := X_pow_dvd_expPolynomial_comp_logPolynomial k
  rw [sub_eq_iff_eq_add.1 hQ, map_add, map_mul, map_pow, aeval_X, hk, zero_mul, zero_add,
    map_add, map_one, aeval_X]

theorem isNilpotent_aeval {b : A} (hb : IsNilpotent b) {Q : ℝ[X]} (hQ : X ∣ Q) :
    IsNilpotent (aeval b Q) := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, pow_aeval_eq_zero hk hQ⟩

theorem isNilpotent_nilpotentLog {a : A} (ha : IsNilpotent a) : IsNilpotent (nilpotentLog a) := by
  obtain ⟨k, hk⟩ := ha
  rw [nilpotentLog_eq_aeval hk]
  exact isNilpotent_aeval ⟨k, hk⟩ (X_dvd_logPolynomial k)

theorem X_dvd_expPolynomial_sub_one (k : ℕ) : X ∣ expPolynomial (k + 1) - 1 := by
  refine X_dvd_iff.2 ?_
  simp [expPolynomial, Finset.sum_range_succ', coeff_X_pow]

theorem X_sq_dvd_expPolynomial_sub (k : ℕ) : X ^ 2 ∣ expPolynomial (k + 2) - 1 - X := by
  refine X_pow_dvd_iff.2 fun d hd => ?_
  rw [expPolynomial]
  interval_cases d <;>
    simp [Finset.sum_range_succ', coeff_X_pow]

theorem eq_zero_of_nilpotentExp_eq_one {u : A} (hu : IsNilpotent u) (h : nilpotentExp u = 1) :
    u = 0 := by
  obtain ⟨k, hk⟩ := hu
  have hk2 : u ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  obtain ⟨Q, hQ⟩ := X_sq_dvd_expPolynomial_sub (k := k)
  have hexp : nilpotentExp u = 1 + u + u ^ 2 * aeval u Q := by
    rw [nilpotentExp_eq_aeval hk2, show expPolynomial (k + 2) = 1 + X + X ^ 2 * Q by
      rw [← hQ]; ring]
    simp
  rw [h] at hexp
  set q := -aeval u Q
  have h0 : u + u ^ 2 * aeval u Q = 0 := by
    calc u + u ^ 2 * aeval u Q = (1 + u + u ^ 2 * aeval u Q) - 1 := by abel
      _ = 0 := by rw [← hexp, sub_self]
  have hu : u = u ^ 2 * q := by
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    exact h0
  have hm : ∀ m, u = u ^ (m + 1) * q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc u = u ^ (m + 1) * q ^ m := ih
        _ = u ^ m * u * q ^ m := by rw [pow_succ]
        _ = u ^ m * (u ^ 2 * q) * q ^ m := by rw [← hu]
        _ = (u ^ m * u ^ 2) * (q * q ^ m) := by simp only [mul_assoc]
        _ = u ^ (m + 1 + 1) * q ^ (m + 1) := by rw [← pow_add, ← pow_succ']
  rw [hm k, pow_succ, hk, zero_mul, zero_mul]

theorem commute_nilpotentLog_left {a c : A} (h : Commute a c) : Commute (nilpotentLog a) c :=
  Commute.sum_left _ _ _ fun _ _ => (h.pow_left _).smul_left _

theorem commute_nilpotentExp_left {a c : A} (h : Commute a c) : Commute (nilpotentExp a) c :=
  Commute.sum_left _ _ _ fun _ _ => (h.pow_left _).smul_left _

theorem nilpotentLog_nilpotentExp {b : A} (hb : IsNilpotent b) :
    nilpotentLog (nilpotentExp b - 1) = b := by
  obtain ⟨k, hk⟩ := hb
  have hk1 : b ^ (k + 1) = 0 := pow_eq_zero_of_le (by omega) hk
  have hv : nilpotentExp b - 1 = aeval b (expPolynomial (k + 1) - 1) := by
    rw [nilpotentExp_eq_aeval hk1, map_sub, map_one]
  have hvn : IsNilpotent (nilpotentExp b - 1) := by
    rw [hv]
    exact isNilpotent_aeval ⟨k, hk⟩ (X_dvd_expPolynomial_sub_one k)
  set z := nilpotentLog (nilpotentExp b - 1)
  have hz : nilpotentExp z = nilpotentExp b := by
    rw [nilpotentExp_nilpotentLog hvn, add_sub_cancel]
  obtain ⟨m, hm⟩ := hvn
  have hzpoly : z = aeval b ((logPolynomial m).comp (expPolynomial (k + 1) - 1)) := by
    rw [aeval_comp, ← hv]
    exact nilpotentLog_eq_aeval hm
  have hcomm : Commute z (-b) := by
    rw [hzpoly]
    have := commute_aeval b ((logPolynomial m).comp (expPolynomial (k + 1) - 1)) X
    rw [aeval_X] at this
    exact this.neg_right
  have hzn : IsNilpotent z := by
    rw [hzpoly]
    refine isNilpotent_aeval ⟨k, hk⟩ ?_
    obtain ⟨P, hP⟩ := X_dvd_expPolynomial_sub_one k
    obtain ⟨R, hR⟩ := X_dvd_logPolynomial m
    rw [hP, hR, mul_comp, X_comp]
    exact dvd_mul_of_dvd_left (dvd_mul_right X P) _
  have hsub : nilpotentExp (z + -b) = 1 := by
    rw [nilpotentExp_add_of_commute hcomm hzn ⟨k, by rw [neg_pow, hk, mul_zero]⟩, hz,
      ← nilpotentExp_add_of_commute (Commute.neg_right (Commute.refl b)) ⟨k, hk⟩
        ⟨k, by rw [neg_pow, hk, mul_zero]⟩, add_neg_cancel]
    rw [nilpotentExp_eq_sum (pow_one (0 : A)), Finset.sum_range_one]
    simp
  have hu : IsNilpotent (z + -b) :=
    hcomm.isNilpotent_add hzn ⟨k, by rw [neg_pow, hk, mul_zero]⟩
  have := eq_zero_of_nilpotentExp_eq_one hu hsub
  rwa [← sub_eq_add_neg, sub_eq_zero] at this

theorem map_nilpotentExp {B : Type*} [Ring B] [Algebra ℝ B] (f : A →ₐ[ℝ] B) {a : A}
    (ha : IsNilpotent a) : f (nilpotentExp a) = nilpotentExp (f a) := by
  obtain ⟨k, hk⟩ := ha
  have hk' : (f a) ^ k = 0 := by rw [← map_pow, hk, map_zero]
  simp [nilpotentExp_eq_sum hk, nilpotentExp_eq_sum hk']

theorem map_nilpotentLog {B : Type*} [Ring B] [Algebra ℝ B] (f : A →ₐ[ℝ] B) {a : A}
    (ha : IsNilpotent a) : f (nilpotentLog a) = nilpotentLog (f a) := by
  obtain ⟨k, hk⟩ := ha
  have hk' : (f a) ^ k = 0 := by rw [← map_pow, hk, map_zero]
  simp [nilpotentLog_eq_sum hk, nilpotentLog_eq_sum hk']

theorem nilpotentLog_mul_sub_one {a b : A} (h : Commute a b) (ha : IsNilpotent a)
    (hb : IsNilpotent b) :
    nilpotentLog ((1 + a) * (1 + b) - 1) = nilpotentLog a + nilpotentLog b := by
  have hc : Commute (nilpotentLog a) (nilpotentLog b) :=
    commute_nilpotentLog_left (commute_nilpotentLog_left h.symm).symm
  rw [← nilpotentExp_nilpotentLog ha, ← nilpotentExp_nilpotentLog hb,
    ← nilpotentExp_add_of_commute hc (isNilpotent_nilpotentLog ha)
      (isNilpotent_nilpotentLog hb),
    nilpotentLog_nilpotentExp (hc.isNilpotent_add (isNilpotent_nilpotentLog ha)
      (isNilpotent_nilpotentLog hb))]

end B0206.Base
