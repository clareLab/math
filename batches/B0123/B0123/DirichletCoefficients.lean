module

public import B0123.EulerFactorLogarithm
public import B0123.Statements.Main
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology B0072

theorem summable_primes_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun p : Nat.Primes => (p : ℝ) ^ (-s) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Subtype.val_injective

theorem rpow_neg_pow_le_of_le {p : ℝ} (hp : 1 ≤ p) {τ : ℝ} (hτ : 0 ≤ τ) {k l : ℕ}
    (hkl : k ≤ l) : (p ^ (-τ)) ^ l ≤ (p ^ (-τ)) ^ k :=
  pow_le_pow_of_le_one (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith)) hkl

namespace EulerLogCoefficients

variable {a : ArithmeticFunction ℂ} (E : EulerLogCoefficients a)

theorem summable_norm_coeff_mul (hr : RamanujanBound a) (ha : a 1 = 1) {σ : ℝ} {k₀ : ℕ}
    (hσθ : E.θ < σ) (hkσ : 1 < k₀ * σ) :
    Summable fun i : Nat.Primes × ℕ => if k₀ ≤ i.2 + 1 then
      ‖E.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-σ)) ^ (i.2 + 1) else 0 := by
  have hk₀ : 1 ≤ (k₀ : ℝ) := by
    rcases Nat.eq_zero_or_pos k₀ with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hkσ
      linarith
    · exact_mod_cast h
  have hσ0 : 0 < σ := by nlinarith
  set ε := (k₀ * σ - 1) / (2 * k₀) with hε
  have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  set τ := σ - ε with hτ
  have hkτ : 1 < k₀ * τ := by
    rw [hτ, hε, mul_sub, mul_div_assoc', mul_comm (2 : ℝ), ← div_div,
      mul_div_cancel_left₀ _ (by linarith : (k₀ : ℝ) ≠ 0)]
    linarith
  have hτ0 : 0 < τ := by nlinarith
  obtain ⟨B, hB1, hB⟩ := E.norm_coeff_le_pow hr ha hε0
  set δ := σ - E.θ with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 / δ < K := exists_nat_gt _
  have hKδ : 2 ≤ δ * K := by
    rw [div_lt_iff₀ hδ0] at hK
    linarith
  set r := (2 : ℝ) ^ (-δ) with hr2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs1 : Summable fun p : Nat.Primes => (p : ℝ) ^ (-(k₀ * τ)) := summable_primes_rpow hkτ
  have hs2 : Summable fun p : Nat.Primes => E.C * (p : ℝ) ^ (-(2 : ℝ)) :=
    (summable_primes_rpow (by norm_num)).mul_left _
  have hg1 : Summable fun j : ℕ => if j < K then B ^ K else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := Finset.range K) fun j hj => by
      simp only [Finset.mem_range] at hj
      simp [hj]
  have hg2 : Summable fun j : ℕ => r ^ j / r ^ K :=
    (summable_geometric_of_lt_one hr0.le hr1).div_const _
  have h1 := summable_mul_of_summable_norm (f := fun p : Nat.Primes => (p : ℝ) ^ (-(k₀ * τ)))
    (g := fun j : ℕ => if j < K then B ^ K else (0 : ℝ)) (by simpa using hs1.abs)
    (by simpa using hg1.abs)
  have h2 := summable_mul_of_summable_norm (f := fun p : Nat.Primes => E.C * (p : ℝ) ^ (-(2 : ℝ)))
    (g := fun j : ℕ => r ^ j / r ^ K) (by simpa using hs2.abs) (by simpa [abs_of_pos hr0] using hg2)
  refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity) (fun i => ?_) (h1.add h2)
  obtain ⟨⟨p, hp⟩, j⟩ := i
  simp only
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn1 : 0 ≤ (p : ℝ) ^ (-(k₀ * τ)) * (if j < K then B ^ K else 0) := by
    split_ifs <;> positivity
  have hnn2 : 0 ≤ E.C * (p : ℝ) ^ (-(2 : ℝ)) * (r ^ j / r ^ K) := by
    have := E.C_pos
    positivity
  by_cases hk : k₀ ≤ j + 1
  · simp only [hk, ↓reduceIte]
    by_cases hjK : j < K
    · simp only [hjK, ↓reduceIte]
      have hc := hB p hp (j + 1) (Nat.succ_pos j)
      have hpow : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = ((p : ℝ) ^ ε) ^ (j + 1) := by
        rw [mul_comm, Real.rpow_mul_natCast hp0.le]
      rw [hpow] at hc
      have e1 : B ^ (j + 1) * ((p : ℝ) ^ ε) ^ (j + 1) * ((p : ℝ) ^ (-σ)) ^ (j + 1) =
          B ^ (j + 1) * ((p : ℝ) ^ (-τ)) ^ (j + 1) := by
        rw [mul_assoc, ← mul_pow, ← Real.rpow_add hp0, hτ]
        ring_nf
      have e2 : ((p : ℝ) ^ (-τ)) ^ k₀ = (p : ℝ) ^ (-(k₀ * τ)) := by
        rw [← Real.rpow_mul_natCast hp0.le]
        ring_nf
      calc ‖E.coeff p (j + 1)‖ * ((p : ℝ) ^ (-σ)) ^ (j + 1)
          ≤ B ^ (j + 1) * ((p : ℝ) ^ ε) ^ (j + 1) * ((p : ℝ) ^ (-σ)) ^ (j + 1) := by gcongr
        _ = B ^ (j + 1) * ((p : ℝ) ^ (-τ)) ^ (j + 1) := e1
        _ ≤ B ^ K * ((p : ℝ) ^ (-τ)) ^ k₀ :=
            mul_le_mul (pow_le_pow_right₀ hB1 hjK) (rpow_neg_pow_le_of_le hp1 hτ0.le hk)
              (by positivity) (by positivity)
        _ = (p : ℝ) ^ (-(k₀ * τ)) * B ^ K := by rw [e2, mul_comm]
        _ ≤ _ := le_add_of_nonneg_right hnn2
    · simp only [hjK, ↓reduceIte, mul_zero, zero_add]
      rw [not_lt] at hjK
      have hc := E.norm_coeff_le p hp (j + 1) (Nat.succ_pos j)
      have hpow : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * E.θ) = ((p : ℝ) ^ E.θ) ^ (j + 1) := by
        rw [mul_comm, Real.rpow_mul_natCast hp0.le]
      rw [hpow] at hc
      have e1 : ((p : ℝ) ^ E.θ) ^ (j + 1) * ((p : ℝ) ^ (-σ)) ^ (j + 1) =
          ((p : ℝ) ^ (-δ)) ^ (j + 1) := by
        rw [← mul_pow, ← Real.rpow_add hp0, hδ]
        ring_nf
      have e3 : ((p : ℝ) ^ (-δ)) ^ (j + 1) =
          ((p : ℝ) ^ (-δ)) ^ (K + 1) * ((p : ℝ) ^ (-δ)) ^ (j - K) := by
        rw [← pow_add]
        congr 1
        omega
      have e4 : ((p : ℝ) ^ (-δ)) ^ (K + 1) ≤ (p : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_mul_natCast hp0.le]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        push_cast
        nlinarith
      have e5 : ((p : ℝ) ^ (-δ)) ^ (j - K) ≤ r ^ (j - K) := by
        apply pow_le_pow_left₀ (by positivity)
        rw [hr2]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le)
          (by linarith)
      have e6 : r ^ (j - K) = r ^ j / r ^ K := by
        rw [pow_sub₀ _ hr0.ne' hjK, div_eq_mul_inv]
      calc ‖E.coeff p (j + 1)‖ * ((p : ℝ) ^ (-σ)) ^ (j + 1)
          ≤ E.C * ((p : ℝ) ^ E.θ) ^ (j + 1) * ((p : ℝ) ^ (-σ)) ^ (j + 1) := by gcongr
        _ = E.C * (((p : ℝ) ^ (-δ)) ^ (K + 1) * ((p : ℝ) ^ (-δ)) ^ (j - K)) := by
            rw [mul_assoc, e1, e3]
        _ ≤ E.C * ((p : ℝ) ^ (-(2 : ℝ)) * r ^ (j - K)) := by
            have := E.C_pos
            gcongr
        _ = E.C * (p : ℝ) ^ (-(2 : ℝ)) * (r ^ j / r ^ K) := by rw [e6]; ring
  · simp only [hk, ↓reduceIte]
    exact add_nonneg hnn1 hnn2

end EulerLogCoefficients

end B0123
