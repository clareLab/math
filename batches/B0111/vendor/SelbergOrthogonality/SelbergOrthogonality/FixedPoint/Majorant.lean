module

public import SelbergOrthogonality.FixedPoint.Short
public import SelbergOrthogonality.Boundary.EulerFactor
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ)
    (m : ι → ℝ) {D : ℝ} (hD : 0 ≤ D) (ha : ∀ i ∈ s, ‖a i‖ ≤ m i) (hb : ∀ i ∈ s, ‖b i‖ ≤ m i)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ D * m i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ D * #s * ∏ i ∈ s, m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ m i := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ m i := fun i hi => hb i (mem_insert_of_mem hi)
    have hab' : ∀ i ∈ s, ‖a i - b i‖ ≤ D * m i := fun i hi => hab i (mem_insert_of_mem hi)
    have hm : ∀ i ∈ insert j s, 0 ≤ m i := fun i hi => (norm_nonneg _).trans (ha i hi)
    have hmj : 0 ≤ m j := hm j (mem_insert_self j s)
    have hP : 0 ≤ ∏ i ∈ s, m i := prod_nonneg fun i hi => hm i (mem_insert_of_mem hi)
    have hB : ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, m i := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hb'
    rw [prod_insert hj, prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ m j * (D * #s * ∏ i ∈ s, m i) + D * m j * ∏ i ∈ s, m i := by
          gcongr
          · exact ha j (mem_insert_self j s)
          · exact ih ha' hb' hab'
          · exact hab j (mem_insert_self j s)
      _ = D * ((#s + 1 : ℕ) : ℝ) * (m j * ∏ i ∈ s, m i) := by push_cast; ring

def locmaj (C C0 θ : ℝ) (L p k : ℕ) : ℝ := (p : ℝ) ^ (-(θ * k)) * mloc C C0 θ L p k

theorem rpow_neg_eq_prod {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    (n : ℝ) ^ (-θ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (-(θ * n.factorization p)) := by
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p : ℝ)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    exact prod_congr rfl fun p _ => (Real.rpow_natCast _ _).symm
  rw [hn', ← Real.finsetProd_rpow _ _ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  ring_nf

theorem maj_eq_prod {C C0 θ : ℝ} {L n : ℕ} (hn : n ≠ 0) :
    maj C C0 θ L n = ∏ p ∈ n.primeFactors, locmaj C C0 θ L p (n.factorization p) := by
  unfold maj mstar locmaj
  rw [rpow_neg_eq_prod hn, ← prod_mul_distrib]

theorem eulerCoeff_eq_prod (P : ℕ → PowerSeries ℂ) {n : ℕ} (hn : n ≠ 0) :
    eulerCoeff P n = ∏ p ∈ n.primeFactors, PowerSeries.coeff (n.factorization p) (P p) := by
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn, Finsupp.prod, Nat.support_factorization]

theorem eulerCoeff_norm_le {C C0 θ : ℝ} {L : ℕ} {P : ℕ → PowerSeries ℂ}
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k → ‖PowerSeries.coeff k (P p)‖ ≤ locmaj C C0 θ L p k)
    {n : ℕ} (hn : n ≠ 0) : ‖eulerCoeff P n‖ ≤ maj C C0 θ L n := by
  rw [eulerCoeff_eq_prod P hn, maj_eq_prod hn, norm_prod]
  apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
  intro p hp
  exact h p _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))

theorem mloc_two_mul {C C0 θ : ℝ} {L p k : ℕ} (hC : 0 ≤ C) (hk : 1 ≤ k) :
    2 * mloc C C0 θ L p k ≤ mloc (2 * C) C0 θ L p k := by
  unfold mloc
  split_ifs with h1 h2
  · simp
  · rw [mul_assoc]
  · have hb : 0 ≤ C * (1 + log p) ^ C0 * (p : ℝ) ^ θ := by
      have : (0 : ℝ) ≤ 1 + log p := by linarith [Real.log_natCast_nonneg p]
      positivity
    have e : (2 * C * (1 + log p) ^ C0 * (p : ℝ) ^ θ) ^ k =
        2 ^ k * (C * (1 + log p) ^ C0 * (p : ℝ) ^ θ) ^ k := by
      rw [← mul_pow]
      ring_nf
    rw [e]
    have h2k : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul_of_nonneg_right h2k (pow_nonneg hb k)

theorem eulerCoeff_sub_norm_le {C C0 θ D : ℝ} {L : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {P P' : ℕ → PowerSeries ℂ}
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k → ‖PowerSeries.coeff k (P p)‖ ≤ locmaj C C0 θ L p k)
    (h' : ∀ p k : ℕ, p.Prime → 1 ≤ k → ‖PowerSeries.coeff k (P' p)‖ ≤ locmaj C C0 θ L p k)
    (hd : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      ‖PowerSeries.coeff k (P p) - PowerSeries.coeff k (P' p)‖ ≤ D * locmaj C C0 θ L p k)
    {n : ℕ} (hn : n ≠ 0) :
    ‖eulerCoeff P n - eulerCoeff P' n‖ ≤ D * maj (2 * C) C0 θ L n := by
  classical
  rw [eulerCoeff_eq_prod P hn, eulerCoeff_eq_prod P' hn, maj_eq_prod hn]
  have hk : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  have hpr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (norm_prod_sub_prod_le _ _ _ _ hD (fun p hp => h p _ (hpr p hp) (hk p hp))
    (fun p hp => h' p _ (hpr p hp) (hk p hp)) (fun p hp => hd p _ (hpr p hp) (hk p hp))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  have hloc : ∀ p ∈ n.primeFactors, 0 ≤ locmaj C C0 θ L p (n.factorization p) := fun p _ =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mloc_nonneg hC _ _)
  have h2 : ∀ p ∈ n.primeFactors, 2 * locmaj C C0 θ L p (n.factorization p) ≤
      locmaj (2 * C) C0 θ L p (n.factorization p) := by
    intro p hp
    unfold locmaj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mloc_two_mul hC (hk p hp))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hprod : ∏ p ∈ n.primeFactors, (2 * locmaj C C0 θ L p (n.factorization p)) ≤
      ∏ p ∈ n.primeFactors, locmaj (2 * C) C0 θ L p (n.factorization p) :=
    Finset.prod_le_prod₀ (fun p hp => mul_nonneg zero_le_two (hloc p hp)) h2
  rw [prod_mul_distrib, prod_const] at hprod
  have hcard : (#n.primeFactors : ℝ) ≤ 2 ^ #n.primeFactors := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  calc (#n.primeFactors : ℝ) * ∏ p ∈ n.primeFactors, locmaj C C0 θ L p (n.factorization p)
      ≤ 2 ^ #n.primeFactors * ∏ p ∈ n.primeFactors, locmaj C C0 θ L p (n.factorization p) :=
        mul_le_mul_of_nonneg_right hcard (prod_nonneg hloc)
    _ ≤ _ := hprod

end Selberg.FixedPoint
