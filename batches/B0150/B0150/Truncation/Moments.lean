module

public import B0077.Choi.ProductTrace

@[expose] public section

namespace B0150

open Finset

theorem sum_pow_four_le {q : ℕ} {s : Fin q → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hsq : ∑ k, s k ^ 2 = q) :
    ∑ k, s k ^ 4 ≤ q * Real.exp (2 * (Real.sqrt q + 1) ^ 2 * (1 - (∑ k, s k) / q)) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set C : ℝ := (Real.sqrt q + 1) ^ 2 with hC
  have hle : ∀ k, s k ≤ Real.sqrt q := fun k => by
    have h2 : s k ^ 2 ≤ q := hsq ▸ single_le_sum (fun l _ => sq_nonneg (s l)) (mem_univ k)
    exact Real.le_sqrt_of_sq_le h2
  have h1 : ∀ k, (s k ^ 2 - 1) ^ 2 ≤ C * (s k - 1) ^ 2 := fun k => by
    have h2 : (s k + 1) ^ 2 ≤ C :=
      pow_le_pow_left₀ (by linarith [hs k]) (by linarith [hle k]) 2
    have e : (s k ^ 2 - 1) ^ 2 = (s k + 1) ^ 2 * (s k - 1) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h3 : ∑ k, (s k - 1) ^ 2 = 2 * q * (1 - (∑ k, s k) / q) := by
    have e1 : ∑ l, (s l - 1) ^ 2 = ∑ l, s l ^ 2 - 2 * ∑ l, s l + q := by
      have e : ∀ l, (s l - 1) ^ 2 = s l ^ 2 - 2 * s l + 1 := fun l => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [e1, hsq]
    field_simp
    ring
  have h4 : ∑ k, s k ^ 4 = ∑ k, (s k ^ 2 - 1) ^ 2 + 2 * ∑ k, s k ^ 2 - q := by
    have e : ∀ k, s k ^ 4 = (s k ^ 2 - 1) ^ 2 + 2 * s k ^ 2 - 1 := fun k => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h5 : ∑ k, (s k ^ 2 - 1) ^ 2 ≤ C * (2 * q * (1 - (∑ k, s k) / q)) := by
    rw [← h3, Finset.mul_sum]
    exact sum_le_sum fun k _ => h1 k
  have h6 := Real.add_one_le_exp (2 * C * (1 - (∑ k, s k) / q))
  rw [h4, hsq]
  nlinarith [mul_le_mul_of_nonneg_left h6 hq'.le]

theorem sum_prod_sq_eq {n q : ℕ} {s : Fin n → Fin q → ℝ} (hsq : ∀ i, ∑ k, s i k ^ 2 = q) :
    ∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 2 = (q : ℝ) ^ n := by
  simp only [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i k => s i k ^ 2)]
  simp [hsq]

theorem sum_prod_pow_four_le {n q : ℕ} {s : Fin n → Fin q → ℝ} (hs : ∀ i k, 0 ≤ s i k)
    (hsq : ∀ i, ∑ k, s i k ^ 2 = q) {h : ℝ}
    (hf : Real.exp (-h / 2) ≤ ∏ i, (∑ k, s i k) / q) :
    ∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4 ≤
      (q : ℝ) ^ n * Real.exp ((Real.sqrt q + 1) ^ 2 * h) := by
  set f : Fin n → ℝ := fun i => (∑ k, s i k) / q with hfdef
  have hf0 : ∀ i, 0 ≤ f i := fun i =>
    div_nonneg (sum_nonneg fun k _ => hs i k) (Nat.cast_nonneg q)
  have hfpos : ∀ i, 0 < f i := fun i => by
    rcases (hf0 i).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : ∏ j, f j = 0 := prod_eq_zero (mem_univ i) h'.symm
      linarith [Real.exp_pos (-h / 2)]
  have hsum : ∑ i, (1 - f i) ≤ h / 2 := by
    have hlog : -h / 2 ≤ ∑ i, Real.log (f i) := by
      rw [← Real.log_prod (fun i _ => (hfpos i).ne')]
      have := Real.log_le_log (Real.exp_pos _) hf
      rwa [Real.log_exp] at this
    have h1 : ∀ i, 1 - f i ≤ -Real.log (f i) := fun i => by
      have := Real.log_le_sub_one_of_pos (hfpos i)
      linarith
    have := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    simp only [sum_neg_distrib] at this
    linarith
  set C : ℝ := (Real.sqrt q + 1) ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  calc ∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4
      = ∏ i, ∑ k, s i k ^ 4 := by
        simp only [← Finset.prod_pow]
        exact (Fintype.prod_sum (fun i k => s i k ^ 4)).symm
    _ ≤ ∏ i, ((q : ℝ) * Real.exp (2 * C * (1 - f i))) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => pow_nonneg (hs i k) 4)
          fun i _ => sum_pow_four_le (hs i) (hsq i)
    _ = (q : ℝ) ^ n * Real.exp (2 * C * ∑ i, (1 - f i)) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
          Finset.mul_sum]
    _ ≤ (q : ℝ) ^ n * Real.exp (C * h) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hsum hC0]

end B0150
