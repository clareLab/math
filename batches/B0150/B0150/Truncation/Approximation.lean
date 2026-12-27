module

public import B0150.Truncation.ProductOperator
public import B0150.Truncation.Moments

@[expose] public section

namespace B0150

open B0077 Matrix Finset

theorem exists_productOperator_convex_approximation {n q : ℕ} (hn : 0 < n)
    {W : Fin n → Matrix (Fin q) (Fin q) ℂ} (hW : ∀ i, ∑ y, ∑ x, ‖W i y x‖ ^ 2 = q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    {h : ℝ} (hh : 0 ≤ h)
    (hc : Real.exp (-h) ≤
      ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ ((Real.sqrt q + 1) ^ 2 / 2 + 1) * h + Real.log (16 / ε) + 1 ∧
      ∃ (N : ℕ) (w : Fin N → ℝ) (V : Fin N → Fin n → Matrix (Fin q) (Fin q) ℂ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j i, V j i ∈ unitaryGroup (Fin q) ℂ) ∧
        frobeniusNorm (productOperator W -
          (Real.exp T : ℂ) • ∑ j, (w j : ℂ) • productOperator (V j)) ≤
            ε * Real.exp (-h) / 4 * Real.sqrt ((q : ℝ) ^ n) := by
  choose A hA B hB s hs0 hsq hWeq using fun i => exists_singularValueDecomposition (W i)
  have hsq' : ∀ i, ∑ k, s i k ^ 2 = q := fun i => (hsq i).trans (hW i)
  have hPW : productOperator W =
      productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) := by
    congr 1
    funext i
    exact hWeq i
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      subst h0
      have h1 : ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / ((0 : ℕ) : ℂ) ^ n‖ ^ 2 = 0 := by
        simp [zero_pow hn.ne']
      linarith [Real.exp_pos (-h)]
    · exact h0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set f : Fin n → ℝ := fun i => (∑ k, s i k) / q with hf
  have hnorm := norm_sum_star_productOperator_mul_le hA hB (fun i k => hs0 i k) hU
  rw [← hPW] at hnorm
  have hcf : ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ≤ ∏ i, f i := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    calc _ ≤ ∏ i, ∑ k, s i k := hnorm
      _ = (∏ i, f i) * (q : ℝ) ^ n := by
          simp only [hf, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
          field_simp
  have hf0 : ∀ i, 0 ≤ f i := fun i => div_nonneg (sum_nonneg fun k _ => hs0 i k) hq'.le
  have hc₀ : Real.exp (-h / 2) ≤ ∏ i, f i := by
    have hsq2 : Real.exp (-h / 2) ^ 2 = Real.exp (-h) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hP0 : 0 ≤ ∏ i, f i := prod_nonneg fun i _ => hf0 i
    have h1 : Real.exp (-h / 2) ^ 2 ≤ (∏ i, f i) ^ 2 := by
      rw [hsq2]
      exact hc.trans (pow_le_pow_left₀ (norm_nonneg _) hcf 2)
    nlinarith [Real.exp_pos (-h / 2)]
  set C : ℝ := (Real.sqrt q + 1) ^ 2 with hC
  have h4 : ∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4 ≤ (q : ℝ) ^ n * Real.exp (C * h) :=
    sum_prod_pow_four_le hs0 hsq' hc₀
  have h2 : ∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 2 = (q : ℝ) ^ n := sum_prod_sq_eq hsq'
  set η : ℝ := ε * Real.exp (-h) / 32 with hη
  have hη0 : 0 < η := div_pos (mul_pos hε0 (Real.exp_pos _)) (by norm_num)
  have hη1 : η ≤ 1 := by
    have : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : ε * Real.exp (-h) ≤ 1 := by nlinarith [Real.exp_pos (-h)]
    simp only [hη]
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := η / n with hδ
  have hδ0 : 0 < δ := div_pos hη0 (by linarith)
  have hδ1 : δ ≤ 1 := (div_le_self hη0.le hn').trans hη1
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hnδ : (n : ℝ) * δ = η := by
    simp only [hδ]
    field_simp
  set T₀ : ℝ := (C / 2 + 1) * h + Real.log (16 / ε) with hT₀
  have hlog : 0 < Real.log (16 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hT₀0 : 0 ≤ T₀ := by
    have : 0 ≤ C := sq_nonneg _
    simp only [hT₀]
    nlinarith
  obtain ⟨T, hT1, hT2, N, w, V, hw0, hw1, hV, hbound⟩ :=
    exists_productOperator_truncation hn hA hB hs0 hδ0 hδ1 hη0 T₀
  refine ⟨T, hT₀0.trans hT1, hT2.trans_eq (by simp only [hT₀]), N, w, V, hw0, hw1, hV, ?_⟩
  rw [hPW]
  refine hbound.trans ?_
  rw [h2, hnδ]
  have hsqrt4 : Real.sqrt (∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4) ≤
      Real.sqrt ((q : ℝ) ^ n) * Real.exp (C * h / 2) := by
    have e : Real.exp (C * h) = Real.exp (C * h / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc Real.sqrt (∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4)
        ≤ Real.sqrt ((q : ℝ) ^ n * Real.exp (C * h)) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt ((q : ℝ) ^ n) * Real.exp (C * h / 2) := by
          rw [Real.sqrt_mul (by positivity), e, Real.sqrt_sq (Real.exp_pos _).le]
  have hexp : Real.exp (-T₀) * Real.exp (C * h / 2) = ε / 16 * Real.exp (-h) := by
    rw [← Real.exp_add]
    have e : -T₀ + C * h / 2 = -h + -Real.log (16 / ε) := by
      simp only [hT₀]
      ring
    rw [e, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (div_pos (by norm_num) hε0),
      inv_div]
    ring
  have hS : 0 ≤ Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_nonneg _
  have h5 : 2 * Real.exp (-T₀) * Real.sqrt (∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4) ≤
      2 * (ε / 16 * Real.exp (-h)) * Real.sqrt ((q : ℝ) ^ n) := by
    rw [← hexp]
    have := mul_le_mul_of_nonneg_left hsqrt4 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-T₀))
    linarith
  have h6 : η * Real.sqrt ((q : ℝ) ^ n) + 2 * η * Real.sqrt ((q : ℝ) ^ n) +
      2 * (ε / 16 * Real.exp (-h)) * Real.sqrt ((q : ℝ) ^ n) ≤
        ε * Real.exp (-h) / 4 * Real.sqrt ((q : ℝ) ^ n) := by
    have : 0 ≤ ε * Real.exp (-h) := mul_nonneg hε0.le (Real.exp_pos _).le
    simp only [hη]
    nlinarith
  linarith

end B0150
