module

public import B0077.Choi.ProductTrace

@[expose] public section

namespace B0077

open Matrix Finset

variable {n q : ℕ}

theorem exists_productOperator_eq_sum (hq : 0 < q) {W : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hW : ∀ i, ∑ y, ∑ x, ‖W i y x‖ ^ 2 = q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    {h : ℝ} (hc : Real.exp (-h) ≤
      ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ^ 2) :
    ∃ (T : ℝ) (V : (Fin n → Fin 2) → Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ b i, V b i ∈ unitaryGroup (Fin q) ℂ) ∧ 0 < T ∧
        T ≤ Real.exp (Real.sqrt (n * q * h)) ∧
        productOperator W = ((T / 2 ^ n : ℝ) : ℂ) • ∑ b, productOperator (V b) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  choose A hA B hB s hs0 hsq hWeq using fun i => exists_singularValueDecomposition (W i)
  have hsq' : ∀ i, ∑ k, s i k ^ 2 = q := fun i => (hsq i).trans (hW i)
  set f : Fin n → ℝ := fun i => (∑ k, s i k) / q with hf
  set t : Fin n → ℝ := fun i => 1 + Real.sqrt (2 * q * (1 - f i)) with ht
  have ht0 : ∀ i, 0 < t i := fun i => by
    simp only [ht]
    positivity
  have hst : ∀ i k, s i k ≤ t i := fun i k => le_one_add_sqrt (hsq' i) k
  choose V' hV' hVeq using fun i =>
    exists_two_unitary_average (hA i) (hB i) (ht0 i) (hs0 i) (hst i)
  have hPW : productOperator W =
      productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) := by
    congr 1
    funext i
    exact hWeq i
  refine ⟨∏ i, t i, fun b i => V' i (b i), fun b i => hV' i (b i),
    prod_pos fun i _ => ht0 i, ?_, ?_⟩
  · have hnorm := norm_sum_star_productOperator_mul_le hA hB (fun i k => hs0 i k) hU
    rw [← hPW] at hnorm
    have hf0 : ∀ i, 0 ≤ f i := fun i => div_nonneg (sum_nonneg fun k _ => hs0 i k) hq'.le
    have hf1 : ∀ i, f i ≤ 1 := fun i => (div_le_one hq').mpr (sum_le_of_sum_sq_eq (hsq' i))
    have hcf : ‖(∑ y, ∑ x, star (productOperator W y x) * U y x) / (q : ℂ) ^ n‖ ≤ ∏ i, f i := by
      rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      calc _ ≤ ∏ i, ∑ k, s i k := hnorm
        _ = (∏ i, f i) * (q : ℝ) ^ n := by
            simp only [hf, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
            field_simp
    set c₀ := Real.exp (-h / 2) with hc₀
    have hc₀pos : 0 < c₀ := Real.exp_pos _
    have hc₀sq : c₀ ^ 2 = Real.exp (-h) := by
      rw [hc₀, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hP0 : 0 ≤ ∏ i, f i := prod_nonneg fun i _ => hf0 i
    have hc₀f : c₀ ≤ ∏ i, f i := by
      have h1 : c₀ ^ 2 ≤ (∏ i, f i) ^ 2 := by
        rw [hc₀sq]
        exact hc.trans (pow_le_pow_left₀ (norm_nonneg _) hcf 2)
      nlinarith
    have hfpos : ∀ i, 0 < f i := fun i => by
      rcases (hf0 i).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have : ∏ j, f j = 0 := prod_eq_zero (mem_univ i) h'.symm
        linarith
    have key := prod_one_add_sqrt_le_exp hfpos hf1 hc₀pos hc₀f hq'.le
    have hlog : -2 * Real.log c₀ = h := by
      rw [hc₀, Real.log_exp]
      ring
    rw [hlog] at key
    exact key
  · rw [hPW]
    have e : (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) =
        fun i => ((t i / 2 : ℝ) : ℂ) • ∑ c, V' i c := funext hVeq
    rw [e, productOperator_smul, productOperator_sum]
    congr 1
    push_cast
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

end B0077
