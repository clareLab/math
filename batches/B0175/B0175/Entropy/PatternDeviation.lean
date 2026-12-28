module

public import B0175.Entropy.UniformImage

@[expose] public section

namespace B0175

theorem card_deviation_le_of_sum_sq {E Q : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [Fintype Q] [Nonempty Q] (S : Q → E → ℝ) (m : Q → ℝ) {n δ B : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hsq : ∀ q, ∑ e : E, (S q e - n * m q) ^ 2 ≤ B) :
    ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) * (n * δ) ^ 2 ≤
      (Fintype.card Q : ℝ) ^ 3 * B := by
  classical
  have hM : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, (Fintype.card Q : ℝ) = M := ⟨_, rfl⟩
  rw [hM_def] at hM ⊢
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, n * δ / M = t := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [← ht_def]
    positivity
  have hbad : ∀ q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) * t ^ 2 ≤
      B := fun q => (card_large_deviation_le (S q) (c := n * m q) ht).trans (hsq q)
  have hsub : (Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|) ⊆
      Finset.univ.biUnion fun q => Finset.univ.filter fun e => t < |S q e - n * m q| := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_biUnion]
    by_contra hne
    have hle : ∀ q, |S q e / n - m q| ≤ δ / M := by
      intro q
      have hq : ¬ t < |S q e - n * m q| := fun h =>
        hne ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
      rw [not_lt] at hq
      have heq : (S q e - n * m q) / n = S q e / n - m q := by
        rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
      rw [← heq, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      calc |S q e - n * m q| ≤ t := hq
        _ = δ / M * n := by
          rw [← ht_def]
          ring
    have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hle q
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_def] at hsum
    have hMδ : M * (δ / M) = δ := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hM.ne']
    linarith
  have hcard : ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) ≤
      ∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have htsq : t ^ 2 * M ^ 2 = (n * δ) ^ 2 := by
    rw [← ht_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hM.ne')]
  have hsumbad : (∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ)) *
      t ^ 2 ≤ M * B := by
    rw [Finset.sum_mul]
    calc ∑ q : Q, ((Finset.univ.filter fun e => t < |S q e - n * m q|).card : ℝ) * t ^ 2
        ≤ ∑ _q : Q, B := Finset.sum_le_sum fun q _ => hbad q
      _ = M * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_def]
  have hfin : ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) *
      t ^ 2 ≤ M * B := (mul_le_mul_of_nonneg_right hcard (sq_nonneg t)).trans hsumbad
  calc ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) * (n * δ) ^ 2
      = ((Finset.univ.filter fun e => δ < ∑ q : Q, |S q e / n - m q|).card : ℝ) * t ^ 2 *
          M ^ 2 := by rw [mul_assoc, htsq]
    _ ≤ M * B * M ^ 2 := mul_le_mul_of_nonneg_right hfin (sq_nonneg M)
    _ = M ^ 3 * B := by ring

end B0175
