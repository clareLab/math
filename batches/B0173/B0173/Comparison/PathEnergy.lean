module

public import B0173.Comparison.BiasedEnergy

@[expose] public section

namespace B0173

open Finset

variable {n : ℕ} {s : Fin n → ℝ} {K : ℝ}

theorem biasedEnergy_le_sum_of_length_le_pow (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K)
    (ψ : (Fin n → Fin 2) → ℂ) (v : ℕ → Fin n) {m h : ℕ} (hh : h ≤ 2 ^ m) :
    biasedEnergy s ψ (v 0) (v h) ≤
      (2 * K ^ 2) ^ m * ∑ i ∈ range h, biasedEnergy s ψ (v i) (v (i + 1)) := by
  induction m generalizing h v with
  | zero =>
    rw [pow_zero] at hh
    interval_cases h <;> simp [biasedEnergy_self]
  | succ m ih =>
    rw [pow_succ] at hh
    let a := h / 2
    let b := h - a
    have hab : h = a + b := by omega
    have ha := ih v (h := a) (by omega)
    have hb := ih (fun i => v (a + i)) (h := b) (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at hb
    have hK : 1 ≤ K := (hs (v 0)).1.trans (hs (v 0)).2
    have hc : 1 ≤ 2 * K ^ 2 := by nlinarith
    have ht : biasedEnergy s ψ (v 0) (v (a + b)) ≤ 2 * K ^ 2 *
        (biasedEnergy s ψ (v 0) (v a) + biasedEnergy s ψ (v a) (v (a + b))) := by
      by_cases hxy : v 0 = v (a + b)
      · rw [hxy, biasedEnergy_self]
        exact mul_nonneg (by positivity)
          (add_nonneg (biasedEnergy_nonneg _ _ _ _) (biasedEnergy_nonneg _ _ _ _))
      by_cases hx : v 0 = v a
      · rw [hx, biasedEnergy_self, zero_add]
        exact le_mul_of_one_le_left (biasedEnergy_nonneg _ _ _ _) hc
      by_cases hy : v (a + b) = v a
      · rw [hy, biasedEnergy_self, add_zero]
        exact le_mul_of_one_le_left (biasedEnergy_nonneg _ _ _ _) hc
      exact biasedEnergy_le_three_point hs ψ hxy hx hy
    rw [hab, sum_range_add, pow_succ', mul_assoc, mul_add]
    exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))

theorem biasedEnergy_le_path_sum (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K)
    (ψ : (Fin n → Fin 2) → ℂ) (v : ℕ → Fin n) (h : ℕ) :
    biasedEnergy s ψ (v 0) (v h) ≤
      (16 * K ^ 6) ^ h * ∑ i ∈ range h, biasedEnergy s ψ (v i) (v (i + 1)) := by
  have hK : 1 ≤ K := (hs (v 0)).1.trans (hs (v 0)).2
  have hp : h ≤ 2 ^ h := by
    suffices h + 1 ≤ 2 ^ h by omega
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ]
      omega
  refine (biasedEnergy_le_sum_of_length_le_pow hs ψ v hp).trans ?_
  have hC : 2 * K ^ 2 ≤ 16 * K ^ 6 := by
    nlinarith [pow_le_pow_right₀ hK (show 2 ≤ (6 : ℕ) by decide)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC h)
    (sum_nonneg fun _ _ => biasedEnergy_nonneg _ _ _ _)

end B0173
