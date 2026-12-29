module

public import B0184.Alphabet.Overlap

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {a ε : ℝ}

theorem tripleOverlap_le (hk : 0 < k) (ha : 0 < a) (he : 0 < ε) :
    tripleOverlap (diagonal (k := k) ε) (forward ε a) (backward ε a) ≤ 7 * ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ∀ i : Fin k, ∀ b : Bool, cellLoss ε a (.inl i) (.inr b) = 0 := by
    intro i b
    cases b <;> simp [cellLoss, jointLoss, diagonal, forward, backward, product, fill]
  have h2 : ∀ b : Bool, ∀ j : Letter k, cellLoss ε a (.inr b) j = 0 := by
    intro b j
    cases b <;> cases j <;>
      simp [cellLoss, jointLoss, uniform, diagonal, forward, backward, product, fill]
  have hrow : ∀ i : Fin k, (∑ j : Fin k, cellLoss ε a (.inl i) (.inl j)) ≤ 7 * (ε / k) := by
    intro i
    let f : Fin k → ℤ := fun j => (i.val : ℤ) - j.val
    have hu := sum_pow_natAbs_le (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
      (univ.image f)
    have hinj : Function.Injective f := by
      intro i' j' e
      unfold f at e
      omega
    rw [sum_image hinj.injOn] at hu
    refine le_trans (sum_le_sum (s := univ) fun j _ => cellLoss_bound ha he i j) ?_
    rw [← mul_sum]
    change 6 * (ε / k) * (∑ j, (1 / 16 : ℝ) ^ (f j).natAbs) ≤ _
    have := mul_le_mul_of_nonneg_left hu (show 0 ≤ ε / k by positivity)
    linarith [show 0 < ε / k by positivity]
  change (∑ z : Letter k × Letter k, cellLoss ε a z.1 z.2) ≤ _
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, h1, h2, sum_const_zero, add_zero]
  refine (sum_le_sum (s := univ) fun i _ => hrow i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  exact le_rfl

theorem sum_diagonal (hk : 0 < k) (ε : ℝ) :
    ∑ z : Letter k × Letter k, diagonal ε z = ε := by
  rw [← law_sum _ Prod.fst, (diagonal_laws ε k).1, ← mul_sum, (isLaw_uniform hk).2, mul_one]

theorem sum_product (d : ℝ) {f g : Letter k → ℝ} (hf : IsLaw f) (hg : IsLaw g) :
    ∑ z, product d f g z = d := by
  rw [← law_sum _ Prod.fst, (product_laws d hf hg).1, ← mul_sum, hf.2, mul_one]

theorem H_diagonal (k : ℕ) (ε : ℝ) :
    H (diagonal (k := k) ε) = H (fun i => ε * uniform k i) := by
  simp [H, diagonal, Fintype.sum_prod_type, apply_ite negMulLog]

theorem H_uniform (hk : 0 < k) (he : 0 < ε) :
    H (fun i => ε * uniform k i) = negMulLog ε + ε * log k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [H, uniform, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
    sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, negMulLog, mul_one_div, Real.log_div he.ne' hk'.ne']
  field_simp
  ring

end Alphabet

end B0184
