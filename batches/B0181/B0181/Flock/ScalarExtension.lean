module

public import B0181.Flock.ExchangeEquations

@[expose] public section

open B0178

namespace B0181

variable {α K L : Type} [DecidableEq α] [Field K] [Field L]
  {σ : K ≃+* K} {τ : L ≃+* L} (f : K →+* L)

theorem map_ringAut_pow (he : ∀ x, f (σ x) = τ (f x)) (n : ℕ) (x : K) :
    f ((σ ^ n) x) = (τ ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, he, ih]

theorem map_ringAut_zpow (he : ∀ x, f (σ x) = τ (f x)) (n : ℤ) (x : K) :
    f ((σ ^ n) x) = (τ ^ n) (f x) := by
  have hi (y : K) : f (σ⁻¹ y) = τ⁻¹ (f y) := by
    apply τ.injective
    rw [← he, ← RingAut.mul_apply, mul_inv_cancel, ← RingAut.mul_apply, mul_inv_cancel]
    rfl
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, map_ringAut_pow f he]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow,
      map_ringAut_pow f hi]

theorem map_exchangeCoefficient (T : Set (Finset α)) (c : Finset α → α → α → K)
    (B : Finset α) (i j : α) :
    f (exchangeCoefficient T c B i j) =
      exchangeCoefficient T (fun D u v => f (c D u v)) B i j := by
  classical
  unfold exchangeCoefficient
  split_ifs <;> simp

theorem SatisfiesMatrixCriterion.map [Fintype α] {M : Matroid α} {ν : Finset α → ℤ}
    {c : Finset α → α → α → K} (he : ∀ x, f (σ x) = τ (f x))
    (h : SatisfiesMatrixCriterion M ν σ c) :
    SatisfiesMatrixCriterion M ν τ (fun B i j => f (c B i j)) := by
  rw [satisfiesMatrixCriterion_iff, satisfiesMatrixEquations_iff_exchange] at h ⊢
  intro T ht B hb C hc i hi j
  have H := congrArg f (h T ht B hb C hc i hi j)
  simpa only [map_sum, map_mul, map_ringAut_zpow f he, map_exchangeCoefficient] using H

end B0181
