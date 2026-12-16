import B0003.Decoder.Masks

namespace B0003

open Statements Finset

theorem orth_sgn {r : ℕ} (c c' : Fin r → Bool) :
    ∑ τ : Fin r → Bool, (sgn (dot τ c) : ℝ) * sgn (dot τ c') =
      if c = c' then (Fintype.card (Fin r → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h; simp [← Int.cast_mul, sgn_mul_self]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  have hφ : Function.Involutive fun (τ : Fin r → Bool) i => τ i ^^ decide (i = k) :=
    fun τ => funext fun i => by simp
  have h1 := Equiv.sum_comp hφ.toPerm fun τ => (sgn (dot τ c) : ℝ) * sgn (dot τ c')
  have key (τ : Fin r → Bool) : (sgn (dot (hφ.toPerm _ τ) c) : ℝ) * sgn (dot (hφ.toPerm _ τ) c') =
      -((sgn (dot τ c) : ℝ) * sgn (dot τ c')) := by
    simp only [Function.Involutive.coe_toPerm, dot_xor_left, dot_single]
    revert hk; cases c k <;> cases c' k <;> cases dot τ c <;> cases dot τ c' <;> simp [sgn]
  simp only [key, sum_neg_distrib] at h1
  linarith

noncomputable def corr {H : Type} [Fintype H] (C : H → H → ℝ) (Y : H → ℝ) (t : H) : ℝ :=
  ∑ p, C t p * Y p

theorem list_bound {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [Nonempty H]
    (C : H → H → ℝ) (Y : J → H → ℝ)
    (orth : ∀ p q, ∑ t, C t p * C t q = if p = q then (Fintype.card H : ℝ) else 0)
    (binary : ∀ j p, Y j p * Y j p = 1)
    (N : ℕ) (hj : Fintype.card J = N * Fintype.card H)
    (T : Finset H)
    (ok : ∀ t ∈ T, (Fintype.card H : ℝ) ^ 2 ≤ ∑ j, |corr C (Y j) t|) :
    T.card ≤ N ^ 2 := by
  have hp : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have parseval (j : J) : ∑ t, (corr C (Y j) t) ^ 2 = (Fintype.card H : ℝ) ^ 2 := by
    calc
      _ = ∑ t, ∑ p, ∑ q, (C t p * C t q) * (Y j p * Y j q) := sum_congr rfl fun t _ => by
        rw [corr, sq, sum_mul_sum]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
      _ = ∑ p, ∑ q, (∑ t, C t p * C t q) * (Y j p * Y j q) := by
        rw [sum_comm]; exact sum_congr rfl fun p _ => by rw [sum_comm]; simp only [sum_mul]
      _ = _ := by simp [orth, ite_mul, binary, sq]
  have single : ∀ t ∈ T, (Fintype.card H : ℝ) ^ 4 ≤
      (Fintype.card J : ℝ) * (∑ j, corr C (Y j) t ^ 2) := by
    intro t ht
    have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ))
      (fun j => |corr C (Y j) t|)
    simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
    nlinarith [ok t ht, sq_nonneg (Fintype.card H : ℝ)]
  have full : (T.card : ℝ) * (Fintype.card H : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 * (Fintype.card H : ℝ) ^ 4 := by
    calc (T.card : ℝ) * (Fintype.card H : ℝ) ^ 4 = ∑ _t ∈ T, (Fintype.card H : ℝ) ^ 4 := by simp
      _ ≤ ∑ t ∈ T, (Fintype.card J : ℝ) * (∑ j, corr C (Y j) t ^ 2) := sum_le_sum single
      _ ≤ ∑ t, (Fintype.card J : ℝ) * (∑ j, corr C (Y j) t ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun t _ _ => by positivity
      _ = (N : ℝ) ^ 2 * (Fintype.card H : ℝ) ^ 4 := by
        rw [← mul_sum, sum_comm]
        simp only [parseval, sum_const, card_univ, nsmul_eq_mul, hj, Nat.cast_mul]
        ring
  exact_mod_cast le_of_mul_le_mul_right full (pow_pos hp 4)

theorem tags_bound {D r : ℕ} (L : ℕ) (y : (Fin r → Bool) × (Fin r → Bool) → Fin D → Bool)
    (T : Finset (Fin r → Bool))
    (ok : ∀ τ ∈ T, ((2 ^ r) ^ 2 : ℤ) ≤ score L y (fun c => dot τ c)) : T.card ≤ D ^ 2 := by
  refine list_bound (fun t c => (sgn (dot t c) : ℝ))
    (fun (je : Fin D × (Fin r → Bool)) c =>
      (sgn (y (if L ≤ je.1.val ∧ je.1.val < 2 * L then (je.2, c) else (c, je.2)) je.1) : ℝ))
    orth_sgn (fun je c => by rw [← Int.cast_mul, sgn_mul_self, Int.cast_one]) D
    (by simp [Fintype.card_prod]) T fun τ hτ => ?_
  have h2 : (((2 ^ r) ^ 2 : ℤ) : ℝ) ≤ (score L y (fun c => dot τ c) : ℝ) := by
    exact_mod_cast ok τ hτ
  simp only [score, Int.cast_sum, Int.cast_abs, Int.cast_mul] at h2
  simpa [corr, mul_comm, Fintype.sum_prod_type] using h2

theorem sgn_mul_le (a : Bool) (x : ℤ) : sgn a * x ≤ |x| := by
  cases a <;> simp [sgn, le_abs_self, neg_le_abs]

theorem score_true {D r : ℕ} (L : ℕ) (y : (Fin r → Bool) × (Fin r → Bool) → Fin D → Bool)
    (χ : (Fin r → Bool) → Bool) (T : (Fin r → Bool) → (Fin r → Bool) → Fin D → Bool)
    (T0 T1 : (Fin r → Bool) → Fin D → Bool)
    (hleft : ∀ c c' (j : Fin D), ¬(L ≤ j.val ∧ j.val < 2 * L) → T c c' j = (χ c ^^ T0 c' j))
    (hright : ∀ c c' (j : Fin D), (L ≤ j.val ∧ j.val < 2 * L) → T c c' j = (χ c' ^^ T1 c j))
    (hsur : ∀ c c', 1 ≤ ∑ j, sgn (y (c, c') j) * sgn (T c c' j)) :
    ((2 ^ r) ^ 2 : ℤ) ≤ score L y χ := by
  have hj (j : Fin D) : ∑ c, ∑ c', sgn (y (c, c') j) * sgn (T c c' j) ≤
      ∑ e, |∑ c, sgn (y (if L ≤ j.val ∧ j.val < 2 * L then (e, c) else (c, e)) j) * sgn (χ c)| := by
    split_ifs with hR
    · refine sum_le_sum fun c _ => Eq.trans_le ?_ (sgn_mul_le (T1 c j) _)
      rw [mul_sum]
      exact sum_congr rfl fun c' _ => by rw [hright c c' j hR, sgn_xor]; ring
    · rw [sum_comm]
      refine sum_le_sum fun c' _ => Eq.trans_le ?_ (sgn_mul_le (T0 c' j) _)
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by rw [hleft c c' j hR, sgn_xor]; ring
  calc ((2 ^ r) ^ 2 : ℤ) = ∑ _c : Fin r → Bool, ∑ _c' : Fin r → Bool, (1 : ℤ) := by simp [sq]
    _ ≤ ∑ c, ∑ c', ∑ j, sgn (y (c, c') j) * sgn (T c c' j) := by
      gcongr with c _ c' _; exact hsur c c'
    _ = ∑ c, ∑ j, ∑ c', sgn (y (c, c') j) * sgn (T c c' j) := sum_congr rfl fun c _ => sum_comm
    _ = ∑ j, ∑ c, ∑ c', sgn (y (c, c') j) * sgn (T c c' j) := sum_comm
    _ ≤ score L y χ := sum_le_sum fun j _ => hj j

theorem surplus_of_close {N : ℕ} (y z : Fin N → Bool) (hodd : N % 2 = 1)
    (h : hammingDist y z ≤ N / 2) : 1 ≤ ∑ j, sgn (y j) * sgn (z j) := by
  have h1 (j : Fin N) : sgn (y j) * sgn (z j) = 1 - 2 * (if y j ≠ z j then (1 : ℤ) else 0) := by
    cases y j <;> cases z j <;> simp [sgn]
  have h2 : (hammingDist y z : ℤ) = ∑ j, (if y j ≠ z j then (1 : ℤ) else 0) := by
    rw [hammingDist, Finset.natCast_card_filter]
  simp only [h1, sum_sub_distrib, ← mul_sum, ← h2, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  omega

end B0003
