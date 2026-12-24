module

public import B0103.Cyclotomic.LiftOrder

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

theorem map_shiftedCyclotomic_zmod (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    (shiftedCyclotomic p j).map (Int.castRingHom (ZMod p)) = X ^ ((p - 1) * p ^ (j - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  ext k
  rw [coeff_map, coeff_X_pow, ← natDegree_shiftedCyclotomic hp hj]
  rcases lt_trichotomy k (shiftedCyclotomic p j).natDegree with h | h | h
  · rw [ite_eq_right h.ne, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast coeff_shiftedCyclotomic_dvd hp hj h
  · rw [ite_eq_left h, h, ← leadingCoeff, (shiftedCyclotomic_monic j).leadingCoeff, map_one]
  · rw [ite_eq_right h.ne', coeff_eq_zero_of_natDegree_lt h, map_zero]

theorem eval_zero_map_zmod (V : ℤ[X]) :
    eval 0 (V.map (Int.castRingHom (ZMod p))) = ((eval 0 V : ℤ) : ZMod p) := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]

theorem liftReduction_one (hp : p.Prime) (ℓ : ℕ) : liftReduction p ℓ 1 = 1 := by
  have h := liftReduction_X_pow (p := p) ℓ 0
  rwa [pow_zero, one_mul, liftResidue_of_lt hp ℓ (liftWeight_pos hp ℓ)] at h

theorem eval_zero_liftMap_one_zmod (hp : p.Prime) (ℓ s : ℕ) (hs : 1 ≤ s) :
    ((eval 0 (liftMap p ℓ s 1) : ℤ) : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  set π := Int.castRingHom (ZMod p) with hπ
  have hK := X_pow_mul_liftMap hp ℓ s 1
  rw [liftNumerator, liftReduction_one hp, mul_one, mul_one] at hK
  have hK' := congrArg (Polynomial.map π) hK
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_shiftedCyclotomic_zmod hp (Nat.succ_pos _),
    map_shiftedCyclotomic_zmod hp (Nat.succ_pos _)] at hK'
  have hw : (p - 1) * p ^ (ℓ + 1 - 1) = liftWeight p ℓ := by simp [liftWeight]
  have hN : (p - 1) * p ^ (ℓ + s + 1 - 1) = liftWeight p ℓ + ((p - 1) * p ^ (ℓ + s) -
      liftWeight p ℓ) := by
    have : liftWeight p ℓ ≤ (p - 1) * p ^ (ℓ + s) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
    rw [Nat.add_sub_cancel]
    omega
  have hpos : 0 < (p - 1) * p ^ (ℓ + s) - liftWeight p ℓ := by
    have : liftWeight p ℓ < (p - 1) * p ^ (ℓ + s) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (by omega))
        (by have := hp.two_le; omega)
    omega
  rw [hw, hN, pow_add] at hK'
  have hcancel : (liftMap p ℓ s 1).map π = (lowerFactor p ℓ).map π *
      X ^ ((p - 1) * p ^ (ℓ + s) - liftWeight p ℓ) - (upperFactor p ℓ s).map π := by
    apply mul_left_cancel₀ (pow_ne_zero (liftWeight p ℓ) (X_ne_zero : (X : (ZMod p)[X]) ≠ 0))
    rw [hK']
    ring
  have h := congrArg (eval 0) hcancel
  rw [eval_zero_map_zmod, eval_sub, eval_mul, eval_pow, eval_X, zero_pow hpos.ne', mul_zero,
    zero_sub, eval_zero_map_zmod, eval_zero_upperFactor hp, Int.cast_one] at h
  exact h

theorem eval_zero_liftMap_X_pow_zmod (hp : p.Prime) (ℓ s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    ((eval 0 (liftMap p ℓ s (X ^ m)) : ℤ) : ZMod p) = -((eval 0 (X ^ m : ℤ[X]) : ℤ) : ZMod p) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    rw [pow_zero, eval_zero_liftMap_one_zmod hp ℓ s hs, eval_one, Int.cast_one]
  · have hX : eval 0 (X ^ m : ℤ[X]) = 0 := by simp [h0.ne']
    rw [hX, Int.cast_zero, neg_zero]
    rcases Nat.lt_or_ge m (liftWeight p ℓ) with h | h
    · obtain ⟨Y, hY⟩ := X_pow_dvd_liftMap_X_pow_of_lt hp ℓ s h
      rw [hY]
      simp [h0.ne']
    · rw [liftMap_X_pow_of_le hp ℓ s h]
      rcases Nat.lt_or_ge (liftWeight p ℓ) m with h' | h'
      · simp [show m - liftWeight p ℓ ≠ 0 by omega]
      · have hm : m = liftWeight p ℓ := le_antisymm h' h
        rw [hm, Nat.sub_self, pow_zero, one_mul, eval_zero_liftFactor hp, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_self, zero_mul]

theorem eval_zero_liftMap_zmod (hp : p.Prime) (ℓ s : ℕ) (hs : 1 ≤ s) (B : ℤ[X]) :
    ((eval 0 (liftMap p ℓ s B) : ℤ) : ZMod p) = -((eval 0 B : ℤ) : ZMod p) := by
  induction B using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [liftMap_add hp, eval_add, eval_add, Int.cast_add, Int.cast_add, hf, hg, neg_add]
  | monomial m c =>
    have h1 : liftMap p ℓ s (monomial m c) = c • liftMap p ℓ s (X ^ m) := by
      rw [← smul_X_eq_monomial]
      exact map_zsmul (liftMapHom hp ℓ s) c (X ^ m)
    rw [h1, ← smul_X_eq_monomial, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_mul, eval_zero_liftMap_X_pow_zmod hp ℓ s hs, mul_neg]

end B0103
