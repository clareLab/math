module

public import B0103.Cyclotomic.Remainder

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

def reducedExponent (p q a : ℕ) : ℕ :=
  if a < p * q then a else q + (a - q) % ((p - 1) * q)

theorem reducedExponent_lt (hp : 2 ≤ p) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    reducedExponent p q a < p * q := by
  rw [reducedExponent]
  split_ifs with h
  · exact h
  · have hw : 0 < (p - 1) * q := Nat.mul_pos (by omega) hq
    have := Nat.mod_lt (a - q) hw
    have h2 : p * q = (p - 1) * q + q := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega

theorem reducedExponent_of_lt {q a : ℕ} (h : a < p * q) : reducedExponent p q a = a := by
  rw [reducedExponent, ite_eq_left h]

theorem reducedExponent_sub (hp : 2 ≤ p) {q : ℕ} (hq : 0 < q) {a : ℕ} (ha : p * q ≤ a) :
    reducedExponent p q (a - (p - 1) * q) = reducedExponent p q a := by
  have h2 : p * q = (p - 1) * q + q := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hw : 0 < (p - 1) * q := Nat.mul_pos (by omega) hq
  have hR : reducedExponent p q a = q + (a - q) % ((p - 1) * q) := by
    rw [reducedExponent, ite_eq_right (not_lt.2 ha)]
  rw [hR, reducedExponent]
  have h3 : a - q = (a - (p - 1) * q - q) + (p - 1) * q := by omega
  rw [h3, Nat.add_mod_right]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rfl

theorem prod_range_X_sub_C_zmod (hp : p.Prime) :
    ∏ a ∈ range p, (X - C (a : ZMod p)) = (X ^ p - X : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmon : (∏ a ∈ range p, (X - C (a : ZMod p))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : (∏ a ∈ range p, (X - C (a : ZMod p))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hmon2 : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
  have hdeg2 : (X ^ p - X : (ZMod p)[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
  have hdvd : (∏ a ∈ range p, (X - C (a : ZMod p))) ∣ (X ^ p - X : (ZMod p)[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ fun a _ => ?_
    · intro a ha b hb hab
      refine isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.2 fun h => hab ?_))
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (by simpa using ha), ZMod.val_cast_of_lt (by simpa using hb)] at h1
    · rw [dvd_iff_isRoot]
      simp [ZMod.pow_card]
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon hmon2 hdvd (by rw [hdeg, hdeg2])).symm

theorem prod_range_mul_X_sub_C_zmod (hp : p.Prime) (q : ℕ) :
    ∏ a ∈ range (p * q), (X - C (a : ZMod p)) = (X ^ p - X : (ZMod p)[X]) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ, ← prod_range_X_sub_C_zmod hp]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp

theorem nodePolynomial_map_zmod (hp : p.Prime) (ℓ : ℕ) :
    (nodePolynomial p ℓ).map ((Int.castRingHom (ZMod p)).comp (evalRingHom 0)) =
      X ^ p ^ (ℓ + 1) - X ^ p ^ ℓ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [nodePolynomial, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_comp, Function.comp_apply,
    coe_evalRingHom, eval_zero_binomialQuotient, eq_intCast, Int.cast_natCast]
  rw [pow_succ', prod_range_mul_X_sub_C_zmod hp, sub_pow_char_pow, ← pow_mul, ← pow_succ']

theorem X_pow_modByMonic_zmod (hp : p.Prime) (ℓ m : ℕ) :
    (X ^ m : (ZMod p)[X]) %ₘ (X ^ p ^ (ℓ + 1) - X ^ p ^ ℓ) =
      X ^ reducedExponent p (p ^ ℓ) m := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : 2 ≤ p := hp.two_le
  have hq : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have hpq : p ^ (ℓ + 1) = p * p ^ ℓ := pow_succ' p ℓ
  have hlt : p ^ ℓ < p ^ (ℓ + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self ℓ)
  have hmon : (X ^ p ^ (ℓ + 1) - X ^ p ^ ℓ : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast hlt)
  have hdeg : (X ^ p ^ (ℓ + 1) - X ^ p ^ ℓ : (ZMod p)[X]).degree = (p ^ (ℓ + 1) : ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast hlt),
      degree_X_pow]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < p * p ^ ℓ
    · rw [reducedExponent_of_lt hm, (modByMonic_eq_self_iff hmon).2]
      rw [hdeg, degree_X_pow]
      exact_mod_cast (hpq ▸ hm)
    · have hw : 0 < (p - 1) * p ^ ℓ := Nat.mul_pos (by omega) hq
      have hsplit : p * p ^ ℓ = (p - 1) * p ^ ℓ + p ^ ℓ := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      rw [← reducedExponent_sub h2 hq (not_lt.1 hm), ← ih (m - (p - 1) * p ^ ℓ) (by omega)]
      apply modByMonic_eq_of_dvd_sub hmon
      refine ⟨X ^ (m - p * p ^ ℓ), ?_⟩
      rw [sub_mul, ← pow_add, ← pow_add, hpq]
      congr 2 <;> omega

theorem eval_zero_remainderCoeff (hp : p.Prime) (ℓ r m : ℕ) :
    ((eval 0 (remainderCoeff p ℓ r m) : ℤ) : ZMod p) =
      if reducedExponent p (p ^ ℓ) m = r then 1 else 0 := by
  set φ : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalRingHom 0) with hφ
  have h1 : ((eval 0 (remainderCoeff p ℓ r m) : ℤ) : ZMod p) = φ (remainderCoeff p ℓ r m) := rfl
  rw [h1, remainderCoeff, ← coeff_map, map_modByMonic φ (nodePolynomial_monic ℓ),
    nodePolynomial_map_zmod hp, Polynomial.map_pow, map_X, X_pow_modByMonic_zmod hp, coeff_X_pow]
  by_cases h : reducedExponent p (p ^ ℓ) m = r
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

end B0103
