module

public import B0103.Cyclotomic.Remainder

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

theorem eval₂_aeval_C_X_mul_X (ψ : ℤ[X] →+* ℂ) (z : ℂ) (F : ℤ[X]) :
    eval₂ ψ z (aeval (C X * X : Polynomial ℤ[X]) F) = aeval (ψ X * z) F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, eval₂_add, hf, hg, map_add]
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial, eval₂_mul, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X]
    have hc : eval₂ ψ z ((c : ℤ) : Polynomial ℤ[X]) = c := map_intCast (eval₂RingHom ψ z) c
    simp [mul_pow, hc]

theorem cyclotomicProduct_dvd_remainderMap (hp : p.Prime) {ℓ r s e : ℕ} (hr : r < p ^ (ℓ + 1))
    (he : ℓ + s ≤ e) (B : ℤ[X]) :
    cyclotomicProduct p ℓ s ∣ remainderMap p ℓ r (B * ((X + 1) ^ p ^ e - 1)) := by
  rw [cyclotomicProduct_dvd_iff hp]
  intro j hj
  have hj1 : ℓ + 1 ≤ j := by simp at hj; omega
  have hje : j ≤ e := by simp at hj; omega
  have hζ := isPrimitiveRoot_primitiveRoot hp.ne_zero j
  have hy0 : primitiveRoot p j - 1 ≠ 0 := primitiveRoot_sub_one_ne_zero hp (by omega)
  set ζ := primitiveRoot p j with hζdef
  set ψ : ℤ[X] →+* ℂ := (aeval (ζ - 1) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom with hψ
  have hψX : ψ X = ζ - 1 := by simp [hψ]
  have ht : ∀ a, (ζ - 1) * ψ (binomialQuotient a) = ζ ^ a - 1 := by
    intro a
    have h := congrArg ψ (X_mul_binomialQuotient a)
    rw [map_mul, hψX, map_sub, map_pow, map_add, hψX, map_one, sub_add_cancel] at h
    exact h
  have hinj : ∀ a ∈ range (p ^ (ℓ + 1)), ∀ b ∈ range (p ^ (ℓ + 1)),
      ψ (binomialQuotient a) = ψ (binomialQuotient b) → a = b := by
    intro a ha b hb hab
    have hle : p ^ (ℓ + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have h1 := ht a
    rw [hab, ht b] at h1
    exact hζ.pow_inj (by simp at ha; omega) (by simp at hb; omega) (sub_left_injective h1).symm
  have hpow : ζ ^ p ^ e = 1 := (hζ.pow_eq_one_iff_dvd _).2 (pow_dvd_pow p hje)
  set F : ℤ[X] := B * ((X + 1) ^ p ^ e - 1) with hF
  set W := aeval (C X * X : Polynomial ℤ[X]) F with hW
  have hroot : ∀ a ∈ range (p ^ (ℓ + 1)), eval (ψ (binomialQuotient a)) (W.map ψ) = 0 := by
    intro a _
    rw [eval_map, hW, eval₂_aeval_C_X_mul_X, hψX, ht a, hF, map_mul]
    have h2 : (ζ ^ a) ^ p ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    simp [h2]
  have hdvd : (nodePolynomial p ℓ).map ψ ∣ W.map ψ := by
    rw [nodePolynomial, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_dvd_of_coprime ?_ fun a ha => dvd_iff_isRoot.2 (hroot a ha)
    intro a ha b hb hab
    exact isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.2 fun h => hab (hinj a ha b hb h)))
  have hmod : (W %ₘ nodePolynomial p ℓ).map ψ = 0 := by
    rw [map_modByMonic ψ (nodePolynomial_monic ℓ),
      (modByMonic_eq_zero_iff_dvd ((nodePolynomial_monic ℓ).map ψ)).2 hdvd]
  have hcoeff : ψ (X ^ r * remainderMap p ℓ r F) = 0 := by
    rw [X_pow_mul_remainderMap ℓ r hr, ← coeff_map, hmod, coeff_zero]
  rw [map_mul, map_pow, hψX] at hcoeff
  exact (mul_eq_zero.1 hcoeff).resolve_left (pow_ne_zero _ hy0)

end B0103
