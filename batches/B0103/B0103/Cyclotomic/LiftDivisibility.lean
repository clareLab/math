module

public import B0103.Cyclotomic.LiftMap

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

theorem eval_map_complex (ψ : ℤ[X] →+* ℂ) (Q : Polynomial ℤ[X]) :
    ψ (Q.eval 1) = (Q.map ψ).eval 1 := by
  rw [eval_map, ← map_one ψ, eval₂_hom]

theorem cyclotomicProduct_dvd_liftReduction (hp : p.Prime) {ℓ s : ℕ} {f : ℤ[X]}
    (hf : cyclotomicProduct p ℓ s ∣ f) : cyclotomicProduct p (ℓ + 1) s ∣ liftReduction p ℓ f := by
  rw [cyclotomicProduct_dvd_iff hp]
  intro a ha
  have ha1 : ℓ + 2 ≤ a := by simp at ha; omega
  have ha2 : a ≤ ℓ + 1 + s := by simp at ha; omega
  have hζ := isPrimitiveRoot_primitiveRoot hp.ne_zero a
  have hy0 : primitiveRoot p a - 1 ≠ 0 := primitiveRoot_sub_one_ne_zero hp (by omega)
  set ζ := primitiveRoot p a with hζdef
  set ψ : ℤ[X] →+* ℂ := (aeval (ζ - 1) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom with hψ
  have hψX : ψ X = ζ - 1 := by simp [hψ]
  have ht : ∀ b, (ζ - 1) * ψ (binomialQuotient b) = ζ ^ b - 1 := by
    intro b
    have h := congrArg ψ (X_mul_binomialQuotient b)
    rw [map_mul, hψX, map_sub, map_pow, map_add, hψX, map_one, sub_add_cancel] at h
    exact h
  have hζp : IsPrimitiveRoot (ζ ^ p) (p ^ (a - 1)) := by
    have := isPrimitiveRoot_pow_prime_pow hp.ne_zero (m := 1) (by omega) hζ
    rwa [pow_one] at this
  have hU : ∀ u ∈ liftUnits p ℓ, u < p ^ (a - 1) := by
    intro u hu
    simp only [liftUnits, Finset.mem_filter, Finset.mem_Icc] at hu
    have hne : u ≠ p ^ (ℓ + 1) := by
      rintro rfl
      exact hu.2 (dvd_pow_self p (Nat.succ_ne_zero ℓ))
    have : p ^ (ℓ + 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hnode : ∀ u ∈ liftUnits p ℓ, IsPrimitiveRoot (ζ ^ (p * u)) (p ^ (a - 1)) := by
    intro u hu
    rw [pow_mul]
    apply hζp.pow_of_coprime
    simp only [liftUnits, Finset.mem_filter] at hu
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hu.2).symm
  have hinj : ∀ u ∈ liftUnits p ℓ, ∀ v ∈ liftUnits p ℓ,
      ψ (binomialQuotient (p * u)) = ψ (binomialQuotient (p * v)) → u = v := by
    intro u hu v hv huv
    have h1 := ht (p * u)
    rw [huv, ht (p * v), pow_mul, pow_mul] at h1
    exact hζp.pow_inj (hU v hv) (hU u hu) (sub_left_injective h1) |>.symm
  set W := aeval (C X * X : Polynomial ℤ[X]) f with hW
  have hroot : ∀ u ∈ liftUnits p ℓ, eval (ψ (binomialQuotient (p * u))) (W.map ψ) = 0 := by
    intro u hu
    rw [eval_map, hW, eval₂_aeval_C_X_mul_X, hψX, ht (p * u)]
    exact aeval_of_cyclotomicProduct_dvd hp.ne_zero hf (j := a - 1) (by simp; omega) (hnode u hu)
  have hdvd : (liftNodePolynomial p ℓ).map ψ ∣ W.map ψ := by
    rw [liftNodePolynomial, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_dvd_of_coprime ?_ fun u hu => dvd_iff_isRoot.2 (hroot u hu)
    intro u hu v hv huv
    exact isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.2 fun h => huv (hinj u hu v hv h)))
  have hmod : (W %ₘ liftNodePolynomial p ℓ).map ψ = 0 := by
    rw [map_modByMonic ψ (liftNodePolynomial_monic ℓ),
      (modByMonic_eq_zero_iff_dvd ((liftNodePolynomial_monic ℓ).map ψ)).2 hdvd]
  have : ψ (liftReduction p ℓ f) = 0 := by
    rw [liftReduction_eq, eval_map_complex, hmod, eval_zero]
  exact this

theorem cyclotomicProduct_dvd_liftMap (hp : p.Prime) {ℓ s : ℕ} {f : ℤ[X]}
    (hf : cyclotomicProduct p ℓ s ∣ f) : cyclotomicProduct p ℓ (s + 1) ∣ liftMap p ℓ s f := by
  apply cyclotomicProduct_dvd_of_dvd_X_pow_mul hp (m := liftWeight p ℓ)
  rw [X_pow_mul_liftMap hp, cyclotomicProduct_dvd_iff hp]
  intro j hj
  have hj1 : ℓ + 1 ≤ j := by simp at hj; omega
  have hj2 : j ≤ ℓ + s + 1 := by simp at hj; omega
  have hζ := isPrimitiveRoot_primitiveRoot hp.ne_zero j
  have hD := cyclotomicProduct_dvd_liftReduction hp hf
  simp only [liftNumerator, map_sub, map_mul]
  have hfirst : aeval (primitiveRoot p j - 1) (shiftedCyclotomic p (ℓ + s + 1)) *
      aeval (primitiveRoot p j - 1) f = 0 := by
    rcases Nat.lt_or_ge j (ℓ + s + 1) with h | h
    · rw [aeval_of_cyclotomicProduct_dvd hp.ne_zero hf (j := j) (by simp; omega) hζ, mul_zero]
    · have hj : j = ℓ + s + 1 := by omega
      subst hj
      rw [aeval_shiftedCyclotomic hp.ne_zero hζ, zero_mul]
  have hsecond : aeval (primitiveRoot p j - 1) (shiftedCyclotomic p (ℓ + 1)) *
      aeval (primitiveRoot p j - 1) (liftReduction p ℓ f) = 0 := by
    rcases Nat.lt_or_ge j (ℓ + 2) with h | h
    · have hj : j = ℓ + 1 := by omega
      subst hj
      rw [aeval_shiftedCyclotomic hp.ne_zero hζ, zero_mul]
    · rw [aeval_of_cyclotomicProduct_dvd hp.ne_zero hD (j := j) (by simp; omega) hζ, mul_zero]
  rw [mul_assoc, hfirst, mul_assoc, hsecond, mul_zero, mul_zero, sub_zero]

end B0103
