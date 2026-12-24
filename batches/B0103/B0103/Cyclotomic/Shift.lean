module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace B0103

open Polynomial Finset

noncomputable def shiftedCyclotomic (p j : ℕ) : ℤ[X] :=
  (cyclotomic (p ^ j) ℤ).comp (X + 1)

noncomputable def cyclotomicProduct (p ℓ C : ℕ) : ℤ[X] :=
  ∏ j ∈ Ioc ℓ (ℓ + C), shiftedCyclotomic p j

noncomputable def primitiveRoot (p j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((p ^ j : ℕ) : ℂ))

noncomputable def shiftMap (p m : ℕ) (V : ℤ[X]) : ℤ[X] :=
  V.comp ((X + 1) ^ (p ^ m) - 1)

variable {p : ℕ}

theorem isPrimitiveRoot_primitiveRoot (hp : p ≠ 0) (j : ℕ) :
    IsPrimitiveRoot (primitiveRoot p j) (p ^ j) :=
  Complex.isPrimitiveRoot_exp (p ^ j) (pow_ne_zero _ hp)

theorem shiftedCyclotomic_monic (j : ℕ) : (shiftedCyclotomic p j).Monic :=
  (cyclotomic.monic _ ℤ).comp_X_add_C 1

theorem cyclotomicProduct_monic (ℓ C : ℕ) : (cyclotomicProduct p ℓ C).Monic :=
  monic_prod_of_monic _ _ fun j _ => shiftedCyclotomic_monic j

theorem aeval_cyclotomic_of_isPrimitiveRoot {μ : ℂ} {N : ℕ} (hN : 0 < N)
    (hμ : IsPrimitiveRoot μ N) : aeval μ (cyclotomic N ℤ) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (hμ.isRoot_cyclotomic hN)

theorem aeval_shiftedCyclotomic {μ : ℂ} (hp : p ≠ 0) {j : ℕ} (hμ : IsPrimitiveRoot μ (p ^ j)) :
    aeval (μ - 1) (shiftedCyclotomic p j) = 0 := by
  rw [shiftedCyclotomic, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  exact aeval_cyclotomic_of_isPrimitiveRoot (pow_pos (Nat.pos_of_ne_zero hp) j) hμ

theorem aeval_of_cyclotomicProduct_dvd (hp : p ≠ 0) {ℓ C : ℕ} {V : ℤ[X]}
    (hV : cyclotomicProduct p ℓ C ∣ V) {j : ℕ} (hj : j ∈ Ioc ℓ (ℓ + C)) {μ : ℂ}
    (hμ : IsPrimitiveRoot μ (p ^ j)) : aeval (μ - 1) V = 0 := by
  obtain ⟨W, rfl⟩ := hV
  rw [map_mul, cyclotomicProduct, map_prod, Finset.prod_eq_zero hj (aeval_shiftedCyclotomic hp hμ),
    zero_mul]

theorem cyclotomicProduct_dvd_of_aeval (hp : p.Prime) {ℓ C : ℕ} {V : ℤ[X]}
    (hV : ∀ j ∈ Ioc ℓ (ℓ + C), aeval (primitiveRoot p j - 1) V = 0) :
    cyclotomicProduct p ℓ C ∣ V := by
  set W : ℤ[X] := V.comp (X - 1) with hW
  have hdvd : ∀ j ∈ Ioc ℓ (ℓ + C), cyclotomic (p ^ j) ℤ ∣ W := by
    intro j hj
    have hpr := isPrimitiveRoot_primitiveRoot hp.ne_zero j
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    rw [cyclotomic_eq_minpoly hpr hpos]
    apply minpoly.isIntegrallyClosed_dvd (hpr.isIntegral hpos)
    rw [hW, aeval_comp]
    simpa using hV j hj
  have hQ : (∏ j ∈ Ioc ℓ (ℓ + C), cyclotomic (p ^ j) ℚ) ∣ W.map (Int.castRingHom ℚ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun j hj => ?_
    · intro a ha b hb hab
      apply cyclotomic.isCoprime_rat
      intro h
      exact hab (Nat.pow_right_injective hp.two_le h)
    · rw [← map_cyclotomic_int]
      exact Polynomial.map_dvd _ (hdvd j hj)
  have hmon : (∏ j ∈ Ioc ℓ (ℓ + C), cyclotomic (p ^ j) ℤ).Monic :=
    monic_prod_of_monic _ _ fun j _ => cyclotomic.monic _ ℤ
  have hZ : (∏ j ∈ Ioc ℓ (ℓ + C), cyclotomic (p ^ j) ℤ) ∣ W := by
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    rw [map_modByMonic _ hmon, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hmon.map _),
      Polynomial.map_prod]
    simpa [map_cyclotomic_int] using hQ
  obtain ⟨U, hU⟩ := hZ
  refine ⟨U.comp (X + 1), ?_⟩
  have h1 : V = W.comp (X + 1) := by
    rw [hW, comp_assoc]
    simp
  rw [h1, hU, mul_comp, cyclotomicProduct, Polynomial.prod_comp]
  rfl

theorem cyclotomicProduct_dvd_iff (hp : p.Prime) {ℓ C : ℕ} {V : ℤ[X]} :
    cyclotomicProduct p ℓ C ∣ V ↔ ∀ j ∈ Ioc ℓ (ℓ + C), aeval (primitiveRoot p j - 1) V = 0 :=
  ⟨fun h _ hj => aeval_of_cyclotomicProduct_dvd hp.ne_zero h hj
    (isPrimitiveRoot_primitiveRoot hp.ne_zero _), cyclotomicProduct_dvd_of_aeval hp⟩

theorem primitiveRoot_sub_one_ne_zero (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    primitiveRoot p j - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have := (isPrimitiveRoot_primitiveRoot hp.ne_zero j).eq_orderOf
  rw [h, orderOf_one] at this
  have h2 : 1 < p ^ j := Nat.one_lt_pow hj.ne' hp.one_lt
  omega

theorem cyclotomicProduct_dvd_of_dvd_X_pow_mul (hp : p.Prime) {ℓ C m : ℕ} {V : ℤ[X]}
    (h : cyclotomicProduct p ℓ C ∣ X ^ m * V) : cyclotomicProduct p ℓ C ∣ V := by
  rw [cyclotomicProduct_dvd_iff hp] at *
  intro j hj
  have := h j hj
  rw [map_mul, map_pow, aeval_X] at this
  have hj0 : 0 < j := by simp at hj; omega
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (primitiveRoot_sub_one_ne_zero hp hj0))

theorem eval_zero_shiftedCyclotomic (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    eval 0 (shiftedCyclotomic p j) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [shiftedCyclotomic, eval_comp]
  simp [eval_one_cyclotomic_prime_pow]

theorem eval_zero_cyclotomicProduct (hp : p.Prime) (ℓ C : ℕ) :
    eval 0 (cyclotomicProduct p ℓ C) = (p : ℤ) ^ C := by
  rw [cyclotomicProduct, eval_prod, Finset.prod_congr rfl fun j hj =>
    eval_zero_shiftedCyclotomic hp (by simp at hj; omega)]
  simp

theorem dvd_eval_zero_of_cyclotomicProduct_dvd (hp : p.Prime) {ℓ C : ℕ} {V : ℤ[X]}
    (h : cyclotomicProduct p ℓ C ∣ V) : (p : ℤ) ^ C ∣ eval 0 V := by
  obtain ⟨W, rfl⟩ := h
  rw [eval_mul, eval_zero_cyclotomicProduct hp]
  exact dvd_mul_right _ _

theorem isPrimitiveRoot_pow_prime_pow {μ : ℂ} (hp : p ≠ 0) {j m : ℕ} (hmj : m ≤ j)
    (hμ : IsPrimitiveRoot μ (p ^ j)) : IsPrimitiveRoot (μ ^ p ^ m) (p ^ (j - m)) := by
  have := hμ.pow_of_dvd (pow_ne_zero m hp) (pow_dvd_pow p hmj)
  rwa [Nat.pow_div hmj (Nat.pos_of_ne_zero hp)] at this

theorem aeval_shiftMap (m : ℕ) (V : ℤ[X]) (z : ℂ) :
    aeval z (shiftMap p m V) = aeval ((z + 1) ^ p ^ m - 1) V := by
  rw [shiftMap, aeval_comp]
  simp

theorem cyclotomicProduct_dvd_shiftMap (hp : p.Prime) {ℓ C m : ℕ} {V : ℤ[X]}
    (h : cyclotomicProduct p ℓ C ∣ V) : cyclotomicProduct p (ℓ + m) C ∣ shiftMap p m V := by
  rw [cyclotomicProduct_dvd_iff hp]
  intro j hj
  rw [aeval_shiftMap, sub_add_cancel]
  have hj' : j - m ∈ Ioc ℓ (ℓ + C) := by simp at hj ⊢; omega
  exact aeval_of_cyclotomicProduct_dvd hp.ne_zero h hj'
    (isPrimitiveRoot_pow_prime_pow hp.ne_zero (by simp at hj; omega)
      (isPrimitiveRoot_primitiveRoot hp.ne_zero j))

theorem shiftMap_mul (m : ℕ) (V W : ℤ[X]) :
    shiftMap p m (V * W) = shiftMap p m V * shiftMap p m W := by
  simp [shiftMap, mul_comp]

theorem shiftMap_add (m : ℕ) (V W : ℤ[X]) :
    shiftMap p m (V + W) = shiftMap p m V + shiftMap p m W := by
  simp [shiftMap, add_comp]

theorem eval_zero_shiftMap (m : ℕ) (V : ℤ[X]) : eval 0 (shiftMap p m V) = eval 0 V := by
  simp [shiftMap, eval_comp]

end B0103
