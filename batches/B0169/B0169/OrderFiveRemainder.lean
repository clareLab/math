module

public import B0169.MatchingSubstitution
public import B0169.SymmetricCoefficients

@[expose] public section

namespace B0169

open Module Finset

def matchingSortFun (x : Fin 15) (z : Fin 5) : Fin 5 :=
  if z = pairFirst (matchingFirst x) then 0 else if z = pairSecond (matchingFirst x) then 1
  else if z = pairFirst (matchingSecond x) then 2 else if z = pairSecond (matchingSecond x) then 3
  else 4

def matchingSortInv (x : Fin 15) : Fin 5 → Fin 5 :=
  ![pairFirst (matchingFirst x), pairSecond (matchingFirst x), pairFirst (matchingSecond x),
    pairSecond (matchingSecond x), matchingPoint x]

theorem matchingSortInv_matchingSortFun : ∀ x z, matchingSortInv x (matchingSortFun x z) = z := by
  decide

theorem matchingSortFun_matchingSortInv : ∀ x z, matchingSortFun x (matchingSortInv x z) = z := by
  decide

def matchingSort (x : Fin 15) : Equiv.Perm (Fin 5) where
  toFun := matchingSortFun x
  invFun := matchingSortInv x
  left_inv := matchingSortInv_matchingSortFun x
  right_inv := matchingSortFun_matchingSortInv x

theorem matchingSort_spec : ∀ x : Fin 15,
    matchingOfPairs
        (pairIndex (matchingSortFun x (pairFirst (matchingFirst x)))
          (matchingSortFun x (pairSecond (matchingFirst x))))
        (pairIndex (matchingSortFun x (pairFirst (matchingSecond x)))
          (matchingSortFun x (pairSecond (matchingSecond x)))) = 0 ∧
      matchingSortFun x (pairFirst (matchingFirst x)) = 0 ∧
      matchingSortFun x (pairSecond (matchingFirst x)) = 1 ∧
      matchingSortFun x (pairFirst (matchingSecond x)) = 2 ∧
      matchingSortFun x (pairSecond (matchingSecond x)) = 3 := by
  decide

def exchangePerm : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3

theorem matchingPerm_eq_of {σ : Equiv.Perm (Fin 5)} {x x' : Fin 15}
    (h : matchingMap σ x = x') : (matchingPerm σ).symm x' = x := by
  rw [Equiv.symm_apply_eq, matchingPerm_apply, h]

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

theorem substitutionCoeff_of_not_pairFlipped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {j : Fin 10} (hf : ¬PairFlipped σ j) (i k : Fin b) :
    substitutionCoeff τ σ j i k = if i = k then 1 else 0 := by
  rw [substitutionCoeff, ite_eq_right hf]

theorem substitutionCoeff_of_pairFlipped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {j : Fin 10} (hf : PairFlipped σ j) (i k : Fin b) : substitutionCoeff τ σ j i k = τ i k := by
  rw [substitutionCoeff, ite_eq_left hf]

theorem matchingSubstitute_of_not_swapped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {x x' : Fin 15} (hx : matchingMap σ x = x') (hs : ¬MatchingSwapped σ x)
    (y : Fin 15 → Fin b → Fin b → Dual F W) (a' c' : Fin b) :
    matchingSubstitute τ σ y x' a' c' = ∑ a, ∑ c, (substitutionCoeff τ σ (matchingFirst x) a a' *
      substitutionCoeff τ σ (matchingSecond x) c c') • y x a c := by
  rw [matchingSubstitute, matchingPerm_eq_of hx, ite_eq_right hs]

theorem matchingSubstitute_of_swapped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {x x' : Fin 15} (hx : matchingMap σ x = x') (hs : MatchingSwapped σ x)
    (y : Fin 15 → Fin b → Fin b → Dual F W) (a' c' : Fin b) :
    matchingSubstitute τ σ y x' a' c' = ∑ a, ∑ c, (substitutionCoeff τ σ (matchingFirst x) a c' *
      substitutionCoeff τ σ (matchingSecond x) c a') • y x a c := by
  rw [matchingSubstitute, matchingPerm_eq_of hx, ite_eq_left hs]

theorem sum_sum_ite_smul (y : Fin b → Fin b → Dual F W) (a' c' : Fin b) :
    ∑ a, ∑ c, ((if a = a' then (1 : F) else 0) * if c = c' then 1 else 0) • y a c = y a' c' := by
  simp only [ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {β : Fin b → W →ₗ[F] W →ₗ[F] F} (hfree : FreeCoordinates β) (τ : Fin b → Fin b → F)
  (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {y : Fin 15 → Fin b → Fin b → Dual F W}
  (hy : ∀ (σ : Equiv.Perm (Fin 5)) h, matchingExpansion β y (h ∘ σ) = matchingExpansion β y h)

include hfree hτ hy

theorem matchingSubstitute_eq (σ : Equiv.Perm (Fin 5)) : matchingSubstitute τ σ y = y :=
  eq_of_matchingExpansion_eq hfree fun h => by rw [← matchingExpansion_comp_perm β τ hτ, hy]

theorem remainder_coefficient_eq (x : Fin 15) : y x = y 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := matchingSort_spec x
  have hx : matchingMap (matchingSort x) x = 0 := h0
  have hs : ¬MatchingSwapped (matchingSort x) x := fun hs => hs (by
    change matchingFirst (matchingMap (matchingSort x) x) =
      pairIndex (matchingSortFun x (pairFirst (matchingFirst x)))
        (matchingSortFun x (pairSecond (matchingFirst x)))
    rw [hx, h1, h2]
    rfl)
  have f₁ : ¬PairFlipped (matchingSort x) (matchingFirst x) := fun hf => hf (by
    change matchingSortFun x (pairFirst (matchingFirst x)) = pairFirst (pairIndex
      (matchingSortFun x (pairFirst (matchingFirst x)))
      (matchingSortFun x (pairSecond (matchingFirst x))))
    rw [h1, h2]
    rfl)
  have f₂ : ¬PairFlipped (matchingSort x) (matchingSecond x) := fun hf => hf (by
    change matchingSortFun x (pairFirst (matchingSecond x)) = pairFirst (pairIndex
      (matchingSortFun x (pairFirst (matchingSecond x)))
      (matchingSortFun x (pairSecond (matchingSecond x))))
    rw [h3, h4]
    rfl)
  funext a' c'
  have e := congrFun (congrFun (congrFun (matchingSubstitute_eq hfree τ hτ hy (matchingSort x)) 0)
    a') c'
  rw [matchingSubstitute_of_not_swapped τ hx hs] at e
  simp only [substitutionCoeff_of_not_pairFlipped τ f₁, substitutionCoeff_of_not_pairFlipped τ f₂,
    sum_sum_ite_smul] at e
  exact e

theorem remainder_flip_left (a' c' : Fin b) : ∑ a, τ a a' • y 0 a c' = y 0 a' c' := by
  have e := congrFun (congrFun (congrFun (matchingSubstitute_eq hfree τ hτ hy (Equiv.swap 0 1)) 0)
    a') c'
  have hx : matchingMap (Equiv.swap 0 1) 0 = 0 := by decide
  have hs : ¬MatchingSwapped (Equiv.swap 0 1) 0 := by decide
  have f₁ : PairFlipped (Equiv.swap 0 1) (matchingFirst 0) := by decide
  have f₂ : ¬PairFlipped (Equiv.swap 0 1) (matchingSecond 0) := by decide
  rw [matchingSubstitute_of_not_swapped τ hx hs] at e
  simp only [substitutionCoeff_of_pairFlipped τ f₁, substitutionCoeff_of_not_pairFlipped τ f₂,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  exact e

theorem remainder_exchange (a' c' : Fin b) : y 0 c' a' = y 0 a' c' := by
  have e := congrFun (congrFun (congrFun (matchingSubstitute_eq hfree τ hτ hy exchangePerm) 0)
    a') c'
  have hx : matchingMap exchangePerm 0 = 0 := by decide
  have hs : MatchingSwapped exchangePerm 0 := by decide
  have f₁ : ¬PairFlipped exchangePerm (matchingFirst 0) := by decide
  have f₂ : ¬PairFlipped exchangePerm (matchingSecond 0) := by decide
  rw [matchingSubstitute_of_swapped τ hx hs] at e
  simp only [substitutionCoeff_of_not_pairFlipped τ f₁, substitutionCoeff_of_not_pairFlipped τ f₂,
    sum_sum_ite_smul] at e
  exact e

theorem remainder_eq_zero_of_le {s : ℕ}
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    (hβ : LinearIndependent F β) (a c : Fin b) (ha : s ≤ a.val ∨ s ≤ c.val) : y 0 a c = 0 := by
  have hleft : ∀ a c : Fin b, s ≤ a.val → y 0 a c = 0 := fun a c ha =>
    eq_zero_of_flip_invariant β hβ τ hτ hsym (fun a => y 0 a c)
      (fun a' => remainder_flip_left hfree τ hτ hy a' c) a ha
  rcases ha with ha | hc
  · exact hleft a c ha
  · rw [← remainder_exchange hfree τ hτ hy]
    exact hleft c a hc

end B0169
