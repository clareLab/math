module

public import B0156.Elementary.NonRedundancy
public import B0156.Elementary.PairFamily
public import B0156.Elementary.ProductBelow
public import B0156.Elementary.SiteVector

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma productVector_zero {i j : Fin n} (g : Config n → ℂ) :
    productVector (i := i) (j := j) 0 g = 0 := by
  funext U
  simp [productVector]

lemma localTerm_mulVec_pairVector (M : TwoQubitMatrix) (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ)
    (k₀ : Fin (n / 2)) :
    localTerm M (pairFirst k₀) (pairSecond k₀) *ᵥ pairVector χ =
      pairVector (Function.update χ k₀ (M *ᵥ χ k₀)) := by
  rw [pairVector_eq_productVector χ k₀,
    localTerm_mulVec_productVector M (pairFirst_ne_pairSecond k₀ k₀),
    pairVector_eq_productVector (Function.update χ k₀ (M *ᵥ χ k₀)) k₀, Function.update_self]
  congr 1
  funext R
  refine prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hk)]

lemma pairVector_eq_zero_of_eq_zero (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) {k : Fin (n / 2)}
    (hk : χ k = 0) : pairVector χ = 0 := by
  funext U
  simp only [pairVector, Pi.zero_apply]
  exact prod_eq_zero (mem_univ k) (by rw [hk]; rfl)

theorem nonRedundant_pairSet {M : TwoQubitMatrix} {u v : Fin 2 × Fin 2 → ℂ} (hu : u ≠ 0)
    (hMu : M *ᵥ u = 0) (hMv : M *ᵥ v ≠ 0) : NonRedundant M (pairSet n) := by
  classical
  intro T hT
  obtain ⟨k₀, -, rfl⟩ := mem_image.mp hT
  have hv : v ≠ 0 := fun h => hMv (by rw [h, mulVec_zero])
  refine ⟨pairVector fun k => if k = k₀ then v else u, fun T' hT' hne => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hT'
    have hk : k ≠ k₀ := fun h => hne (by rw [h])
    rw [localTerm_mulVec_pairVector]
    refine pairVector_eq_zero_of_eq_zero _ (k := k) ?_
    rw [Function.update_self]
    simp [hk, hMu]
  · rw [localTerm_mulVec_pairVector]
    refine pairVector_ne_zero _ fun k => ?_
    by_cases hk : k = k₀
    · subst hk
      rw [Function.update_self]
      simpa using hMv
    · rw [Function.update_of_ne hk]
      simpa [hk] using hu

theorem nonRedundant_singleton {M : TwoQubitMatrix} {v : Fin 2 × Fin 2 → ℂ} (hMv : M *ᵥ v ≠ 0)
    (k₀ : Fin (n / 2)) : NonRedundant M {(pairFirst k₀, pairSecond k₀)} := by
  classical
  intro T hT
  rw [mem_singleton] at hT
  subst hT
  have hv : v ≠ 0 := fun h => hMv (by rw [h, mulVec_zero])
  refine ⟨pairVector fun _ => v, fun T' hT' hne => absurd (mem_singleton.mp hT') hne, ?_⟩
  rw [localTerm_mulVec_pairVector]
  refine pairVector_ne_zero _ fun k => ?_
  by_cases hk : k = k₀
  · subst hk
    rw [Function.update_self]
    exact hMv
  · rw [Function.update_of_ne hk]
    exact hv

lemma siteVector_update_pair (φ : Fin n → Fin 2 → ℂ) {i j : Fin n} (hij : i ≠ j)
    (x y : Fin 2 → ℂ) :
    productVector (i := i) (j := j) (kronVector x y)
        (fun R => ∏ k ∈ (univ.erase i).erase j, φ k (bit R k)) =
      siteVector (Function.update (Function.update φ i x) j y) := by
  rw [siteVector_eq_productVector _ hij, Function.update_self,
    Function.update_of_ne hij, Function.update_self]
  congr 1
  funext R
  refine prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := ne_of_mem_erase hk
  have hki : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
  rw [Function.update_of_ne hkj, Function.update_of_ne hki]

theorem nonRedundant_halves {A B : Matrix (Fin 2) (Fin 2) ℂ} {a a' b b' : Fin 2 → ℂ}
    (ha : A *ᵥ a ≠ 0) (ha' : a' ≠ 0) (hAa' : A *ᵥ a' = 0) (hb : B *ᵥ b ≠ 0) (hb' : b' ≠ 0)
    (hBb' : B *ᵥ b' = 0) : NonRedundant (A ⊗ₖ B) (lowerHalf n ×ˢ upperHalf n) := by
  classical
  intro T hT
  obtain ⟨hi, hj⟩ := mem_product.mp hT
  have hij : T.1 ≠ T.2 := ne_of_lower_upper hi hj
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, mulVec_zero])
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, mulVec_zero])
  set φ : Fin n → Fin 2 → ℂ := fun k => if k = T.1 then a else if k = T.2 then b
    else if k ∈ lowerHalf n then a' else b' with hφ
  have hφ1 : φ T.1 = a := by simp [hφ]
  have hφ2 : φ T.2 = b := by simp [hφ, Ne.symm hij]
  have hφne : ∀ k, φ k ≠ 0 := fun k => by
    simp only [hφ]
    split_ifs
    exacts [ha0, hb0, ha', hb']
  refine ⟨siteVector φ, fun T' hT' hne => ?_, ?_⟩
  · obtain ⟨hi', hj'⟩ := mem_product.mp hT'
    have hij' : T'.1 ≠ T'.2 := ne_of_lower_upper hi' hj'
    rw [siteVector_eq_productVector φ hij', localTerm_mulVec_productVector _ hij',
      kronecker_mulVec_kronVector]
    by_cases h1 : T'.1 = T.1
    · have h2 : T'.2 ≠ T.2 := fun h => hne (Prod.ext h1 h)
      have h2' : T'.2 ≠ T.1 := fun h => ne_of_lower_upper hi hj' h.symm
      have hφ' : φ T'.2 = b' := by
        simp only [hφ, h2', h2, ↓reduceIte, (mem_upperHalf.mp hj'), mem_lowerHalf]
      rw [hφ', hBb', kronVector_zero_right, productVector_zero]
    · have h1' : T'.1 ≠ T.2 := fun h => ne_of_lower_upper hi' hj h
      have hφ' : φ T'.1 = a' := by
        simp only [hφ, h1, h1', ↓reduceIte, hi']
      rw [hφ', hAa', kronVector_zero_left, productVector_zero]
  · rw [siteVector_eq_productVector φ hij, localTerm_mulVec_productVector _ hij,
      kronecker_mulVec_kronVector, siteVector_update_pair φ hij]
    refine siteVector_ne_zero _ fun k => ?_
    by_cases hk2 : k = T.2
    · rw [hk2, Function.update_self, hφ2]
      exact hb
    · rw [Function.update_of_ne hk2]
      by_cases hk1 : k = T.1
      · rw [hk1, Function.update_self, hφ1]
        exact ha
      · rw [Function.update_of_ne hk1]
        exact hφne k

lemma distinctPairs_halves : DistinctPairs (lowerHalf n ×ˢ upperHalf n) := fun _ hT =>
  ne_of_lower_upper (mem_product.mp hT).1 (mem_product.mp hT).2

lemma card_halves : (lowerHalf n ×ˢ upperHalf n).card = n / 2 * ((n + 1) / 2) := by
  rw [card_product, card_lowerHalf, card_upperHalf]

end B0156
