module

public import B0166.Semigroup.CyclicLetters
public import B0166.Contracted.CharZero

@[expose] public section

noncomputable section

namespace B0166

open Finset

theorem signedSum_mem_span {K : Type*} [Field K] {S : Type*} [SemigroupWithZero S]
    (X : Finset S) (ε : S → ℤ) :
    signedSum K X ε ∈ Submodule.span K (contractedOf K '' (X : Set S)) :=
  Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

theorem not_spanPowersNonzero_of_example (F : Type) [Field F] {n d : ℕ}
    (h : SignedZeroPowerExample n d) : ¬ SpanPowersNonzero F n := by
  obtain ⟨S, s, hcomm, -, -, X, ε, -, -, hX, -, hF⟩ := h
  intro hspan
  obtain ⟨hne, hzero⟩ := hF F
  exact hspan S (X : Set S) hX _ (signedSum_mem_span X ε) hne hzero

theorem spanPowersNonzero_one_charZero (F : Type) [Field F] [CharZero F] :
    SpanPowersNonzero F 1 := by
  simpa using spanPowersNonzero_charZero F 2 Nat.prime_two 0

theorem spanPowersNonzero_iff_charZero (F : Type) [Field F] [CharZero F] (n : ℕ) (hn : 0 < n) :
    SpanPowersNonzero F n ↔ n = 1 ∨ IsPrimePow n := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact not_spanPowersNonzero_of_example F
      (signedExample_of_not_isPrimePow n (by omega) hc.2) h
  · rintro (rfl | hpp)
    · exact spanPowersNonzero_one_charZero F
    · obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact spanPowersNonzero_charZero F p hp k

theorem primePowerClassification :
    ∀ n : ℕ, 0 < n →
      ((∀ (F : Type) [Field F] [CharZero F], SpanPowersNonzero F n) ↔ n = 1 ∨ IsPrimePow n) := by
  intro n hn
  constructor
  · intro h
    exact (spanPowersNonzero_iff_charZero ℚ n hn).mp (h ℚ)
  · intro h F _ _
    exact (spanPowersNonzero_iff_charZero F n hn).mpr h

theorem fixedFieldClassification :
    (∀ (F : Type) [Field F] [CharZero F] (n : ℕ), 0 < n →
      (SpanPowersNonzero F n ↔ n = 1 ∨ IsPrimePow n)) ∧
    (∀ n : ℕ, 1 < n → ¬ IsPrimePow n → SignedZeroPowerExample n (2 * n)) :=
  ⟨fun F _ _ n hn => spanPowersNonzero_iff_charZero F n hn,
    fun n hn hpp => signedExample_of_not_isPrimePow n hn hpp⟩

theorem positiveCharacteristicClassification :
    ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
      ∀ n : ℕ, 0 < n →
        (SpanPowersNonzero F n ↔ ∃ a : ℕ, n = p ^ a) ∧
        ((¬ ∃ a : ℕ, n = p ^ a) →
          ∃ (S : Type) (_ : SemigroupWithZero S),
            IsMulCommutative S ∧ Finite S ∧ ProductsVanish (fun x y : S => x * y) (n + 1) ∧
            ∃ X : Finset S, X.card = 2 * p - 1 ∧ 0 ∉ X ∧ InjectivePowers n (X : Set S) ∧
              (∑ x ∈ X, contractedOf F x) ≠ 0 ∧
              contractedPow n (∑ x ∈ X, contractedOf F x) = 0) := by
  intro F _ p _ hp n hn
  refine ⟨⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ spanPowersNonzero_char F p hp a⟩,
    fun hnp => cyclicExample F p hp n hn hnp⟩
  by_contra hnp
  obtain ⟨S, s, hcomm, -, -, X, -, -, hX, hne, hzero⟩ := cyclicExample F p hp n hn hnp
  exact h S (X : Set S) hX _
    (Submodule.sum_mem _ fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) hne hzero

end B0166
