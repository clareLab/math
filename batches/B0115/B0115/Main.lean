module

public import B0115.Transfer
public import B0115.Asymptotic

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators ComplexConjugate Classical

theorem primeField_degree_bound {p k : ℕ} (hp : 2 ≤ p) (hk : p + 3 ≤ k) :
    k + 1 ≤ 2 + p * (k - p - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  rw [show p + 3 + t - p - 1 = t + 2 by omega]
  nlinarith

theorem primeSquare_degree_bound {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    k + 1 ≤ 1 + p * (k - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  rw [show t + 2 - 1 = t + 1 by omega]
  nlinarith

theorem translateBoundPrimeField :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ M n : ℕ,
        (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
          fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M)) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC, D, h⟩ :=
    AdmissibleFamily.exists_card_not_translateApproximation_le
      (PrimeField.polynomialAdmissible (p := p) k hk)
      (e := 1)
      (pow_one p).symm le_rfl (by omega) (by norm_num) (by omega) (by omega)
      (primeField_degree_bound hp2 hk)
  refine ⟨C, hC, D, fun M n => ?_⟩
  calc _ = ((univ.filter fun Vh : (PrimeField.polynomialFamily p k).carrier n ×
          (Fin M → Fin n → ZMod p) => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (fun x => (AddCircle.toCircle (phase p
              ((Vh.1 : (Fin n → ZMod p) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeFieldTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h M n
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeFieldTriples_iff k n), card_fun_fun]
        rfl

theorem translateBoundPrimeSquare :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ M n : ℕ,
        (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
          fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC, D, h⟩ :=
    AdmissibleFamily.exists_card_not_translateApproximation_le
      (PrimeSquare.admissible (p := p) k hk) (e := 2) rfl
      (by norm_num) hk le_rfl (by omega) (by omega) (primeSquare_degree_bound hp2 hk)
  refine ⟨C, hC, D, fun M n => ?_⟩
  calc _ = ((univ.filter fun Vh : (PrimeSquare.family p k).carrier n ×
          (Fin M → Fin n → ZMod (p ^ 2)) => ¬ TranslateApproximation k C
            ((p : ℝ) ^ (-(n : ℝ) / 4)) (fun x => (AddCircle.toCircle (phase p
              ((Vh.1 : (Fin n → ZMod (p ^ 2)) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeSquareTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h M n
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeSquareTriples_iff k n), card_fun_fun_sq]
        rfl

theorem quantitativeStrongInverseFailsPrimeField : QuantitativeStrongInverseFailsPrimeField := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  exact AdmissibleFamily.exists_quantitative_of_admissible
    (PrimeField.polynomialAdmissible (p := p) k hk) (e := 1)
    (pow_one p).symm le_rfl (by omega) (by norm_num) (by omega) (by omega)
    (primeField_degree_bound hp2 hk)

theorem quantitativeStrongInverseFailsPrimeSquare :
    QuantitativeStrongInverseFailsPrimeSquare := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨c, hc, D, h⟩ := AdmissibleFamily.exists_quantitative_of_admissible
    (PrimeSquare.admissible (p := p) k hk)
    (e := 2) rfl (by norm_num) hk le_rfl (by omega) (by omega)
    (primeSquare_degree_bound hp2 hk)
  refine ⟨c, hc, D, fun M η hη n hn => ?_⟩
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := h M η hη n hn
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    rw [Nat.cast_pow, ← pow_mul, mul_assoc]
  rw [← e]
  exact hH

theorem translateRecoveryPrimeField :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∀ M₀ M n : ℕ, 1 ≤ M₀ → M₀ ≤ M →
      (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (2 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M)) := by
  intro p _ k hk M₀ M n _ hM
  have h := card_not_translateRecovery_le (PrimeField.polynomialFamily p k) (e := 1) (k := k)
    (pow_one p).symm (dvd_refl p) (by omega) {1} (n := n) hM
    PrimeField.exists_smul_reduceVector_ne_zero (PrimeField.exists_productFunction k)
  calc _ = ((univ.filter fun Vh : (PrimeField.polynomialFamily p k).carrier n ×
          (Fin M → Fin n → ZMod p) => ¬ TranslateRecovery (fun x => (AddCircle.toCircle
            (phase p ((Vh.1 : (Fin n → ZMod p) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeFieldTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeFieldTriples_iff k n), card_fun_fun]

theorem translateRecoveryPrimeSquare :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∀ M₀ M n : ℕ, 1 ≤ M₀ → M₀ ≤ M →
      (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (4 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk M₀ M n _ hM
  have h := card_not_translateRecovery_le (PrimeSquare.family p k) (e := 2) (k := k) rfl
    (dvd_pow_self p two_ne_zero) (by omega) {c : ZMod (p ^ 2) | c = 1 ∨ c = p} (n := n) hM
    PrimeSquare.exists_smul_reduceVector_ne_zero (PrimeSquare.exists_productFunction k)
  calc _ = ((univ.filter fun Vh : (PrimeSquare.family p k).carrier n ×
          (Fin M → Fin n → ZMod (p ^ 2)) => ¬ TranslateRecovery (fun x => (AddCircle.toCircle
            (phase p ((Vh.1 : (Fin n → ZMod (p ^ 2)) → ResidueTriple p) x)) : ℂ)) Vh.2).card :
              ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeSquareTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeSquareTriples_iff k n), card_fun_fun_sq,
          Nat.cast_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]

theorem translateThresholdPrimeField :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ C c₀ C₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
        ((M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
          (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
            fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
              (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) * ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))) ∧
        (C₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ M →
          (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
            fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) * ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC, D, hlow⟩ := translateBoundPrimeField p k hk
  obtain ⟨c₀, hc₀, n₁, hn₁⟩ := exists_lower_threshold (k := k) (by omega) D
  obtain ⟨C₀, hC₀, n₂, hn₂⟩ := exists_upper_threshold hp2 (k := k) (by omega) 2
  refine ⟨C, c₀, C₀, hC, hc₀, hC₀, max n₁ n₂, fun n M hn => ⟨fun hM => ?_, fun hM => ?_⟩⟩
  · refine (hlow M n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_mul_rpow_neg_le (by omega) (hn₁ n M ((le_max_left _ _).trans hn) hM)
  · obtain ⟨M₀, hM₀1, hM₀M, hM₀⟩ := hn₂ n M ((le_max_right _ _).trans hn) hM
    exact (translateRecoveryPrimeField p k hk M₀ M n hM₀1 hM₀M).trans
      (mul_le_mul_of_nonneg_right hM₀ (by positivity))

theorem translateThresholdPrimeSquare :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 3 ≤ k → ∃ C c₀ C₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
        ((M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
          (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
            fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
              (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) *
            ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))) ∧
        (C₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ M →
          (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
            fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) *
            ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC, D, hlow⟩ := translateBoundPrimeSquare p k (by omega)
  obtain ⟨c₀, hc₀, n₁, hn₁⟩ := exists_lower_threshold (k := k) (by omega) D
  obtain ⟨C₀, hC₀, n₂, hn₂⟩ := exists_upper_threshold hp2 (k := k) hk 4
  refine ⟨C, c₀, C₀, hC, hc₀, hC₀, max n₁ n₂, fun n M hn => ⟨fun hM => ?_, fun hM => ?_⟩⟩
  · refine (hlow M n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_mul_rpow_neg_le (by omega) (hn₁ n M ((le_max_left _ _).trans hn) hM)
  · obtain ⟨M₀, hM₀1, hM₀M, hM₀⟩ := hn₂ n M ((le_max_right _ _).trans hn) hM
    exact (translateRecoveryPrimeSquare p k (by omega) M₀ M n hM₀1 hM₀M).trans
      (mul_le_mul_of_nonneg_right hM₀ (by positivity))

end B0115
