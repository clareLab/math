module

public import B0057.Main
public import B0133.ConstantBound
public import B0133.ExplicitFailure
public import B0133.Threshold

@[expose] public section

namespace B0133

open B0057 B0057.Statements B0133.Statements
open scoped BigOperators ComplexConjugate

theorem explicitFailurePrimeField : ExplicitFailurePrimeField := by
  intro p _ k hk
  refine ⟨failureConstant_bounds p k, fun M η n hT => ?_⟩
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  exact explicitFailure_of_admissible (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
    (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) hk) M η n hT

theorem explicitFailurePrimeSquare : ExplicitFailurePrimeSquare := by
  intro p _ k hk
  refine ⟨failureConstant_bounds p k, fun M η n hT => ?_⟩
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := explicitFailure_of_admissible (q := p ^ 2) (e := 2)
    rfl (by norm_num) (by omega) le_rfl (by omega) (by omega) hba
    (PrimeSquare.admissible (t + 2) hk) M η n hT
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    push_cast
    rw [← pow_mul, mul_assoc]
  rw [← e]
  exact hH

theorem polynomialThresholdPrimeField (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : p + 3 ≤ k) :
    ∃ K : ℝ, ∀ (M : ℕ) (η : ℝ), 0 < η →
    ∀ n : ℕ, K * (((M : ℝ) + 1) ^ (k - 1) + max 0 (Real.log (1 / η))) ≤ n →
    ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
      (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
      ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
        ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
          ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
            1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
            ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨γ, hγ⟩ := pow_unbounded_of_one_lt ((1 + 2 * cubeCorrelationConstant p k) ^ 2)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ : ℕ) : ℝ), fun M η hη n hn => ?_⟩
  exact (explicitFailurePrimeField p k hk).2 M η n
    (threshold_condition p k (by omega) _ γ hγ.le M hη n hn)

theorem polynomialThresholdPrimeSquare (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ (M : ℕ) (η : ℝ), 0 < η →
    ∀ n : ℕ, K * (((M : ℝ) + 1) ^ (k - 1) + max 0 (Real.log (1 / η))) ≤ n →
    ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
      (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
      ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
        ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
          ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
            1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
            ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨γ, hγ⟩ := pow_unbounded_of_one_lt ((1 + 2 * cubeCorrelationConstant p k) ^ 2)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ : ℕ) : ℝ), fun M η hη n hn => ?_⟩
  exact (explicitFailurePrimeSquare p k hk).2 M η n
    (threshold_condition p k hk _ γ hγ.le M hη n hn)

theorem failureConstant_pos (p k : ℕ) [Fact p.Prime] : 0 < failureConstant p k :=
  lt_of_lt_of_le (by positivity) (failureConstant_bounds p k).1

theorem strongInverseFailsPrimeField_of_threshold :
    B0057.Statements.StrongInverseFailsPrimeField := by
  intro p _ k hk
  obtain ⟨K, hK⟩ := polynomialThresholdPrimeField p k hk
  refine ⟨failureConstant p k, failureConstant_pos p k, fun M η hη => ?_⟩
  refine ⟨⌈K * (((M : ℝ) + 1) ^ (k - 1) + max 0 (Real.log (1 / η)))⌉₊, fun n hn => ?_⟩
  exact hK M η hη n ((Nat.le_ceil _).trans (by exact_mod_cast hn))

theorem strongInverseFailsPrimeSquare_of_threshold :
    B0057.Statements.StrongInverseFailsPrimeSquare := by
  intro p _ k hk
  obtain ⟨K, hK⟩ := polynomialThresholdPrimeSquare p k hk
  refine ⟨failureConstant p k, failureConstant_pos p k, fun M η hη => ?_⟩
  refine ⟨⌈K * (((M : ℝ) + 1) ^ (k - 1) + max 0 (Real.log (1 / η)))⌉₊, fun n hn => ?_⟩
  exact hK M η hη n ((Nat.le_ceil _).trans (by exact_mod_cast hn))

end B0133
