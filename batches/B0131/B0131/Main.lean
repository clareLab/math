module

public import B0057.PrimeField
public import B0057.PrimeSquare
public import B0131.Failure
public import B0131.Statements.Main

@[expose] public section

namespace B0131

open B0057 B0057.Statements B0131.Statements
open scoped BigOperators ComplexConjugate

theorem strongInverseFailsPrimeFieldInvPrime : StrongInverseFailsPrimeFieldInvPrime := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  exact strongInverseFails_of_admissible_invPrime (q := p) (e := 1) (pow_one p).symm le_rfl
    (by omega) (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) hk)

theorem strongInverseFailsPrimeSquareInvPrime : StrongInverseFailsPrimeSquareInvPrime := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨c, hc, h⟩ := strongInverseFails_of_admissible_invPrime (q := p ^ 2) (e := 2) rfl
    (by norm_num) (by omega) le_rfl (by omega) (by omega) hba (PrimeSquare.admissible (t + 2) hk)
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := hn₀ n hn
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    push_cast
    rw [← pow_mul, mul_assoc]
  rw [← e]
  exact hH

theorem correlatingPolynomialNotRecoverablePrimeField :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
          ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
            1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
            ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
              (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / p ≤
                𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := strongInverseFailsPrimeFieldInvPrime p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, -, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, P₀, hP₀, hcorr, H, hH, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem correlatingPolynomialNotRecoverablePrimeSquare :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
          ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
            1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
            ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
              (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
              (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / p ≤
                𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := strongInverseFailsPrimeSquareInvPrime p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, -, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, P₀, hP₀, hcorr, H, hH, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem rpow_neg_three_halves_le_inv (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

theorem strongInverseFailsPrimeField_of_invPrime (h : StrongInverseFailsPrimeFieldInvPrime) :
    StrongInverseFailsPrimeField := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := h p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem strongInverseFailsPrimeSquare_of_invPrime
    (h : StrongInverseFailsPrimeSquareInvPrime) : StrongInverseFailsPrimeSquare := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := h p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

end B0131
