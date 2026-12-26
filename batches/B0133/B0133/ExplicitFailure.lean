module

public import B0057.Failure
public import B0133.CorrelationExplicit
public import B0133.SecondMoment
public import B0133.ParameterCount

@[expose] public section

namespace B0133

open Finset B0057 B0057.Statements
open scoped BigOperators ComplexConjugate Classical

theorem explicitFailure_of_admissible {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (M : ℕ) (η : ℝ) (n : ℕ)
    (hT : 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n) :
    ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
      (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
      ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
        ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
          ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
            1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
            ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, failureConstant p k / m ≤
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨C, hCdef⟩ : ∃ C, C = cubeCorrelationConstant p k := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact cubeCorrelationConstant_nonneg p k
  have hC : CubeCorrelationBound p k a b C := by
    rw [hCdef]
    exact cubeCorrelationBound_cubeCorrelationConstant p k a b hk ha hb hab hba
  rw [← hCdef] at hT
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / (2 * (1 + 2 * C) * (M + 1)) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  obtain ⟨V, hV⟩ := exists_card_filter_ge A.family hq he M n (k + 1) hτ
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  obtain ⟨ξ, η', hcorr⟩ := exists_correlation W
  refine ⟨fun x => (AddCircle.toCircle (phase p (W x)) : ℂ), fun x => norm_toCircle _,
    ⟨_, A.isNonclassicalPoly_correlation V.2 ξ η', hcorr⟩,
    hcorr.trans (norm_expect_mul_conj_le_gowersNorm _ _
      (A.isNonclassicalPoly_correlation V.2 ξ η')), ?_⟩
  refine ⟨univ.filter fun h : Fin M → Fin n → ZMod q =>
      ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h W π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h W 0) π| ≤ τ,
    ?_, fun h hh m hm1 hmM P hP hcm F => ?_⟩
  · refine le_trans ?_ hV
    have hcard : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_mul]
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have hLR : (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) ≤
        (p : ℝ) ^ (5 * cubeParameterExponent k M) := by
      exact_mod_cast card_cubeParameter_le_cubeParameterExponent A M
    have hτ2 : 1 / τ ^ 2 = 4 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 := by
      rw [hτdef]
      field_simp
      ring
    have hr : ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) = ((M + 2 * k + 4 : ℕ) : ℝ) := by
      congr 1
      ring
    have hpow : (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) *
        (p : ℝ) ^ (5 * cubeParameterExponent k M) =
        (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by
      rw [← pow_add]
      congr 1
      ring
    have hX0 : 0 ≤ 4 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 := by positivity
    have key : 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2 ≤ η := by
      calc 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2
          = 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by ring
        _ ≤ 2 * (p : ℝ) ^ (5 * cubeParameterExponent k M) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by
          gcongr
        _ = 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
            (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) / p ^ n := by
          rw [hτ2, ← hpow, hr]
          ring
        _ ≤ η := by
          rw [div_le_iff₀ hpn]
          exact hT
    linarith
  · have hD := (mem_filter.1 hh).2
    have hkey := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC V h hD P hP F
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hτC : τ * (1 + 2 * C) ≤ 1 / (2 * m) := by
      rw [hτdef]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfin : 1 / (2 * m) ≤ (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p (W (x + ∑ i, a i • h i))) : ℂ))‖ := by
      have : 1 / (m : ℝ) - 1 / (2 * m) = 1 / (2 * m) := by field_simp; ring
      linarith
    have e : failureConstant p k / (m : ℝ) = (1 / (2 * m)) / (2 + C * 2 ^ (k + 2)) := by
      rw [failureConstant, ← hCdef, div_div, div_div]
      congr 1
      ring
    rw [e, div_le_iff₀ hden]
    linarith [hfin]

end B0133
