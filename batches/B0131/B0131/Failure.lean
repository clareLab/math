module

public import B0131.LawInvariance
public import B0131.Translate

@[expose] public section

namespace B0131

open Finset B0057 B0057.Statements
open scoped BigOperators ComplexConjugate Classical

theorem strongInverseFails_of_admissible_invPrime {p q e a b k : ℕ} [hp : Fact p.Prime]
    [NeZero q] (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_cubeCorrelationBound p k a b hk ha hb hab hba
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  refine ⟨1 / (2 * (2 + C * 2 ^ (k + 2))), by positivity, fun M η hη => ?_⟩
  set τ : ℝ := 1 / (2 * (1 + 2 * C) * (M + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  set N : ℝ := (Fintype.card (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) : ℝ)
    with hN
  set r := M + (k + 1 + 1 + (k + 1 + 1)) with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 / η) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨V, hV⟩ := A.family.exists_sum_abs_patternLaw_sub_le hq he M n (s := k + 1) hτ
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  obtain ⟨u, v, hcorr⟩ := exists_translate_correlation W
  have hmem : (fun x => W x + translate p u v) ∈ A.family.carrier n :=
    translate_mem_carrier A V.2 u v
  have hP₀ : IsNonclassicalPoly k (fun x => toCircle (p ^ 2) (W x).2.2) :=
    (A.isNonclassicalPoly n W V.2).2.2
  refine ⟨fun x => (AddCircle.toCircle (phase p (W x + translate p u v)) : ℂ),
    fun x => norm_toCircle _, ⟨_, hP₀, hcorr⟩,
    hcorr.trans (norm_expect_mul_conj_le_gowersNorm _ _ hP₀), ?_⟩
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
    have hpn : (p : ℝ) ^ n₀ ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp1.le hn
    have hpn0 : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have hlt : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 / η < (p : ℝ) ^ n := hn₀.trans_le hpn
    have key : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r / p ^ n) / τ ^ 2 ≤ η := by
      rw [div_lt_iff₀ hη, div_lt_iff₀ (by positivity)] at hlt
      rw [div_le_iff₀ (by positivity), mul_div_assoc', div_le_iff₀ hpn0]
      linarith
    linarith
  · have hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h (fun x => W x + translate p u v) π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h
            (fun x => W x + translate p u v) 0) π| ≤ τ :=
      (sum_abs_patternLaw_sub_add_const A.family h W (translate p u v)).trans_le
        (mem_filter.1 hh).2
    have hkey := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC ⟨_, hmem⟩ h hD P hP F
    dsimp only at hkey
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hτC : τ * (1 + 2 * C) ≤ 1 / (2 * m) := by
      rw [hτdef]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfin : 1 / (2 * m) ≤ (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p
          (W (x + ∑ i, a i • h i) + translate p u v)) : ℂ))‖ := by
      have : 1 / (m : ℝ) - 1 / (2 * m) = 1 / (2 * m) := by field_simp; ring
      linarith
    have e : 1 / (2 * (2 + C * 2 ^ (k + 2))) / (m : ℝ) =
        (1 / (2 * m)) / (2 + C * 2 ^ (k + 2)) := by
      rw [div_div, div_div]
      congr 1
      ring
    rw [e, div_le_iff₀ hden]
    linarith [hfin]

end B0131
