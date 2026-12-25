module

public import B0115.DegreeCount
public import B0115.RelativePattern
public import B0115.Statements.Main

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators ComplexConjugate Classical

theorem succ_le_pow_self {p : ℕ} (hp : 2 ≤ p) (M : ℕ) : M + 1 ≤ p ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ]
    have := Nat.one_le_pow M p (by omega)
    nlinarith

theorem le_pow_self_of_two_le {p : ℕ} (hp : 2 ≤ p) (M : ℕ) : M ≤ p ^ M :=
  (Nat.le_succ M).trans (succ_le_pow_self hp M)

theorem rpow_neg_div_four_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p : ℝ) ^ (-(n : ℝ) / 4) = ((p : ℝ) ^ ((n : ℝ) / 4))⁻¹ := by
  rw [neg_div, Real.rpow_neg (by positivity)]

theorem rpow_neg_div_two_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p : ℝ) ^ (-(n : ℝ) / 2) = (((p : ℝ) ^ ((n : ℝ) / 4)) ^ 2)⁻¹ := by
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

theorem pow_eq_rpow_div_four_pow {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p : ℝ) ^ n = ((p : ℝ) ^ ((n : ℝ) / 4)) ^ 4 := by
  rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 4)), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

namespace AdmissibleFamily

open B0057.AdmissibleFamily

variable {p q a b k : ℕ} [hp : Fact p.Prime] [NeZero q] (A : AdmissibleFamily p q a b k)

theorem card_sq_mul_le (M B : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (p : ℝ) ^ B) :
    (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) * x ^ 2 ≤
      (p : ℝ) ^ (5 * 2 ^ (k + 2) * (M + 1) ^ (k - 1) + 2 * (M + (k + 1 + 1 + (k + 1 + 1))) +
        2 * B) := by
  have hp2 := hp.out.two_le
  set r := M + (k + 1 + 1 + (k + 1 + 1)) with hr
  set Y := (M + 1) ^ (k - 1) with hY
  have hN : Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) ≤
      p ^ (5 * Y * 2 ^ (k + 1)) := by
    rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left ((AdmissibleFamily.card_derivSubgroup_one_le A) M) _
  have hN' : (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ≤
      (p : ℝ) ^ (5 * Y * 2 ^ (k + 1)) := by exact_mod_cast hN
  have hr' : (r : ℝ) ≤ (p : ℝ) ^ r := by exact_mod_cast le_pow_self_of_two_le hp2 r
  calc (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
        ((r : ℝ) * (p : ℝ) ^ r) * x ^ 2
      ≤ ((p : ℝ) ^ (5 * Y * 2 ^ (k + 1))) ^ 2 * ((p : ℝ) ^ r * (p : ℝ) ^ r) *
          ((p : ℝ) ^ B) ^ 2 := by gcongr
    _ = (p : ℝ) ^ (5 * 2 ^ (k + 2) * Y + 2 * r + 2 * B) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring

theorem exists_card_not_translateApproximation_le {e : ℕ} (hq : q = p ^ e) (he : 1 ≤ e)
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k + 1 ≤ p * a + b)
    (hba : k + 1 ≤ a + p * b) : ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ M n : ℕ,
      ((univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
          (fun x => (AddCircle.toCircle (phase p
            ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          (Fintype.card (A.family.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  have hp0 := hp.out.pos
  have hp2 := hp.out.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨C₀, hC0, hC⟩ := exists_cubeCorrelationBound p k a b (by omega) ha hb hab hba
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (1 + 2 * C₀) hp1
  refine ⟨2 + C₀ * 2 ^ (k + 2), by positivity, 5 * 2 ^ (k + 2) + 4 * k + 10 + 2 * B,
    fun M n => ?_⟩
  set u : ℝ := (p : ℝ) ^ ((n : ℝ) / 4) with hu
  have hu0 : 0 < u := by positivity
  set τ : ℝ := u⁻¹ / (1 + 2 * C₀) with hτ
  have hτ0 : 0 < τ := by positivity
  have hsub : (univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
      ¬ TranslateApproximation k (2 + C₀ * 2 ^ (k + 2)) ((p : ℝ) ^ (-(n : ℝ) / 4))
        (fun x => (AddCircle.toCircle (phase p
          ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2) ⊆
      univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ (AffineInvariantFamily.relativeDistance A.family) (k + 1) Vh.2 Vh.1 ≤ τ := by
    intro Vh
    simp only [mem_filter, mem_univ, true_and]
    intro hnot hle
    apply hnot
    intro P hP F
    have hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw Vh.2 (Vh.1 : (Fin n → ZMod q) → ResidueTriple p) π -
          A.family.cubeLaw (AffineInvariantFamily.restriction Vh.2
            (Vh.1 : (Fin n → ZMod q) → ResidueTriple p) 0) π| ≤ τ := by
      rw [(AffineInvariantFamily.lawDistance_eq_relativeDistance A.family)]
      exact hle
    have key := A.norm_expect_sub_le_mul_expect_norm (by omega) ha hb hC0 hC Vh.1 Vh.2 hD P hP F
    have hτC : τ * (1 + 2 * C₀) = (p : ℝ) ^ (-(n : ℝ) / 4) := by
      have h12 : (1 + 2 * C₀) ≠ 0 := by positivity
      rw [rpow_neg_div_four_eq hp0 n, ← hu, hτ]
      field_simp
    change _ ≤ (2 + C₀ * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p
          ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • Vh.2 i))) : ℂ))‖ + _
    linarith
  have hcount := (AffineInvariantFamily.card_relativeDistance_gt_le A.family) hq he M n (k + 1) hτ0
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (hcount.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hbound := (AdmissibleFamily.card_sq_mul_le A) M B (x := 1 + 2 * C₀) (by positivity) hB.le
  set Y := (M + 1) ^ (k - 1) with hY
  have hY1 : M + 1 ≤ Y := by
    rw [hY]
    calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp : 5 * 2 ^ (k + 2) * Y + 2 * (M + (k + 1 + 1 + (k + 1 + 1))) + 2 * B ≤
      (5 * 2 ^ (k + 2) + 4 * k + 10 + 2 * B) * Y := by
    nlinarith [Nat.mul_le_mul_left (4 * k + 8 + 2 * B) (show 1 ≤ Y by omega)]
  have hpow := pow_le_pow_right₀ hp1.le hexp
  have h12 : (1 + 2 * C₀) ≠ 0 := by positivity
  have hu0' : u ≠ 0 := hu0.ne'
  rw [pow_eq_rpow_div_four_pow hp0 n, rpow_neg_div_two_eq hp0 n, ← hu]
  have e : (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
      (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
        (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / u ^ 4) / τ ^ 2 =
      (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) * (1 + 2 * C₀) ^ 2 * (u ^ 2)⁻¹ := by
    rw [hτ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (hbound.trans hpow) (by positivity)

include A in
theorem exists_quantitative_of_admissible {e : ℕ} (hq : q = p ^ e) (he : 1 ≤ e) (hk : 2 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
      (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  have hp0 := hp.out.pos
  have hp2 := hp.out.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨C, hC0, hC⟩ := exists_cubeCorrelationBound p k a b (by omega) ha hb hab hba
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (2 * (1 + 2 * C)) hp1
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  refine ⟨1 / (2 * (2 + C * 2 ^ (k + 2))), by positivity,
    5 * 2 ^ (k + 2) + 4 * k + 12 + 2 * B, fun M η hη n hn => ?_⟩
  set τ : ℝ := 1 / (2 * (1 + 2 * C) * (M + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨V, hV⟩ := (AffineInvariantFamily.exists_card_relativeDistance_le A.family) hq he M n
    (k + 1) hτ
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  obtain ⟨ξ, η', hcorr⟩ := exists_correlation W
  refine ⟨fun x => (AddCircle.toCircle (phase p (W x)) : ℂ), fun x => norm_toCircle _,
    ⟨_, A.isNonclassicalPoly_correlation V.2 ξ η', hcorr⟩,
    hcorr.trans (norm_expect_mul_conj_le_gowersNorm _ _
      (A.isNonclassicalPoly_correlation V.2 ξ η')), ?_⟩
  refine ⟨univ.filter fun h : Fin M → Fin n → ZMod q =>
      AffineInvariantFamily.relativeDistance A.family (k + 1) h V ≤ τ, ?_,
      fun h hh m hm1 hmM P hP hcm F => ?_⟩
  · refine le_trans ?_ hV
    have hcard : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_mul]
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ M := by exact_mod_cast succ_le_pow_self hp2 M
    have hx : 2 * (1 + 2 * C) * (M + 1) ≤ (p : ℝ) ^ (B + M) := by
      rw [pow_add]
      push_cast at hM1
      exact mul_le_mul hB.le hM1 (by positivity) (by positivity)
    have hbound := (AdmissibleFamily.card_sq_mul_le A) M (B + M) (x := 2 * (1 + 2 * C) * (M + 1))
      (by positivity) hx
    set Y := (M + 1) ^ (k - 1) with hY
    have hY1 : M + 1 ≤ Y := by
      rw [hY]
      calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
        _ ≤ (M + 1) ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hexp : 5 * 2 ^ (k + 2) * Y + 2 * (M + (k + 1 + 1 + (k + 1 + 1))) + 2 * (B + M) ≤
        (5 * 2 ^ (k + 2) + 4 * k + 12 + 2 * B) * Y := by
      nlinarith [Nat.mul_le_mul_left (4 * k + 8 + 2 * B) (show 1 ≤ Y by omega)]
    have hpow := (hbound.trans (pow_le_pow_right₀ hp1.le hexp)).trans hn
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have h1 : (1 + 2 * C) ≠ 0 := by positivity
    have h2 : ((M : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (p : ℝ) ^ n ≠ 0 := hpn.ne'
    have e : (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2 =
        (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
          (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
            (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) *
          (2 * (1 + 2 * C) * (M + 1)) ^ 2 / p ^ n := by
      rw [hτdef]
      field_simp
    have hX : (Fintype.card (Finset (Fin (k + 1)) → A.family.derivSubgroup M 1) : ℝ) ^ 2 *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2 ≤ η := by
      rw [e, div_le_iff₀ hpn]
      exact hpow
    linarith
  · have hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h W π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h W 0) π| ≤ τ := by
      rw [(AffineInvariantFamily.lawDistance_eq_relativeDistance A.family)]
      exact (mem_filter.1 hh).2
    have hkey := A.norm_expect_sub_le_mul_expect_norm (by omega) ha hb hC0 hC V h hD P hP F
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
    have e : 1 / (2 * (2 + C * 2 ^ (k + 2))) / (m : ℝ) =
        (1 / (2 * m)) / (2 + C * 2 ^ (k + 2)) := by
      rw [div_div, div_div]
      congr 1
      ring
    rw [e, div_le_iff₀ hden]
    linarith [hfin]

end AdmissibleFamily

end B0115
