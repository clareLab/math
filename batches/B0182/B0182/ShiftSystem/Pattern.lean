module

public import B0182.ShiftSystem.Space
public import B0182.ShiftSystem.DualFamily
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators Classical ENNReal

theorem ae_tendsto_zero_of_summable_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : ℕ → α → ℝ} {b : ℕ → ℝ} (hX : ∀ n, Measurable (X n))
    (hint : ∀ n, Integrable (fun a => X n a ^ 2) μ) (hb : ∀ n, ∫ a, X n a ^ 2 ∂μ ≤ b n)
    (hbs : Summable b) : ∀ᵐ a ∂μ, Tendsto (fun n => X n a) atTop (𝓝 0) := by
  have hb0 : ∀ n, 0 ≤ b n := fun n =>
    (integral_nonneg fun a => sq_nonneg (X n a)).trans (hb n)
  have hm : ∀ n, Measurable fun a => ENNReal.ofReal (X n a ^ 2) := fun n =>
    ((hX n).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ a, ∑' n, ENNReal.ofReal (X n a ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    have e : ∀ n, ∫⁻ a, ENNReal.ofReal (X n a ^ 2) ∂μ = ENNReal.ofReal (∫ a, X n a ^ 2 ∂μ) :=
      fun n => (ofReal_integral_eq_lintegral_ofReal (hint n)
        (ae_of_all _ fun a => sq_nonneg (X n a))).symm
    simp_rw [e]
    refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal (b n)) ?_
      (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hb n))
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hbs]
    exact ENNReal.ofReal_ne_top
  have h2 := ae_lt_top (Measurable.tsum hm) h1
  filter_upwards [h2] with a ha
  have h3 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top ha.ne
  rw [Nat.cofinite_eq_atTop] at h3
  have h4 : Tendsto (fun n => X n a ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h5
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E] [TopologicalSpace E]
  [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NeZero q] in
theorem coordinateEmbedding_combination {M n : ℕ} (hMn : M ≤ n) (t : Fin M → ZMod q) :
    coordinateEmbedding q n (AffineInvariantFamily.combination (basisFamily q M n) t) =
      coordinateEmbedding q M t := by
  ext j
  rw [coordinateEmbedding_apply, coordinateEmbedding_apply,
    AffineInvariantFamily.combination_apply]
  by_cases hjM : j < M
  · have hjn : j < n := lt_of_lt_of_le hjM hMn
    simp only [hjn, hjM, dite_true, Finset.sum_apply, Pi.smul_apply, basisFamily, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨j, hjM⟩]
    · simp
    · intro i _ hi
      have : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [this]
    · intro h
      exact absurd (mem_univ _) h
  · simp only [hjM, dite_false]
    split_ifs with hjn
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : j ≠ (i : ℕ) := fun h => hjM (h ▸ i.2)
      simp [basisFamily, this]
    · rfl

omit [NeZero q] [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem restriction_basisFamily {M n : ℕ} (hMn : M ≤ n) (V : (ℕ →₀ ZMod q) → E) :
    AffineInvariantFamily.restriction (basisFamily q M n) (restrictionHom q E n V) 0 =
      restrictionHom q E M V := by
  funext t
  simp only [AffineInvariantFamily.restriction, restrictionHom_apply, zero_add,
    coordinateEmbedding_combination hMn]

variable (R : AffineInvariantFamily q E)

noncomputable def patternDeviation (M n s : ℕ) (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (V : (ℕ →₀ ZMod q) → E) : ℝ :=
  AffineInvariantFamily.patternLaw (basisFamily q M n) (restrictionHom q E n V) π -
    R.cubeLaw (restrictionHom q E M V) π

variable {R}

omit [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_patternDeviation [MeasurableSingletonClass E] {M n s : ℕ}
    (π : Finset (Fin s) → (Fin M → ZMod q) → E) : Measurable (patternDeviation R M n s π) :=
  by
  unfold patternDeviation
  exact ((measurable_of_finite fun W => AffineInvariantFamily.patternLaw (basisFamily q M n) W
    π).comp (measurable_restrictionHom n)).sub
    ((measurable_of_finite fun w => R.cubeLaw w π).comp (measurable_restrictionHom M))

omit [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem abs_patternDeviation_le {M n s : ℕ} (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (V : (ℕ →₀ ZMod q) → E) : |patternDeviation R M n s π V| ≤ 1 := by
  have h0 := R.cubeLaw_nonneg (restrictionHom q E M V) π
  have h1 := R.cubeLaw_le_one (restrictionHom q E M V) π
  have h2 : 0 ≤ AffineInvariantFamily.patternLaw (basisFamily q M n) (restrictionHom q E n V) π :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have h3 : AffineInvariantFamily.patternLaw (basisFamily q M n) (restrictionHom q E n V) π ≤ 1 :=
    calc _ ≤ 𝔼 _c : Fin (s + 1) → Fin n → ZMod q, (1 : ℝ) :=
          Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
      _ = 1 := Fintype.expect_const _
  rw [patternDeviation, abs_le]
  constructor <;> linarith

theorem integral_sq_patternDeviation_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    {M n s : ℕ} (hMn : M ≤ n) (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    ∫ V, patternDeviation R M n s π V ^ 2 ∂haarOn (subshift R) ≤
      ((s + 1 + (s + 1) : ℕ) : ℝ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / (p : ℝ) ^ n := by
  have e : (fun V => patternDeviation R M n s π V ^ 2) = fun V =>
      (fun W => (AffineInvariantFamily.patternLaw (basisFamily q M n) W π -
        R.cubeLaw (AffineInvariantFamily.restriction (basisFamily q M n) W 0) π) ^ 2)
        (restrictionHom q E n V) := by
    funext V
    simp only [patternDeviation, restriction_basisFamily hMn]
  rw [e]
  refine (le_of_eq (integral_restriction_haarOn (R := R) n fun W =>
    (AffineInvariantFamily.patternLaw (basisFamily q M n) W π -
      R.cubeLaw (AffineInvariantFamily.restriction (basisFamily q M n) W 0) π) ^ 2)).trans ?_
  exact (R.expect_sq_patternLaw_sub_le (basisFamily q M n) π).trans
    (expect_not_hasLeftInverse_basisFamily_le hq he hMn)

theorem ae_tendsto_patternDeviation {p e : ℕ} [hp : Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M s : ℕ) (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    ∀ᵐ V ∂haarOn (subshift R), Tendsto (fun n => patternDeviation R M n s π V) atTop (𝓝 0) := by
  set r := s + 1 + (s + 1) with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hbs : Summable fun n : ℕ => (r : ℝ) * (p : ℝ) ^ (M + r) / (p : ℝ) ^ (n + M) := by
    have hg := (summable_geometric_of_lt_one (inv_nonneg.2 hp0.le)
      (inv_lt_one_of_one_lt₀ hp1)).mul_left ((r : ℝ) * (p : ℝ) ^ r)
    refine hg.congr fun n => ?_
    rw [inv_pow, pow_add, pow_add]
    field_simp
    rw [hr]
    ring
  have h := ae_tendsto_zero_of_summable_integral_sq (μ := haarOn (subshift R))
    (X := fun n => patternDeviation R M (n + M) s π)
    (fun n => measurable_patternDeviation π)
    (fun n => Integrable.of_bound ((measurable_patternDeviation π).pow_const 2).aestronglyMeasurable
      1 (ae_of_all _ fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have := abs_patternDeviation_le (R := R) (n := n + M) π V
        nlinarith [abs_nonneg (patternDeviation R M (n + M) s π V)]))
    (fun n => integral_sq_patternDeviation_le hq he (by omega) π) hbs
  filter_upwards [h] with V hV
  exact (tendsto_add_atTop_iff_nat M).1 hV

end B0182
