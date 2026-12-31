module

public import B0198.Moment.Means.FrameMeanBound
public import B0198.Moment.Means.Conditions
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open Filter Topology
open scoped BigOperators

variable {D : Datum}

def BoxDecomposition (d : LowDatum D) (R j : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (C₀ Cc ε : ℝ) (X : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (fr : ι → CubeFrame D) (spec : ∀ i, Specification (fr i))
    (κ : ι → ℂ),
    (∀ i, (fr i).d = d ∧ (fr i).k = j - 1 ∧ (fr i).X = X ∧
      ((fr i).inactive.card : ℝ) ≤ C₀ * (1 + bOf X) ∧
      Function.Injective (fun l => ((fr i).prefixRecords l).1) ∧
      (∀ l, 0 ≤ ((fr i).prefixRecords l).1) ∧ 0 ≤ (fr i).recordA.1 ∧ 0 ≤ (fr i).recordB.1 ∧
      (fr i).IsFirstEligible (spec i).column ∧ (spec i).lifts ≠ []) ∧
    ∑ i, ‖κ i‖ * ((Fintype.card (Points (fr i).prefixAxes) * Fintype.card (fr i).axisA.carrier *
      Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) ≤ X * Real.exp (Cc * (1 + bOf X) ^ 3) ∧
    ‖(∑ᶠ i ∈ liftSet' d R j X, toComplex (phaseValue d i.1.1 j F₀ i.2.1)) -
      ∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖ ≤
      ε * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)

theorem sum_three_eq {P A B : Type} [Fintype P] [Fintype A] [Fintype B] [Nonempty P]
    [Nonempty A] [Nonempty B] (F : P → A → B → ℂ) :
    ∑ x, ∑ a, ∑ b, F x a b =
      ((Fintype.card P * Fintype.card A * Fintype.card B : ℕ) : ℂ) * 𝔼 x, 𝔼 a, 𝔼 b, F x a b := by
  have hP : (Fintype.card P : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div]
  push_cast
  field_simp

theorem eventually_cube_gap (k : ℕ) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    C * (1 + bOf X) ^ 3 ≤ Real.exp (bOf X ^ (0.35 : ℝ)) / 2 ^ (2 * k + 4) := by
  have hb := tendsto_loglog_atTop
  have hu : Tendsto (fun X : ℕ => Real.log (Real.log X) ^ (0.35 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hb
  have he := (Real.tendsto_exp_div_pow_atTop 9).comp hu
  filter_upwards [hb.eventually_ge_atTop 1, he.eventually_ge_atTop (8 * |C| * 2 ^ (2 * k + 4)),
    hu.eventually_ge_atTop 1] with X h1 h2 h3
  change C * (1 + Real.log (Real.log X)) ^ 3 ≤
    Real.exp (Real.log (Real.log X) ^ (0.35 : ℝ)) / 2 ^ (2 * k + 4)
  set b := Real.log (Real.log X)
  set u := b ^ (0.35 : ℝ)
  have hu0 : 0 < u ^ 9 := by positivity
  have hbu : b ^ 3 ≤ u ^ 9 := by
    have e1 : u ^ 9 = b ^ ((0.35 : ℝ) * 9) := by
      rw [Real.rpow_mul (by linarith)]
      norm_cast
    have e2 : b ^ 3 = b ^ (3 : ℝ) := by norm_cast
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hexp : 8 * |C| * 2 ^ (2 * k + 4) * u ^ 9 ≤ Real.exp u := by
    have := h2
    simp only [Function.comp] at this
    rwa [le_div_iff₀ hu0] at this
  have h4 : C * (1 + b) ^ 3 ≤ 8 * |C| * u ^ 9 := by
    have hcube : (1 + b) ^ 3 ≤ 8 * b ^ 3 := by
      have h2b : 1 + b ≤ 2 * b := by linarith
      calc (1 + b) ^ 3 ≤ (2 * b) ^ 3 := pow_le_pow_left₀ (by linarith) h2b 3
        _ = 8 * b ^ 3 := by ring
    calc C * (1 + b) ^ 3 ≤ |C| * (1 + b) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (8 * b ^ 3) := mul_le_mul_of_nonneg_left hcube (abs_nonneg C)
      _ ≤ |C| * (8 * u ^ 9) := by gcongr
      _ = 8 * |C| * u ^ 9 := by ring
  have h5 : (0 : ℝ) < 2 ^ (2 * k + 4) := by positivity
  rw [le_div_iff₀ h5]
  have h6 : 8 * |C| * u ^ 9 * 2 ^ (2 * k + 4) = 8 * |C| * 2 ^ (2 * k + 4) * u ^ 9 := by ring
  have h7 := mul_le_mul_of_nonneg_right h4 h5.le
  linarith

theorem tendsto_exp_neg_gap (k : ℕ) (c : ℝ) :
    Tendsto (fun X : ℕ => Real.exp (-(Real.exp (bOf X ^ (0.35 : ℝ)) / 2 ^ (2 * k + 4))) / c)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun X : ℕ => Real.exp (bOf X ^ (0.35 : ℝ)) / 2 ^ (2 * k + 4)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_loglog_atTop)).atTop_div_const (by positivity)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).div_const c
  simpa [Function.comp] using h

theorem phaseSums_of_boxDecomposition (hden : Arith.SampleDensity)
    (hrect : Arith.GaloisRectangleDyadic) (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (hpre : PrefixCocycleOfLiftsFixed) (hpf : Arith.PrefixFieldBounds) (hcube : CubePhase)
    (hcorner : MissingCornerClosure)
    (hdec : ∀ (D : Datum) (d : LowDatum D) (R j : ℕ), 1 ≤ R → 8 ≤ j →
      ∀ F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle,
        Local.HalfCountCharacter D.F D.L F₀ → ∃ C₀ Cc : ℝ, ∃ ε : ℕ → ℝ,
          Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ X in atTop, BoxDecomposition d R j F₀ C₀ Cc (ε X) X) :
    PhaseSumsPaired := by
  intro D d R j hR hj F₀ hF₀ hrel
  obtain ⟨C₀, Cc, ε, hε, hev⟩ := hdec D d R j hR hj F₀ hF₀
  obtain ⟨c, hc, hdc⟩ := hden D.F
  have hk : 7 ≤ j - 1 := by omega
  have hfmb := frame_mean_bound hrect hsec hbig htame hpre hpf hcube hcorner d hk C₀
  have hgap := eventually_cube_gap (j - 1) Cc
  set δ : ℕ → ℝ := fun X => Real.exp (-(Real.exp (bOf X ^ (0.35 : ℝ)) / 2 ^ (2 * (j - 1) + 4)))
    with hδ
  refine tendsto_re_div_of_bound (N := fun X => (Nat.card (sample (Set.univ :
    Set (SquareClass D.F)) X) : ℝ)) (ε := fun X => ε X + δ X / c) ?_ ?_ ?_
  · filter_upwards [hdc, eventually_ge_atTop 1] with X hX h1
    have : (1 : ℝ) ≤ X := by exact_mod_cast h1
    nlinarith
  · simpa using hε.add (tendsto_exp_neg_gap (j - 1) c)
  filter_upwards [hev, hfmb, hgap, hdc, eventually_ge_atTop 1] with X hdecX hmb hg hdX hX1
  obtain ⟨ι, _, fr, spec, κ, hfr, hweight, hdiff⟩ := hdecX
  set N : ℝ := (Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) : ℝ)
  set E : ℝ := Real.exp (bOf X ^ (0.35 : ℝ))
  have hbox : ∀ i, ‖∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖ ≤
      ((Fintype.card (Points (fr i).prefixAxes) * Fintype.card (fr i).axisA.carrier *
        Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) * Real.exp (-E / 2 ^ (2 * (j - 1) + 3)) := by
    intro i
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hfr i
    have hm := hmb (fr i) (spec i) F₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hF₀ hrel
    rw [sum_three_eq, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have hsum : ‖∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖ ≤
      X * Real.exp (Cc * (1 + bOf X) ^ 3) * Real.exp (-E / 2 ^ (2 * (j - 1) + 3)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖
        ≤ ∑ i, ‖κ i‖ * (((Fintype.card (Points (fr i).prefixAxes) *
            Fintype.card (fr i).axisA.carrier * Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) *
            Real.exp (-E / 2 ^ (2 * (j - 1) + 3))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbox i) (norm_nonneg _)
      _ = (∑ i, ‖κ i‖ * ((Fintype.card (Points (fr i).prefixAxes) *
            Fintype.card (fr i).axisA.carrier * Fintype.card (fr i).axisB.carrier : ℕ) : ℝ)) *
            Real.exp (-E / 2 ^ (2 * (j - 1) + 3)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ X * Real.exp (Cc * (1 + bOf X) ^ 3) * Real.exp (-E / 2 ^ (2 * (j - 1) + 3)) :=
          mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le
  have hexp : Real.exp (Cc * (1 + bOf X) ^ 3) * Real.exp (-E / 2 ^ (2 * (j - 1) + 3)) ≤
      δ X := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hp : (2 : ℝ) ^ (2 * (j - 1) + 4) = 2 * 2 ^ (2 * (j - 1) + 3) := by
      rw [show 2 * (j - 1) + 4 = (2 * (j - 1) + 3) + 1 by ring, pow_succ]
      ring
    have hP : (0 : ℝ) < 2 ^ (2 * (j - 1) + 3) := by positivity
    have e1 : -E / 2 ^ (2 * (j - 1) + 3) = -(2 * (E / 2 ^ (2 * (j - 1) + 4))) := by
      rw [hp]
      field_simp
    rw [e1]
    have hg' : Cc * (1 + bOf X) ^ 3 ≤ E / 2 ^ (2 * (j - 1) + 4) := hg
    change _ ≤ -(E / 2 ^ (2 * (j - 1) + 4))
    linarith
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hXN : (X : ℝ) ≤ N / c := by rw [le_div_iff₀ hc]; linarith
  have hδ0 : 0 ≤ δ X := (Real.exp_pos _).le
  calc ‖∑ᶠ i ∈ liftSet' d R j X, toComplex (phaseValue d i.1.1 j F₀ i.2.1)‖
      ≤ ‖(∑ᶠ i ∈ liftSet' d R j X, toComplex (phaseValue d i.1.1 j F₀ i.2.1)) -
          ∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖ +
        ‖∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ x a b‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ ε X * N + X * δ X := by
        refine add_le_add hdiff (hsum.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp hX0
    _ ≤ ε X * N + (N / c) * δ X := by
        gcongr
    _ = (ε X + δ X / c) * N := by ring

end B0198.Moment.Means
