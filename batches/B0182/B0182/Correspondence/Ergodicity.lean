module

public import B0182.Correspondence.Splitting
public import B0182.Correspondence.Lipschitz
public import B0182.HostKra.Continuity
public import B0182.ShiftSystem.Approximation
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

attribute [local instance] shiftAction measurableConstVAdd_closedBall

section Invariant

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

theorem isErgodicAction_of_ghkPow_le [IsProbabilityMeasure μ]
    (h : ∀ A : Set X, MeasurableSet A →
      Statements.ghkPow (Γ := Γ) μ 1 (A.indicator 1) ≤ ‖∫ x, A.indicator (1 : X → ℂ) x ∂μ‖ ^ 2) :
    Statements.IsErgodicAction Γ μ := by
  intro A hAm hA
  have h1 := h A hAm
  rw [ghkPow_indicator hAm hA, integral_indicator_one_complex hAm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at h1
  have h0 : 0 ≤ μ.real A := measureReal_nonneg
  have h2 : μ.real A ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hr : μ.real A * (μ.real A - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hr with h3 | h3
  · exact Or.inl ((measureReal_eq_zero_iff).1 h3)
  · right
    have hA1 : μ A = 1 := (ENNReal.toReal_eq_one_iff _).1 (by linarith : μ.real A = 1)
    rw [prob_compl_eq_one_sub hAm, hA1, tsub_self]

variable [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]

theorem isErgodicAction_of_dense_le [IsProbabilityMeasure μ] (D : Set (X → ℂ))
    (hD : ∀ g ∈ D, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      Statements.ghkPow (Γ := Γ) μ 1 g ≤ ‖∫ x, g x ∂μ‖ ^ 2)
    (hdense : ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ D, ∫ x, ‖A.indicator (1 : X → ℂ) x - g x‖ ∂μ < ε) :
    Statements.IsErgodicAction Γ μ := by
  refine isErgodicAction_of_ghkPow_le fun A hA => le_of_forall_pos_le_add fun ε hε => ?_
  have hum : Measurable (A.indicator (1 : X → ℂ)) := measurable_one.indicator hA
  have hu1 : ∀ x, ‖A.indicator (1 : X → ℂ) x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  obtain ⟨g, hgD, hg⟩ := hdense A hA (ε / 4) (by positivity)
  obtain ⟨hgm, hg1, hgh⟩ := hD g hgD
  have e : ∫ x, ‖g x - A.indicator (1 : X → ℂ) x‖ ∂μ =
      ∫ x, ‖A.indicator (1 : X → ℂ) x - g x‖ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)
  have a1 := ghkPow_le_add (Γ := Γ) (μ := μ) 0 hum hgm hu1 hg1
  have a2 := norm_integral_sq_le_add (μ := μ) hgm hum hg1 hu1
  simp only [zero_add, pow_one] at a1
  linarith

end Invariant

section Limit

variable {Λ : Type*} [AddCommGroup Λ]

theorem continuous_cubeProduct_of_continuous {g : (Λ → closedBall (0 : ℂ) 1) → ℂ}
    (hg : Continuous g) {s : ℕ} (h : Fin s → Λ) : Continuous (cubeProduct g h) := by
  unfold cubeProduct
  exact continuous_finsetProd _ fun ω _ => (Complex.continuous_conj.iterate _).comp
    (hg.comp (continuous_shift_closedBall _))

omit [AddCommGroup Λ] in
theorem tendsto_integral_of_continuous [Countable Λ]
    {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    {g : (Λ → closedBall (0 : ℂ) 1) → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ ζ, ‖g ζ‖ ≤ C) :
    Tendsto (fun j => ∫ ζ, g ζ ∂(μs j : Measure (Λ → closedBall (0 : ℂ) 1))) atTop
      (𝓝 (∫ ζ, g ζ ∂(ν : Measure (Λ → closedBall (0 : ℂ) 1)))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ
    (BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * C) fun x y =>
      (dist_le_norm_add_norm (g x) (g y)).trans (by linarith [hC x, hC y]))

theorem tendsto_cubeAverage_of_continuous [Countable Λ]
    {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (H : AddSubgroup Λ) [Fintype H] (s : ℕ) {g : (Λ → closedBall (0 : ℂ) 1) → ℂ}
    (hg : Continuous g) (hg1 : ∀ ζ, ‖g ζ‖ ≤ 1) :
    Tendsto (fun j => Statements.cubeAverage (μs j : Measure (Λ → closedBall (0 : ℂ) 1)) H s g)
      atTop (𝓝 (Statements.cubeAverage (ν : Measure (Λ → closedBall (0 : ℂ) 1)) H s g)) := by
  have hint : ∀ h : Fin s → H, Tendsto (fun j => ∫ ζ, cubeProduct g (fun i => (h i : Λ)) ζ
      ∂(μs j : Measure (Λ → closedBall (0 : ℂ) 1))) atTop
        (𝓝 (∫ ζ, cubeProduct g (fun i => (h i : Λ)) ζ
          ∂(ν : Measure (Λ → closedBall (0 : ℂ) 1)))) := fun h =>
    tendsto_integral_of_continuous hμ (continuous_cubeProduct_of_continuous hg _)
      fun ζ => (norm_cubeProduct_le hg1 _ ζ).trans_eq (one_pow _)
  simp only [cubeAverage_eq_integral_cubeProduct, Finset.expect_eq_sum_div_card]
  exact (Complex.continuous_re.tendsto _).comp
    ((tendsto_finsetSum _ fun h _ => hint h).div_const _)

end Limit

section Cylinder

variable {m : ℕ} [NeZero m]

theorem continuous_evalTuple (m t : ℕ) : Continuous (evalTuple m t) :=
  continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)

def coordinateSection (m N : ℕ) (w : (Fin N → ZMod m) → closedBall (0 : ℂ) 1) :
    (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 :=
  fun γ => w (coordinateProjection m N γ)

theorem measurable_coordinateSection (m N : ℕ) : Measurable (coordinateSection m N) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem restrictionMap_coordinateSection (m N : ℕ)
    (w : (Fin N → ZMod m) → closedBall (0 : ℂ) 1) :
    restrictionMap m (closedBall (0 : ℂ) 1) N (coordinateSection m N w) = w := by
  funext a
  change w (coordinateProjection m N (coordinateEmbedding m N a)) = w a
  rw [coordinateProjection_embedding]

noncomputable def ballRetraction (N : ℕ) (v : (Fin N → ZMod m) → ℂ) :
    (Fin N → ZMod m) → closedBall (0 : ℂ) 1 :=
  fun a => ⟨radialRetraction (v a), mem_closedBall_zero_iff.2 (norm_radialRetraction_le _)⟩

theorem lipschitzWith_ballRetraction (N : ℕ) : LipschitzWith 1 (ballRetraction (m := m) N) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun a => ?_
    rw [Subtype.dist_eq]
    refine (lipschitzWith_radialRetraction.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist v w a

omit [NeZero m] in
theorem ballRetraction_evalTuple (N : ℕ) (ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) :
    ballRetraction N (evalTuple m N ζ) = restrictionMap m (closedBall (0 : ℂ) 1) N ζ := by
  funext a
  exact Subtype.ext (radialRetraction_of_norm_le (norm_evalTuple_le m N ζ a))

theorem exists_lipschitzWith_evalTuple_approx
    (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) [IsProbabilityMeasure ν]
    {u : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → ℂ} (hum : Measurable u)
    (hu1 : ∀ ζ, ‖u ζ‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (L : ℝ≥0) (F : ((Fin t → ZMod m) → ℂ) → ℂ), LipschitzWith L F ∧
      (∀ v, ‖F v‖ ≤ 1) ∧ ∫ ζ, ‖u ζ - F (evalTuple m t ζ)‖ ∂ν < ε := by
  obtain ⟨N, h, hm, hint, ⟨F0, hF0⟩, hlt⟩ := exists_restrictionMap_approx (q := m)
    (β := closedBall (0 : ℂ) 1) (μ := ν) hum hu1 (half_pos hε)
  have := compactSpace_closedBall_complex
  have hr : Measurable (restrictionMap m (closedBall (0 : ℂ) 1) N) := measurable_restrictionMap N
  have hF1m : Measurable fun w => radialRetraction (h (coordinateSection m N w)) :=
    continuous_radialRetraction.measurable.comp (hm.comp (measurable_coordinateSection m N))
  have hF1 : ∀ w, ‖radialRetraction (h (coordinateSection m N w))‖ ≤ 1 := fun w =>
    norm_radialRetraction_le _
  have hF1r : ∀ ζ, radialRetraction (h (coordinateSection m N
      (restrictionMap m (closedBall (0 : ℂ) 1) N ζ))) = radialRetraction (h ζ) := fun ζ => by
    rw [hF0 (coordinateSection m N _), restrictionMap_coordinateSection, ← hF0 ζ]
  have : IsProbabilityMeasure (Measure.map (restrictionMap m (closedBall (0 : ℂ) 1) N) ν) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  obtain ⟨L, g, hg, hg1, hgl⟩ := exists_lipschitzWith_integral_norm_sub_lt
    ((Fin N → ZMod m) → closedBall (0 : ℂ) 1)
    (Measure.map (restrictionMap m (closedBall (0 : ℂ) 1) N) ν) hF1m hF1 (half_pos hε)
  have hgm : Measurable g := hg.continuous.measurable
  rw [integral_map (f := fun w => ‖radialRetraction (h (coordinateSection m N w)) - g w‖)
    hr.aemeasurable (hF1m.sub hgm).norm.aestronglyMeasurable] at hgl
  refine ⟨N, L * 1, fun v => g (ballRetraction N v), hg.comp (lipschitzWith_ballRetraction N),
    fun v => hg1 _, ?_⟩
  have hpt : ∀ ζ, ‖u ζ - g (ballRetraction N (evalTuple m N ζ))‖ ≤
      ‖u ζ - h ζ‖ +
        ‖radialRetraction (h (coordinateSection m N
          (restrictionMap m (closedBall (0 : ℂ) 1) N ζ))) -
          g (restrictionMap m (closedBall (0 : ℂ) 1) N ζ)‖ := fun ζ => by
    rw [ballRetraction_evalTuple]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (radialRetraction (h (coordinateSection m N
      (restrictionMap m (closedBall (0 : ℂ) 1) N ζ)))) _).trans ?_
    gcongr
    rw [hF1r, norm_sub_rev, norm_sub_rev (u ζ)]
    exact norm_radialRetraction_sub_le (hu1 ζ)
  have i1 : Integrable (fun ζ => ‖u ζ - h ζ‖) ν :=
    ((integrable_of_bound hum hu1).sub hint).norm
  have i2 : Integrable (fun ζ => ‖radialRetraction (h (coordinateSection m N
      (restrictionMap m (closedBall (0 : ℂ) 1) N ζ))) -
        g (restrictionMap m (closedBall (0 : ℂ) 1) N ζ)‖) ν :=
    (integrable_of_bound (C := 2) ((hF1m.comp hr).sub (hgm.comp hr)) fun ζ =>
      (norm_sub_le _ _).trans ((add_le_add (hF1 _) (hg1 _)).trans (by norm_num))).norm
  have i0 : Integrable (fun ζ => ‖u ζ -
      g (ballRetraction N (evalTuple m N ζ))‖) ν :=
    (integrable_of_bound (C := 2) (hum.sub ((hg.comp (lipschitzWith_ballRetraction N)).continuous
      |>.measurable.comp (measurable_evalTuple m N))) fun ζ =>
        (norm_sub_le _ _).trans ((add_le_add (hu1 ζ) (hg1 _)).trans (by norm_num))).norm
  calc ∫ ζ, ‖u ζ - g (ballRetraction N (evalTuple m N ζ))‖ ∂ν
      ≤ ∫ ζ, (‖u ζ - h ζ‖ +
        ‖radialRetraction (h (coordinateSection m N
          (restrictionMap m (closedBall (0 : ℂ) 1) N ζ))) -
          g (restrictionMap m (closedBall (0 : ℂ) 1) N ζ)‖) ∂ν :=
        integral_mono i0 (i1.add i2) hpt
    _ = ∫ ζ, ‖u ζ - h ζ‖ ∂ν +
        ∫ ζ, ‖radialRetraction (h (coordinateSection m N
          (restrictionMap m (closedBall (0 : ℂ) 1) N ζ))) -
          g (restrictionMap m (closedBall (0 : ℂ) 1) N ζ)‖ ∂ν := integral_add i1 i2
    _ < ε := by linarith

def extendCoefficients {t0 : ℕ} (t : ℕ) (a : Fin t0 → ZMod m) : Fin t → ZMod m :=
  fun i => if h : (i : ℕ) < t0 then a ⟨i, h⟩ else 0

omit [NeZero m] in
theorem coordinateEmbedding_extendCoefficients {t0 t : ℕ} (h : t0 ≤ t) (a : Fin t0 → ZMod m) :
    coordinateEmbedding m t (extendCoefficients t a) = coordinateEmbedding m t0 a := by
  ext j
  rw [coordinateEmbedding_apply, coordinateEmbedding_apply]
  by_cases hj : j < t0
  · simp [extendCoefficients, hj, lt_of_lt_of_le hj h]
  · by_cases hjt : j < t <;> simp [extendCoefficients, hj, hjt]

def restrictPattern {t0 : ℕ} (t : ℕ) (v : (Fin t → ZMod m) → ℂ) : (Fin t0 → ZMod m) → ℂ :=
  fun a => v (extendCoefficients t a)

theorem lipschitzWith_restrictPattern (t0 t : ℕ) :
    LipschitzWith 1 (restrictPattern (m := m) (t0 := t0) t) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).2 fun a => dist_le_pi_dist v w _

omit [NeZero m] in
theorem evalTuple_eq_restrictPattern {t0 t : ℕ} (h : t0 ≤ t)
    (ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) :
    evalTuple m t0 ζ = restrictPattern t (evalTuple m t ζ) := by
  funext a
  change (ζ (coordinateEmbedding m t0 a) : ℂ) =
    (ζ (coordinateEmbedding m t (extendCoefficients t a)) : ℂ)
  rw [coordinateEmbedding_extendCoefficients h]

end Cylinder

section Sampling

variable {m : ℕ} [NeZero m] {G : ℕ → Type*} [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]

omit [NeZero m] in
theorem vaddInvariantMeasure_of_map_eq
    {ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)}
    (hinv : ∀ l : ℕ →₀ ZMod m, Measure.map (l +ᵥ ·) ν = ν) :
    VAddInvariantMeasure (ℕ →₀ ZMod m) ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) ν :=
  ⟨fun l s hs => by
    rw [← Measure.map_apply (show Measurable fun ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 =>
      l +ᵥ ζ from measurable_const_vadd l) hs, hinv l]⟩

theorem ghkPow_evalTuple_le_of_sampling (hG : ∀ j (g : G j), m • g = 0)
    (f : ∀ j, G j → closedBall (0 : ℂ) 1) (hseq : ∀ j, ℕ → G j)
    {μs : ℕ → ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)}
    (hμs : ∀ j, (μs j : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) =
      empiricalMeasure (f j) (spanHom m (hG j) (hseq j)))
    {ν : ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (hinv : ∀ l : ℕ →₀ ZMod m,
      Measure.map (l +ᵥ ·) (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) = ν)
    {t : ℕ} {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hFc : Continuous F)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) (n : ℕ)
    (hs : ∀ᶠ j in atTop, ‖sampledCubeAverage 1 (fun y => (f j y : ℂ)) F
      (fun i : Fin t => hseq j i) (fun i : Fin n => hseq j (t + i)) -
        patternCubeAverage 1 (fun y => (f j y : ℂ)) F (fun i : Fin t => hseq j i)‖ ≤ 1 / t) :
    Statements.ghkPow (Γ := ℕ →₀ ZMod m) (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) 1
        (F ∘ evalTuple m t) ≤
      ‖∫ ζ, (F ∘ evalTuple m t) ζ ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))‖ ^ 2 +
        1 / t := by
  have := vaddInvariantMeasure_of_map_eq hinv
  let : Fintype (supportedBelow m (t + n)) :=
    @Fintype.ofFinite _ (finite_supportedBelow m (t + n))
  have hgc : Continuous (F ∘ evalTuple m t) := hFc.comp (continuous_evalTuple m t)
  have hg1 : ∀ ζ, ‖(F ∘ evalTuple m t) ζ‖ ≤ 1 := fun ζ => hF _ (norm_evalTuple_le m t ζ)
  have h1 := ghkPow_le_cubeAverage (Γ := ℕ →₀ ZMod m)
    (μ := (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))) (supportedBelow m (t + n)) 0
    hgc.measurable hg1
  have hlim := tendsto_cubeAverage_of_continuous hμ (supportedBelow m (t + n)) 1 hgc hg1
  have hint := ((tendsto_integral_of_continuous hμ hgc hg1).norm.pow 2).add_const (1 / (t : ℝ))
  have hev : ∀ᶠ j in atTop, Statements.cubeAverage
      (μs j : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) (supportedBelow m (t + n)) 1
        (F ∘ evalTuple m t) ≤
      ‖∫ ζ, (F ∘ evalTuple m t) ζ ∂(μs j : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))‖ ^
        2 + 1 / t := by
    filter_upwards [hs] with j hj
    rw [hμs j, cubeAverage_evalTuple_add (hG j) (hseq j) (f j) n 1 hFc hF,
      integral_evalTuple (hG j) (hseq j) (f j) hFc hF]
    rw [patternCubeAverage_one] at hj
    have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm _ : |(sampledCubeAverage 1
      (fun y => (f j y : ℂ)) F (fun i : Fin t => hseq j i) (fun i : Fin n => hseq j (t + i)) -
        ((‖𝔼 x, F (translatePattern (fun y => (f j y : ℂ)) (fun i : Fin t => hseq j i) x)‖ ^ 2 :
          ℝ) : ℂ)).re| ≤ _)
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    linarith
  exact h1.trans (le_of_tendsto_of_tendsto hlim hint hev)

theorem isErgodicAction_of_sampling (hG : ∀ j (g : G j), m • g = 0)
    (f : ∀ j, G j → closedBall (0 : ℂ) 1) (hseq : ∀ j, ℕ → G j)
    {μs : ℕ → ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)}
    (hμs : ∀ j, (μs j : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) =
      empiricalMeasure (f j) (spanHom m (hG j) (hseq j)))
    {ν : ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (hinv : ∀ l : ℕ →₀ ZMod m,
      Measure.map (l +ᵥ ·) (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) = ν)
    (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
    (hnetc : ∀ t, ∀ F ∈ net t, Continuous F ∧ ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1)
    (hnet : ∀ t, 1 ≤ t → ∀ F : ((Fin t → ZMod m) → ℂ) → ℂ, LipschitzWith (t : ℝ≥0) F →
      (∀ v, ‖F v‖ ≤ 1) → ∃ F' ∈ net t, ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ 1 / t)
    (hsamp : ∀ t, 1 ≤ t → ∃ n, ∀ F ∈ net t, ∀ᶠ j in atTop,
      ‖sampledCubeAverage 1 (fun y => (f j y : ℂ)) F (fun i : Fin t => hseq j i)
        (fun i : Fin n => hseq j (t + i)) -
          patternCubeAverage 1 (fun y => (f j y : ℂ)) F (fun i : Fin t => hseq j i)‖ ≤ 1 / t) :
    Statements.IsErgodicAction (ℕ →₀ ZMod m)
      (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) := by
  have := vaddInvariantMeasure_of_map_eq hinv
  refine isErgodicAction_of_dense_le {g | ∃ (t : ℕ) (L : ℝ≥0) (F : ((Fin t → ZMod m) → ℂ) → ℂ),
    LipschitzWith L F ∧ (∀ v, ‖F v‖ ≤ 1) ∧ g = F ∘ evalTuple m t} ?_ fun A hA ε hε => ?_
  · rintro g ⟨t0, L, F0, hF0, hF01, rfl⟩
    have hg0m : Measurable (F0 ∘ evalTuple m t0) :=
      hF0.continuous.measurable.comp (measurable_evalTuple m t0)
    have hg01 : ∀ ζ, ‖(F0 ∘ evalTuple m t0) ζ‖ ≤ 1 := fun ζ => hF01 _
    refine ⟨hg0m, hg01, le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨t, ht⟩ := exists_nat_gt (max (max (t0 : ℝ) (L : ℝ)) (5 / ε))
    have h5 : 5 / ε < t := (le_max_right _ _).trans_lt ht
    have htpos : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) h5
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 fun h0 => by simp [h0] at htpos
    have ht0 : t0 ≤ t := by
      have : (t0 : ℝ) < t := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht
      exact_mod_cast this.le
    have hLt : L * 1 ≤ (t : ℝ≥0) := by
      have : (L : ℝ) < t := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht
      rw [mul_one]
      exact_mod_cast this.le
    have hlip : LipschitzWith (t : ℝ≥0) (F0 ∘ restrictPattern t) :=
      (hF0.comp (lipschitzWith_restrictPattern t0 t)).weaken hLt
    obtain ⟨F', hF'mem, hF'close⟩ := hnet t ht1 _ hlip fun v => hF01 _
    obtain ⟨hF'c, hF'1⟩ := hnetc t F' hF'mem
    obtain ⟨n, hn⟩ := hsamp t ht1
    have hb := ghkPow_evalTuple_le_of_sampling hG f hseq hμs hμ hinv hF'c hF'1 n
      (hn F' hF'mem)
    have hg'm : Measurable (F' ∘ evalTuple m t) :=
      hF'c.measurable.comp (measurable_evalTuple m t)
    have hg'1 : ∀ ζ, ‖(F' ∘ evalTuple m t) ζ‖ ≤ 1 := fun ζ => hF'1 _ (norm_evalTuple_le m t ζ)
    have hpt : ∀ ζ, ‖(F0 ∘ evalTuple m t0) ζ - (F' ∘ evalTuple m t) ζ‖ ≤ 1 / t :=
      fun ζ => by
        simp only [Function.comp_apply]
        rw [evalTuple_eq_restrictPattern ht0 ζ]
        exact hF'close _ (norm_evalTuple_le m t ζ)
    have hI : ∫ ζ, ‖(F0 ∘ evalTuple m t0) ζ - (F' ∘ evalTuple m t) ζ‖
        ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) ≤ 1 / t := by
      refine (integral_mono ((integrable_of_bound (C := 2) (hg0m.sub hg'm) fun ζ =>
        (norm_sub_le _ _).trans (by linarith [hg01 ζ, hg'1 ζ])).norm) (integrable_const _)
          hpt).trans ?_
      simp
    have hI' : ∫ ζ, ‖(F' ∘ evalTuple m t) ζ - (F0 ∘ evalTuple m t0) ζ‖
        ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) ≤ 1 / t := by
      rw [integral_congr_ae (Eventually.of_forall fun ζ => norm_sub_rev _ _)]
      exact hI
    have a1 := ghkPow_le_add (Γ := ℕ →₀ ZMod m)
      (μ := (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))) 0 hg0m hg'm hg01 hg'1
    have a2 := norm_integral_sq_le_add
      (μ := (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))) hg'm hg0m hg'1 hg01
    simp only [zero_add, pow_one] at a1
    have h5' : 5 / (t : ℝ) < ε := by
      rw [div_lt_iff₀ htpos]
      rw [div_lt_iff₀ hε] at h5
      linarith
    have e5 : 1 / (t : ℝ) + 2 * (1 / t) + 2 * (1 / t) = 5 / t := by ring
    linarith
  · obtain ⟨t, L, F, hF, hF1, hlt⟩ :=
      exists_lipschitzWith_evalTuple_approx (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
        (measurable_one.indicator hA) (fun ζ => by by_cases hζ : ζ ∈ A <;> simp [hζ]) hε
    exact ⟨F ∘ evalTuple m t, ⟨t, L, F, hF, hF1, rfl⟩, hlt⟩

end Sampling

end B0182
