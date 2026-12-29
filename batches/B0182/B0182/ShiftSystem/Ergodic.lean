module

public import B0182.FiniteAverage
public import B0182.ShiftSystem.Component
public import B0182.HostKra.Average
public import B0182.ShiftSystem.Cylinder
public import B0182.Range.Criteria
public import B0057.Failure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators Classical ENNReal

attribute [local instance] shiftAction

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E] [TopologicalSpace E]
  [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {R : AffineInvariantFamily q E}

noncomputable def cylinderIndicator (N : ℕ) (T : Set ((Fin N → ZMod q) → E))
    (V : (ℕ →₀ ZMod q) → E) : ℝ :=
  if restrictionHom q E N V ∈ T then 1 else 0

omit [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_cylinderIndicator [MeasurableSingletonClass E] [Finite E] (N : ℕ)
    (T : Set ((Fin N → ZMod q) → E)) : Measurable (cylinderIndicator N T) :=
  (measurable_of_finite fun w : (Fin N → ZMod q) → E => if w ∈ T then (1 : ℝ) else 0).comp
    (measurable_restrictionHom N)

variable (R) in
noncomputable def cylinderLimit (N : ℕ) (T : Set ((Fin N → ZMod q) → E))
    (V : (ℕ →₀ ZMod q) → E) : ℝ :=
  𝔼 κ : CubeParameter (R.filtration N) 0,
    if R.cubePattern (restrictionHom q E N V) κ ∅ ∈ T then 1 else 0

omit [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem cylinderLimit_eq_of_sub_mem {N : ℕ} (T : Set ((Fin N → ZMod q) → E))
    {V V' : (ℕ →₀ ZMod q) → E}
    (h : restrictionHom q E N V' - restrictionHom q E N V ∈ R.derivSubgroup N 1) :
    cylinderLimit R N T V' = cylinderLimit R N T V := by
  set a := restrictionHom q E N V' - restrictionHom q E N V with ha
  have hcard : ∀ I : Finset (Fin 0), I.card = 0 := fun I => by
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_isEmpty I
  let δ : CubeParameter (R.filtration N) 0 := fun I =>
    ⟨⟨a, h⟩, AddSubgroup.mem_addSubgroupOf.2 (by
      rw [hcard I]
      exact R.derivSubgroup_antitone N (Nat.zero_le 1) h)⟩
  have e : ∀ κ : CubeParameter (R.filtration N) 0,
      R.cubePattern (restrictionHom q E N V) (κ + δ) ∅ =
        R.cubePattern (restrictionHom q E N V') κ ∅ := by
    intro κ
    simp only [AffineInvariantFamily.cubePattern, cubeVertex, Finset.powerset_empty,
      Finset.sum_singleton, Pi.add_apply, AddSubgroup.coe_add]
    simp only [δ, ha]
    abel
  unfold cylinderLimit
  exact Fintype.expect_equiv (Equiv.addRight δ) _ _ fun κ => by
    simp only [Equiv.coe_addRight, e]

omit [NeZero q] [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem pattern_zero_eq {N n : ℕ} (hNn : N ≤ n) (V : (ℕ →₀ ZMod q) → E)
    (c : Fin 1 → Fin n → ZMod q) :
    AffineInvariantFamily.pattern (basisFamily q N n) (restrictionHom q E n V) c ∅ =
      restrictionHom q E N (coordinateEmbedding q n (c 0) +ᵥ V) := by
  funext t
  simp only [AffineInvariantFamily.pattern, AffineInvariantFamily.restriction, Finset.sum_empty,
    add_zero, restrictionHom_apply, map_add, coordinateEmbedding_combination hNn, shift_apply]
  rw [add_comm (coordinateEmbedding q N t)]

omit [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem abs_expect_cylinderIndicator_sub_le {N n : ℕ} (hNn : N ≤ n)
    (T : Set ((Fin N → ZMod q) → E)) (V : (ℕ →₀ ZMod q) → E) :
    |𝔼 x : Fin n → ZMod q, cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) -
        cylinderLimit R N T V| ≤
      ∑ π : Finset (Fin 0) → (Fin N → ZMod q) → E, |patternDeviation R N n 0 π V| := by
  set G : (Finset (Fin 0) → (Fin N → ZMod q) → E) → ℂ :=
    fun π => ((if π ∅ ∈ T then (1 : ℝ) else 0 : ℝ) : ℂ) with hG
  have hGb : ∀ π, ‖G π‖ ≤ 1 := by
    intro π
    simp only [hG]
    split_ifs <;> simp
  have key := R.norm_expect_pattern_sub_le (basisFamily q N n) (restrictionHom q E n V) G hGb
  rw [one_mul, restriction_basisFamily hNn] at key
  have e1 : 𝔼 c : Fin (0 + 1) → Fin n → ZMod q,
      G (AffineInvariantFamily.pattern (basisFamily q N n) (restrictionHom q E n V) c) =
      ((𝔼 x : Fin n → ZMod q, cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    have := expect_vertex_eq_complex (s := 0)
      (fun x : Fin n → ZMod q => ((cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) : ℝ) : ℂ))
    rw [← this]
    refine Finset.expect_congr rfl fun c _ => ?_
    simp only [hG, cylinderIndicator, pattern_zero_eq hNn]
  have e2 : 𝔼 κ : CubeParameter (R.filtration N) 0,
      G (R.cubePattern (restrictionHom q E N V) κ) = ((cylinderLimit R N T V : ℝ) : ℂ) := by
    simp only [hG, cylinderLimit, Complex.ofReal_expect]
  rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  exact key.trans (le_of_eq (Finset.sum_congr rfl fun π _ => by rw [patternDeviation]))

omit [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem tendsto_expect_cylinderIndicator {V : (ℕ →₀ ZMod q) → E} (N : ℕ)
    (hV : ∀ π : Finset (Fin 0) → (Fin N → ZMod q) → E,
      Tendsto (fun n => patternDeviation R N n 0 π V) atTop (𝓝 0))
    (T : Set ((Fin N → ZMod q) → E)) :
    Tendsto (fun n => 𝔼 x : Fin n → ZMod q, cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V))
      atTop (𝓝 (cylinderLimit R N T V)) := by
  have hsum : Tendsto (fun n => ∑ π : Finset (Fin 0) → (Fin N → ZMod q) → E,
      |patternDeviation R N n 0 π V|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ : Finset (Finset (Fin 0) → (Fin N → ZMod q) → E))
      fun π _ => (hV π).abs
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [norm_norm, Real.norm_eq_abs]
  exact abs_expect_cylinderIndicator_sub_le hn T V

theorem measureReal_inter_cylinder {ω : (ℕ →₀ ZMod q) → E} (hω : ω ∈ subshift R)
    (hconv : ∀ᵐ V ∂cosetMeasure R ω, ∀ (N : ℕ) (π : Finset (Fin 0) → (Fin N → ZMod q) → E),
      Tendsto (fun n => patternDeviation R N n 0 π V) atTop (𝓝 0))
    {B : Set ((ℕ →₀ ZMod q) → E)} (hB : MeasurableSet B)
    (hBinv : ∀ γ : ℕ →₀ ZMod q, (fun V => γ +ᵥ V) ⁻¹' B =ᵐ[cosetMeasure R ω] B) (N : ℕ)
    (T : Set ((Fin N → ZMod q) → E)) :
    (cosetMeasure R ω).real (B ∩ restrictionHom q E N ⁻¹' T) =
      (cosetMeasure R ω).real B * cylinderLimit R N T ω := by
  set m := cosetMeasure R ω with hm
  have hinvm := vaddInvariantMeasure_cosetMeasure hω
  set C := restrictionHom q E N ⁻¹' T with hCdef
  have hC : MeasurableSet C := measurable_restrictionHom N (Set.toFinite T).measurableSet
  have hterm : ∀ γ : ℕ →₀ ZMod q,
      ∫ V, B.indicator 1 V * cylinderIndicator N T (γ +ᵥ V) ∂m = m.real (B ∩ C) := by
    intro γ
    have e : (fun V => B.indicator (1 : ((ℕ →₀ ZMod q) → E) → ℝ) V *
        cylinderIndicator N T (γ +ᵥ V)) =
        (B ∩ (fun V => γ +ᵥ V) ⁻¹' C).indicator 1 := by
      funext V
      by_cases h1 : V ∈ B <;> by_cases h2 : restrictionHom q E N (γ +ᵥ V) ∈ T <;>
        simp [Set.indicator, cylinderIndicator, h1, h2, hCdef]
    rw [e, integral_indicator_one (hB.inter (measurable_shift γ hC))]
    have hae : B ∩ (fun V => γ +ᵥ V) ⁻¹' C =ᵐ[m] (fun V => γ +ᵥ V) ⁻¹' (B ∩ C) := by
      filter_upwards [hBinv γ] with V hV
      have hV' : (γ +ᵥ V ∈ B ↔ V ∈ B) := hV
      show (V ∈ B ∧ γ +ᵥ V ∈ C ↔ γ +ᵥ V ∈ B ∧ γ +ᵥ V ∈ C)
      rw [hV']
    rw [measureReal_congr hae, measureReal_def, measureReal_def,
      measure_preimage_vadd m γ (B ∩ C)]
  have hn : ∀ n, ∫ V, B.indicator 1 V *
      𝔼 x : Fin n → ZMod q, cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) ∂m =
        m.real (B ∩ C) := by
    intro n
    simp_rw [Finset.mul_expect]
    rw [integral_expect univ (fun (x : Fin n → ZMod q) V => B.indicator 1 V *
      cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V)) fun x _ => integrable_of_bound
      ((measurable_one.indicator hB).mul ((measurable_cylinderIndicator N T).comp
        (measurable_shift _))) (C := 1) fun V => by
        simp only [Set.indicator, cylinderIndicator, Pi.one_apply]
        split_ifs <;> simp]
    simp_rw [hterm]
    exact expect_const univ_nonempty _
  have hlim : Tendsto (fun n => ∫ V, B.indicator 1 V *
      𝔼 x : Fin n → ZMod q, cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) ∂m) atTop
      (𝓝 (∫ V, B.indicator 1 V * cylinderLimit R N T ω ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const 1) (fun n => ae_of_all _ fun V => ?_) ?_
    · refine ((measurable_one.indicator hB).mul ?_).aestronglyMeasurable
      simp_rw [Finset.expect_eq_sum_div_card]
      exact (Finset.measurable_sum _ fun x _ =>
        (measurable_cylinderIndicator N T).comp (measurable_shift _)).div_const _
    · have hb : ∀ x : Fin n → ZMod q,
          ‖cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V)‖ ≤ 1 := fun x => by
        simp only [cylinderIndicator]
        split_ifs <;> simp
      have h1 : ‖B.indicator (1 : ((ℕ →₀ ZMod q) → E) → ℝ) V‖ ≤ 1 := by
        simp only [Set.indicator]
        split_ifs <;> simp
      have h0 : ∀ x : Fin n → ZMod q,
          0 ≤ cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V) := fun x => by
        simp only [cylinderIndicator]
        split_ifs <;> simp
      have h2 : ‖𝔼 x : Fin n → ZMod q,
          cylinderIndicator N T (coordinateEmbedding q n x +ᵥ V)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (expect_nonneg fun x _ => h0 x)]
        calc _ ≤ 𝔼 _x : Fin n → ZMod q, (1 : ℝ) := expect_le_expect fun x _ =>
              (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hb x))
          _ = 1 := by simp
      rw [norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · filter_upwards [hconv, ae_mem_cosetMeasure hω] with V hV hVm
      have h := tendsto_expect_cylinderIndicator N (hV N) T
      rw [cylinderLimit_eq_of_sub_mem T (hVm.2 N)] at h
      exact h.const_mul _
  simp_rw [hn] at hlim
  rw [tendsto_nhds_unique tendsto_const_nhds hlim, integral_mul_const,
    integral_indicator_one hB]

theorem isErgodicAction_cosetMeasure {ω : (ℕ →₀ ZMod q) → E} (hω : ω ∈ subshift R)
    (hconv : ∀ᵐ V ∂cosetMeasure R ω, ∀ (N : ℕ) (π : Finset (Fin 0) → (Fin N → ZMod q) → E),
      Tendsto (fun n => patternDeviation R N n 0 π V) atTop (𝓝 0)) :
    Statements.IsErgodicAction (ℕ →₀ ZMod q) (cosetMeasure R ω) := by
  intro A hA hinv
  set m := cosetMeasure R ω with hm
  have hcyl : ∀ N (T : Set ((Fin N → ZMod q) → E)),
      m.real (restrictionHom q E N ⁻¹' T) = cylinderLimit R N T ω := by
    intro N T
    have := measureReal_inter_cylinder hω hconv MeasurableSet.univ
      (fun γ => by simp) N T
    rwa [Set.univ_inter, probReal_univ, one_mul] at this
  have hmul : ∀ s ∈ ⋃ n, {s : Set ((ℕ →₀ ZMod q) → E) | MeasurableSet[cylinderAlgebra q E n] s},
      m.restrict A s = (m A • m) s := by
    intro s hs
    obtain ⟨N, hs⟩ := Set.mem_iUnion.1 hs
    obtain ⟨T, -, rfl⟩ := hs
    rw [show restrictionMap q E N = ⇑(restrictionHom q E N) from rfl]
    have hT : MeasurableSet (restrictionHom q E N ⁻¹' T) :=
      measurable_restrictionHom N (Set.toFinite T).measurableSet
    have h1 := measureReal_inter_cylinder hω hconv hA hinv N T
    rw [← hcyl N T] at h1
    rw [Measure.restrict_apply hT, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Set.inter_comm]
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h1
  have heq : m.restrict A = m A • m :=
    ext_of_generate_finite _ pi_eq_generateFrom_cylinders isPiSystem_cylinders hmul
      (by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, FunLike.coe_smul,
        Pi.smul_apply, measure_univ, smul_eq_mul, mul_one])
  have h2 := congrArg (fun μ : Measure ((ℕ →₀ ZMod q) → E) => μ A) heq
  simp only [Measure.restrict_apply hA, Set.inter_self, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  have hle : m A ≤ 1 := prob_le_one
  rcases eq_or_ne (m A) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : m A = 1 := by
      have hne : m A ≠ ⊤ := measure_ne_top _ _
      have := h2
      nth_rewrite 1 [← mul_one (m A)] at this
      exact ((ENNReal.mul_right_inj h0 hne).1 this).symm
    rw [prob_compl_eq_zero_iff hA]
    exact h1

end B0182
