module

public import B0121.Increment.Bound
public import B0121.Increment.OrthogonalAngle

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem orthogonalProjection_smul_eq_zero {K : Set E} {u : E} (hu : ∀ x ∈ K, ⟪x, u⟫ = 0)
    (s : ℝ) : (Submodule.span ℝ K).orthogonalProjectionOnto (s • u) = 0 := by
  have hL : ∀ t ∈ Submodule.span ℝ K, ⟪u, t⟫ = 0 := by
    have h : Submodule.span ℝ K ≤ (ℝ ∙ u)ᗮ := Submodule.span_le.2 fun x hx ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [real_inner_comm]; exact hu x hx)
    exact fun t ht ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h ht)
  rw [← inner_self_eq_zero (𝕜 := ℝ),
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := Submodule.span ℝ K),
    real_inner_smul_left, hL _ (Submodule.coe_mem _), mul_zero]

theorem inv_sqrt_pow_le_cos_pow (d : ℕ) {r q s : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hs : 0 ≤ s) :
    (1 / √(1 + (s / r) ^ 2)) ^ d ≤ cos (arctan (s / q)) ^ d := by
  rw [cos_arctan]
  have h1 : s / q ≤ s / r := div_le_div_of_nonneg_left hs hr hrq
  have h2 : (s / q) ^ 2 ≤ (s / r) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hs (hr.trans_le hrq).le) h1 2
  have h3 : √(1 + (s / q) ^ 2) ≤ √(1 + (s / r) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h4 : 0 < √(1 + (s / q) ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le h4 h3) d

theorem orthogonal_increment_bounds {K : Set E} (hKc : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K)
    (hd : 1 ≤ Module.finrank ℝ (Submodule.span ℝ K)) {u : E} (hu1 : ‖u‖ = 1)
    (hu : ∀ x ∈ K, ⟪x, u⟫ = 0) {s : ℝ} (hs : 0 < s) :
    (1 / √(1 + (s / (r / 2)) ^ 2)) ^ Module.finrank ℝ (Submodule.span ℝ K) *
        (orthogonalIncrementConstant (Module.finrank ℝ (Submodule.span ℝ K)) * polarVolume K *
          s ^ (Module.finrank ℝ (Submodule.span ℝ K) + 1)) ≤
        bodyIntrinsicVolume (convexHull ℝ (insert (s • u) K)) - bodyIntrinsicVolume K ∧
      bodyIntrinsicVolume (convexHull ℝ (insert (s • u) K)) - bodyIntrinsicVolume K ≤
        orthogonalIncrementConstant (Module.finrank ℝ (Submodule.span ℝ K)) * polarVolume K *
          s ^ (Module.finrank ℝ (Submodule.span ℝ K) + 1) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  have hK : K.Nonempty := ⟨0, zero_mem_of_ball hr hball⟩
  set L := Submodule.span ℝ K
  have hKL : K ⊆ L := Submodule.subset_span
  set d := Module.finrank ℝ L
  set h : L → ℝ := fun v ↦ supportFunction K v
  have hh : Continuous h := continuous_supportFunction_span hK hR
  have hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v : L, h (ρ • v) = ρ * h v :=
    fun ρ hρ v ↦ supportFunction_span_smul hK hR ρ hρ v
  have hmeas : MeasurableSet {v : L | h v ≤ 1} := measurableSet_le hh.measurable measurable_const
  have hT : L.orthogonalProjectionOnto (s • u) = 0 := orthogonalProjection_smul_eq_zero hu s
  have hz : ‖s • u - L.subtypeₗᵢ 0‖ = s := by
    rw [map_zero, sub_zero, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hq : ∀ e : L, ‖e‖ = 1 → r / 2 ≤ h e := by
    intro e he
    have := mul_norm_le_supportFunction hR hr hball e.2
    have hn : ‖(e : E)‖ = 1 := he
    rw [hn, mul_one] at this
    exact this
  set κ : ℝ := s ^ (d + 1) / ((d : ℝ) + 1) with hκ_def
  set ω : ℝ := (1 / √(1 + (s / (r / 2)) ^ 2)) ^ d
  have hκ : 0 ≤ κ := by positivity
  have hω : 0 ≤ ω := by positivity
  have hr2 : 0 < r / 2 := by linarith
  have hb : ∀ e : L, ‖e‖ = 1 → ENNReal.ofReal (angleIntegral d s (⟪(0 : L), e⟫ - h e)) ≤
      ENNReal.ofReal κ * rayIntegral ({v | h v ≤ 1}.indicator 1) e := by
    intro e he
    have hqe : 0 < h e := hr2.trans_le (hq e he)
    rw [rayIntegral_indicator_le_one hd hhom hqe, ← ENNReal.ofReal_mul hκ, inner_zero_left]
    apply ENNReal.ofReal_le_ofReal
    rw [angleIntegral, integral_max_cos_sub_sin d hd hqe hs.le]
    exact orthogonalAngleValue_le d hd hqe hs.le
  have hb' : ∀ e : L, ‖e‖ = 1 → ENNReal.ofReal (ω * κ) *
      rayIntegral ({v | h v ≤ 1}.indicator 1) e ≤
        ENNReal.ofReal (angleIntegral d s (⟪(0 : L), e⟫ - h e)) := by
    intro e he
    have hqe : 0 < h e := hr2.trans_le (hq e he)
    rw [rayIntegral_indicator_le_one hd hhom hqe, ← ENNReal.ofReal_mul (mul_nonneg hω hκ),
      inner_zero_left]
    apply ENNReal.ofReal_le_ofReal
    rw [angleIntegral, integral_max_cos_sub_sin d hd hqe hs.le]
    refine le_trans ?_ (le_orthogonalAngleValue d hd hqe hs.le)
    have h1 : ω ≤ cos (arctan (s / h e)) ^ d := inv_sqrt_pow_le_cos_pow d hr2 (hq e he) hs.le
    have h2 : 0 ≤ κ * ((1 / h e) ^ d / d) := by positivity
    calc ω * κ * ((1 / h e) ^ d / d) = ω * (κ * ((1 / h e) ^ d / d)) := by ring
      _ ≤ cos (arctan (s / h e)) ^ d * (κ * ((1 / h e) ^ d / d)) :=
          mul_le_mul_of_nonneg_right h1 h2
  have hle := lintegral_incrementDensity_le hd s 0 hh hhom (measurable_one.indicator hmeas) κ hb
  have hge := le_lintegral_incrementDensity hd s 0 hh hhom (measurable_one.indicator hmeas)
    (ω * κ) hb'
  rw [lintegral_indicator_one hmeas] at hle hge
  have hfin := volume_polar_ne_top hR hr hball
  have hne : ENNReal.ofReal (directionConstant d) * ENNReal.ofReal κ *
      volume {v : L | h v ≤ 1} ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfin
  have h1 := ENNReal.toReal_mono hne hle
  have h2 := ENNReal.toReal_mono (ne_top_of_le_ne_top hne hle) hge
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (directionConstant_nonneg d),
    ENNReal.toReal_ofReal (directionConstant_nonneg (Module.finrank ℝ L)),
    ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal (mul_nonneg hω hκ)] at h1 h2
  rw [increment_eq_lintegral L hK hR hKL (s • u), hT, hz, polarVolume_eq hK hR,
    ← orthogonal_constant_eq d]
  have hs2 : 0 ≤ √(2 * π) := Real.sqrt_nonneg _
  have e1 : √(2 * π) * directionConstant d / ((d : ℝ) + 1) *
        (volume {v : L | h v ≤ 1}).toReal * s ^ (d + 1) =
      √(2 * π) * (directionConstant d * κ * (volume {v : L | h v ≤ 1}).toReal) := by
    rw [hκ_def]
    ring
  have e2 : ω * (√(2 * π) * directionConstant d / ((d : ℝ) + 1) *
        (volume {v : L | h v ≤ 1}).toReal * s ^ (d + 1)) =
      √(2 * π) * (directionConstant d * (ω * κ) * (volume {v : L | h v ≤ 1}).toReal) := by
    rw [hκ_def]
    ring
  exact ⟨e2.trans_le (mul_le_mul_of_nonneg_left h2 hs2),
    (mul_le_mul_of_nonneg_left h1 hs2).trans_eq e1.symm⟩

theorem tendsto_orthogonal_increment {K : Set E} (hKc : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K)
    (hd : 1 ≤ Module.finrank ℝ (Submodule.span ℝ K)) {u : E} (hu1 : ‖u‖ = 1)
    (hu : ∀ x ∈ K, ⟪x, u⟫ = 0) :
    Tendsto (fun s : ℝ ↦ (bodyIntrinsicVolume (convexHull ℝ (insert (s • u) K)) -
        bodyIntrinsicVolume K) / s ^ (Module.finrank ℝ (Submodule.span ℝ K) + 1)) (𝓝[>] 0)
      (𝓝 (orthogonalIncrementConstant (Module.finrank ℝ (Submodule.span ℝ K)) *
        polarVolume K)) := by
  set d := Module.finrank ℝ (Submodule.span ℝ K)
  set A := orthogonalIncrementConstant d * polarVolume K
  have hcont : Continuous fun s : ℝ ↦ (1 / √(1 + (s / (r / 2)) ^ 2)) ^ d * A := by
    refine (Continuous.pow ?_ d).mul continuous_const
    exact continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hval : (1 / √(1 + ((0 : ℝ) / (r / 2)) ^ 2)) ^ d * A = A := by simp
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hval] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs' : (0 : ℝ) < s := hs
    have hb := (orthogonal_increment_bounds hKc hr hball hd hu1 hu hs').1
    rw [le_div_iff₀ (pow_pos hs' _)]
    calc (1 / √(1 + (s / (r / 2)) ^ 2)) ^ d * A * s ^ (d + 1) =
        (1 / √(1 + (s / (r / 2)) ^ 2)) ^ d * (A * s ^ (d + 1)) := by ring
      _ ≤ _ := hb
  · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs' : (0 : ℝ) < s := hs
    have hb := (orthogonal_increment_bounds hKc hr hball hd hu1 hu hs').2
    rw [div_le_iff₀ (pow_pos hs' _)]
    exact hb

end B0121
