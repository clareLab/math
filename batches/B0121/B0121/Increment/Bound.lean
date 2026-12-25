module

public import B0121.Increment.Transfer
public import B0121.Increment.Young
public import B0121.Increment.SinePowerGamma
public import B0121.Increment.AngleIntegral

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

theorem increment_constant_eq (d : ℕ) :
    √(2 * π) * directionConstant d *
        (d * ((d : ℝ) ^ d * sinPowIntegral d π / ((d : ℝ) + 1) ^ (d + 1))) =
      incrementConstant d := by
  rw [directionConstant, radialGammaIntegral_eq, sinPowIntegral_pi_eq, incrementConstant]
  have hπ := pi_pos
  have h1 : (2 * π) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * (π ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hπ.le, mul_inv]
  have h2 : π ^ (((d : ℝ) - 1) / 2) = π ^ ((d : ℝ) / 2) / √π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hπ]
    congr 1
    ring
  have hg : 0 < Gamma (((d : ℝ) + 2) / 2) := Gamma_pos_of_pos (by positivity)
  have h3 : 0 < π ^ ((d : ℝ) / 2) := by positivity
  have h4 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have h5 : 0 < √π := Real.sqrt_pos.2 hπ
  have h6 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h7 : (0 : ℝ) < d + 1 := by positivity
  rw [h1, h2, div_pow]
  field_simp
  ring

theorem orthogonal_constant_eq (d : ℕ) :
    √(2 * π) * directionConstant d / ((d : ℝ) + 1) = orthogonalIncrementConstant d := by
  rw [directionConstant, radialGammaIntegral_eq, orthogonalIncrementConstant]
  have hπ := pi_pos
  have h1 : (2 * π) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * (π ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hπ.le, mul_inv]
  have h3 : 0 < π ^ ((d : ℝ) / 2) := by positivity
  have h4 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have h6 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h7 : (0 : ℝ) < d + 1 := by positivity
  rw [h1]
  field_simp

section Generic

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem lintegral_incrementDensity_le_volume (hd : 1 ≤ Module.finrank ℝ V) {z : ℝ}
    (hz0 : 0 ≤ z) (a : V) {h : V → ℝ} (hh : Continuous h)
    (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v) (hq : ∀ e : V, ‖e‖ = 1 → 0 < h e)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : z ^ 2 + ‖a‖ ^ 2 ≤ ρ ^ 2) :
    ∫⁻ u, incrementDensity z a h u ≤
      ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) *
        ENNReal.ofReal (Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) ^ Module.finrank ℝ V *
          sinPowIntegral (Module.finrank ℝ V) π /
            ((Module.finrank ℝ V : ℝ) + 1) ^ (Module.finrank ℝ V + 1)) *
          ρ ^ (Module.finrank ℝ V + 1)) * volume {v : V | h v ≤ 1} := by
  set d := Module.finrank ℝ V with hdd
  have hmeas : MeasurableSet {v : V | h v ≤ 1} := measurableSet_le hh.measurable measurable_const
  set M : ℝ := (d : ℝ) ^ d * sinPowIntegral d π / ((d : ℝ) + 1) ^ (d + 1) with hM
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (by positivity)
    (sinPowIntegral_pos d pi_pos le_rfl).le) (by positivity)
  have hκ : 0 ≤ d * M * ρ ^ (d + 1) := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM0)
    (by positivity)
  have hb : ∀ e : V, ‖e‖ = 1 → ENNReal.ofReal (angleIntegral d z (⟪a, e⟫ - h e)) ≤
      ENNReal.ofReal (d * M * ρ ^ (d + 1)) * rayIntegral ({v | h v ≤ 1}.indicator 1) e := by
    intro e he
    have hqe := hq e he
    rw [rayIntegral_indicator_le_one hd hhom hqe, ← ENNReal.ofReal_mul hκ]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨θ, hθ, hθe⟩ := integral_max_cos_sin d hd hz0 (⟪a, e⟫ - h e)
    rw [angleIntegral, hθe]
    have ha : z ^ 2 + ⟪a, e⟫ ^ 2 ≤ ρ ^ 2 := by
      have h1 := abs_real_inner_le_norm a e
      rw [he, mul_one] at h1
      have h2 : ⟪a, e⟫ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    refine (one_direction_bound d hd hqe hρ0 ha hθ.1 hθ.2).trans (le_of_eq ?_)
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hq' := hqe.ne'
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [hM, ← hdd]
    field_simp
    rw [one_div, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hq')]
  have hle := lintegral_incrementDensity_le hd z a hh hhom
    (measurable_one.indicator hmeas) _ hb
  rwa [lintegral_indicator_one hmeas] at hle

end Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polar_iff {K : Set E} (hK : K.Nonempty) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (v : E) :
    (∀ x ∈ K, ⟪x, v⟫ ≤ 1) ↔ supportFunction K v ≤ 1 :=
  ⟨supportFunction_le hK, fun h _ hx ↦ (inner_le_supportFunction hR hx v).trans h⟩

theorem polarVolume_eq {K : Set E} (hK : K.Nonempty) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    polarVolume K =
      (volume {v : Submodule.span ℝ K | supportFunction K v ≤ 1}).toReal := by
  unfold polarVolume
  simp_rw [polar_iff hK hR]

theorem volume_polar_ne_top {K : Set E} {R r : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) :
    volume {v : Submodule.span ℝ K | supportFunction K v ≤ 1} ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono fun v hv ↦ ?_)
    (measure_closedBall_lt_top (x := (0 : Submodule.span ℝ K)) (r := 2 / r)))
  have h1 := mul_norm_le_supportFunction hR hr hball v.2
  have h2 : supportFunction K v ≤ 1 := hv
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hr]
  have : ‖v‖ = ‖(v : E)‖ := rfl
  rw [this]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_supportFunction_span {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    Continuous fun v : Submodule.span ℝ K ↦ supportFunction K v :=
  (continuous_supportFunction hK hR).comp continuous_subtype_val

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem supportFunction_span_smul {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (ρ : ℝ) (hρ : 0 < ρ) (v : Submodule.span ℝ K) :
    supportFunction K ((ρ • v : Submodule.span ℝ K) : E) = ρ * supportFunction K v :=
  supportFunction_smul hK hR hρ v

theorem increment_le_of_ball {K : Set E} (hKc : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K)
    (hd : 1 ≤ Module.finrank ℝ (Submodule.span ℝ K)) (p : E) :
    bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K ≤
      incrementConstant (Module.finrank ℝ (Submodule.span ℝ K)) * polarVolume K *
        ‖p‖ ^ (Module.finrank ℝ (Submodule.span ℝ K) + 1) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  have hK : K.Nonempty := ⟨0, zero_mem_of_ball hr hball⟩
  set L := Submodule.span ℝ K
  have hKL : K ⊆ L := Submodule.subset_span
  set d := Module.finrank ℝ L
  set h : L → ℝ := fun v ↦ supportFunction K v
  have hh : Continuous h := continuous_supportFunction_span hK hR
  have hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v : L, h (ρ • v) = ρ * h v :=
    fun ρ hρ v ↦ supportFunction_span_smul hK hR ρ hρ v
  have hTS : ∀ (g : E) (t : L), ⟪L.orthogonalProjectionOnto g, t⟫ = ⟪g, L.subtypeₗᵢ t⟫ :=
    fun g t ↦ Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := L) t g
  set T := L.orthogonalProjectionOnto
  set z := ‖p - L.subtypeₗᵢ (T p)‖
  have hz : z ^ 2 + ‖T p‖ ^ 2 = ‖p‖ ^ 2 := norm_sq_sub_adjoint_add T L.subtypeₗᵢ hTS p
  have hq : ∀ e : L, ‖e‖ = 1 → 0 < h e := by
    intro e he
    have := mul_norm_le_supportFunction hR hr hball e.2
    have hn : ‖(e : E)‖ = 1 := he
    rw [hn] at this
    exact lt_of_lt_of_le (by linarith) this
  have hle := lintegral_incrementDensity_le_volume hd (norm_nonneg _) (T p) hh hhom hq
    (norm_nonneg p) (by linarith [hz] : z ^ 2 + ‖T p‖ ^ 2 ≤ ‖p‖ ^ 2)
  set M : ℝ := (d : ℝ) ^ d * sinPowIntegral d π / ((d : ℝ) + 1) ^ (d + 1) with hM
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (by positivity)
    (sinPowIntegral_pos d pi_pos le_rfl).le) (by positivity)
  have hκ : 0 ≤ d * M * ‖p‖ ^ (d + 1) := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM0)
    (by positivity)
  rw [← ENNReal.ofReal_mul (directionConstant_nonneg d)] at hle
  have hfin := volume_polar_ne_top hR hr hball
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg (directionConstant_nonneg d) hκ)] at h1
  rw [increment_eq_lintegral L hK hR hKL p, polarVolume_eq hK hR, ← increment_constant_eq d]
  have hs : 0 ≤ √(2 * π) := Real.sqrt_nonneg _
  have e : √(2 * π) * directionConstant d *
        (d * ((d : ℝ) ^ d * sinPowIntegral d π / ((d : ℝ) + 1) ^ (d + 1))) *
          (volume {v : L | h v ≤ 1}).toReal * ‖p‖ ^ (d + 1) =
      √(2 * π) * (directionConstant d * (d * M * ‖p‖ ^ (d + 1)) *
        (volume {v : L | h v ≤ 1}).toReal) := by
    rw [hM]
    ring
  exact (mul_le_mul_of_nonneg_left h1 hs).trans_eq e.symm

end B0121
