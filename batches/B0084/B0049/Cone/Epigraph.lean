module

public import B0049.Cone.Polyhedral
public import B0049.Cone.Sector
public import B0049.Gaussian.Split
public import B0049.Cone.SupportFunction

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def epigraphCone (n : E) {N : ℕ} (a : Fin N → (ℝ ∙ n)ᗮ) : Set E :=
  polyCone fun j ↦ n - (a j : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_orthogonal {n : E} (x : (ℝ ∙ n)ᗮ) : ⟪n, (x : E)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_sub_smul_add {n : E} (hn : ‖n‖ = 1) (b x : (ℝ ∙ n)ᗮ) (t : ℝ) :
    ⟪n - (b : E), t • n + (x : E)⟫ = t - ⟪b, x⟫ := by
  have h1 : ⟪n, (x : E)⟫ = 0 := inner_orthogonal x
  have h2 : ⟪(b : E), n⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_orthogonal b
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, h1, h2, ← Submodule.coe_inner]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_epigraphCone {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N] (a : Fin N → (ℝ ∙ n)ᗮ)
    (t : ℝ) (x : (ℝ ∙ n)ᗮ) :
    t • n + (x : E) ∈ epigraphCone n a ↔ supportFun a x ≤ t := by
  simp only [epigraphCone, polyCone, mem_ofPred_eq, inner_sub_smul_add hn, sub_nonneg,
    supportFun_le_iff]

theorem gaussianMass_epigraphCone {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) :
    gaussianMass (epigraphCone n a) = ∫ x, tail (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
  have hK : MeasurableSet (epigraphCone n a) := (isClosed_polyCone _).measurableSet
  have hi : Integrable ((epigraphCone n a).indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator hK
  have h := (integral_split n hn hi).1
  unfold gaussianMass
  rw [← measureReal_def, ← integral_indicator_one hK, h]
  congr 1
  ext x
  have e : (fun t ↦ (epigraphCone n a).indicator (1 : E → ℝ) (t • n + (x : E))) =
      (Ici (supportFun a x)).indicator 1 := by
    ext t
    by_cases ht : supportFun a x ≤ t
    · have hm : t • n + (x : E) ∈ epigraphCone n a := (mem_epigraphCone hn a t x).2 ht
      simp [indicator_of_mem hm, indicator_of_mem (show t ∈ Ici _ from ht)]
    · have hm : t • n + (x : E) ∉ epigraphCone n a := fun h ↦ ht ((mem_epigraphCone hn a t x).1 h)
      simp [indicator_of_notMem hm, indicator_of_notMem (show t ∉ Ici _ from ht)]
  rw [e, integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici]

theorem integrable_epigraphCone_integrand {n : E} {N : ℕ} [NeZero N] (a : Fin N → (ℝ ∙ n)ᗮ) :
    Integrable (fun x : (ℝ ∙ n)ᗮ ↦ phi (supportFun a x) • n +
      tail (supportFun a x) • (x : E)) (stdGaussian (ℝ ∙ n)ᗮ) := by
  have hc := continuous_supportFun a
  have hx : Integrable (fun x : (ℝ ∙ n)ᗮ ↦ ‖x‖) (stdGaussian (ℝ ∙ n)ᗮ) :=
    (IsGaussian.integrable_id (μ := stdGaussian (ℝ ∙ n)ᗮ)).norm
  refine Integrable.add ?_ ?_
  · refine Integrable.smul_const ?_ n
    refine Integrable.of_bound (continuous_phi.comp hc).aestronglyMeasurable (phi 0)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (phi_nonneg _)]
    exact phi_le _
  · refine hx.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((continuous_tail.comp hc).smul continuous_subtype_val).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (tail_nonneg _), Submodule.norm_coe]
      exact mul_le_of_le_one_left (norm_nonneg _) (tail_le_one _)

theorem scaledFirstMoment_epigraphCone {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) :
    scaledFirstMoment (epigraphCone n a) = √(2 * π) • ∫ x, (phi (supportFun a x) • n +
      tail (supportFun a x) • (x : E)) ∂stdGaussian (ℝ ∙ n)ᗮ := by
  have hK : MeasurableSet (epigraphCone n a) := (isClosed_polyCone _).measurableSet
  have hid : Integrable (fun y : E ↦ y) (stdGaussian E) := IsGaussian.integrable_id
  have h := (integral_split n hn (hid.indicator hK)).1
  have hg : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) :=
    IsGaussian.integrable_id (μ := gaussianReal 0 1)
  unfold scaledFirstMoment gaussianFirstMoment
  rw [← integral_indicator hK, h]
  congr 2
  ext x
  set c := supportFun a x
  have e : (fun t ↦ (epigraphCone n a).indicator (fun y ↦ y) (t • n + (x : E))) =
      fun t ↦ (Ici c).indicator (fun t ↦ t) t • n + (Ici c).indicator (1 : ℝ → ℝ) t • (x : E) := by
    ext t
    by_cases ht : c ≤ t
    · have hm : t • n + (x : E) ∈ epigraphCone n a := (mem_epigraphCone hn a t x).2 ht
      simp [indicator_of_mem hm, indicator_of_mem (show t ∈ Ici c from ht)]
    · have hm : t • n + (x : E) ∉ epigraphCone n a := fun h ↦ ht ((mem_epigraphCone hn a t x).1 h)
      simp [indicator_of_notMem hm, indicator_of_notMem (show t ∉ Ici c from ht)]
  have h1 : Integrable ((Ici c).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  rw [e, integral_add ((hg.indicator measurableSet_Ici).smul_const n) (h1.smul_const (x : E)),
    integral_smul_const, integral_smul_const, integral_indicator_Ici_mul,
    integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici]

theorem inner_scaledFirstMoment_epigraphCone {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) :
    ⟪n, scaledFirstMoment (epigraphCone n a)⟫ =
      √(2 * π) * ∫ x, phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
  rw [scaledFirstMoment_epigraphCone hn a, real_inner_smul_right,
    ← integral_inner (integrable_epigraphCone_integrand a) n]
  congr 2
  ext x
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, inner_orthogonal x]
  ring

end B0049
