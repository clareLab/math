module

public import B0130.GaussianMoments

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace
open B0070

theorem measurePreserving_toLp_two :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) γ[2] := by
  have h1 := MeasurePreserving.symm _
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1))
  have h2 : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (Measure.pi fun _ ↦ gaussianReal 0 1) γ[2] := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  convert h2.comp h1 using 1
  funext p
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

theorem integral_stdGaussian_two {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Integrable F γ[2]) :
    ∫ z, F z ∂γ[2] =
      ∫ y, ∫ x, F (WithLp.toLp 2 ![x, y]) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_toLp_two
  have hF' : Integrable F (Measure.map
      (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    rw [hmp.map_eq]
    exact hF
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF'.1,
    integral_prod_symm (fun p : ℝ × ℝ ↦ F (WithLp.toLp 2 ![p.1, p.2]))
      (hmp.integrable_comp_of_integrable hF)]

theorem integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hb x)

theorem ornsteinUhlenbeck_toLp_two {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ 1) (ρ x y : ℝ) :
    ornsteinUhlenbeck ρ f (WithLp.toLp 2 ![x, y]) =
      ∫ w₂, ∫ w₁, f (WithLp.toLp 2 ![ρ * x + √(1 - ρ ^ 2) * w₁, ρ * y + √(1 - ρ ^ 2) * w₂])
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  unfold ornsteinUhlenbeck
  rw [integral_stdGaussian_two (F := fun w ↦ f (ρ • WithLp.toLp 2 ![x, y] + √(1 - ρ ^ 2) • w))
    (integrable_of_abs_le_one (hf.comp (by fun_prop)).aestronglyMeasurable fun w ↦ hb _)]
  refine integral_congr_ae (ae_of_all _ fun w₂ ↦ integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_))
  refine congrArg f (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> simp

theorem toLp_two_apply_zero (x y : ℝ) : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x :=
  rfl

theorem toLp_two_apply_one (x y : ℝ) : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y :=
  rfl

theorem inner_single_zero_two (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z⟫ = z 0 := by
  simp [EuclideanSpace.inner_single_left]

theorem indicator_halfSpace_toLp_two (x y : ℝ) :
    (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) = (Ici (0 : ℝ)).indicator 1 x := by
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (by simp [halfSpace, inner_single_zero_two, hx]),
      indicator_of_mem (by simpa using hx)]
    rfl
  · rw [indicator_of_notMem (by simp [halfSpace, inner_single_zero_two, hx]),
      indicator_of_notMem (by simpa using hx)]

theorem abs_indicator_one_mul_le (s : Set ℝ) (G : ℝ → ℝ) (x : ℝ) :
    |s.indicator 1 x * G x| ≤ |G x| := by
  by_cases hx : x ∈ s <;> simp [hx]

theorem integral_indicator_Ici_mul_gaussianReal (G : ℝ → ℝ) (a : ℝ) :
    ∫ x, (Ici a).indicator 1 x * G x ∂gaussianReal 0 1 = ∫ x in Ici a, G x * phi x := by
  rw [integral_gaussianReal_eq_mul]
  have e : (fun x ↦ (Ici a).indicator 1 x * G x * phi x) =
      (Ici a).indicator (fun x ↦ G x * phi x) := by
    funext x
    by_cases hx : x ∈ Ici a <;> simp [hx]
  rw [e, integral_indicator measurableSet_Ici]

theorem integrable_mul_phi_of_abs_le {G : ℝ → ℝ} (hG : Continuous G) {M : ℝ}
    (hM : ∀ x, |G x| ≤ M) : Integrable (fun x ↦ G x * phi x) :=
  integrable_phi.bdd_mul (c := M) hG.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hM x)

theorem integral_indicator_sub_mul_gaussianReal {G : ℝ → ℝ} (hG : Continuous G) {M : ℝ}
    (hM : ∀ x, |G x| ≤ M) (h : ℝ) :
    ∫ x, ((Ici 0).indicator 1 x - (Ici h).indicator 1 x) * G x ∂gaussianReal 0 1 =
      ∫ x in (0 : ℝ)..h, G x * phi x := by
  have hGi := integrable_mul_phi_of_abs_le hG hM
  have hi : ∀ a : ℝ, Integrable (fun x ↦ (Ici a).indicator 1 x * G x) (gaussianReal 0 1) :=
    fun a ↦ (integrable_const M).mono'
      ((measurable_const.indicator measurableSet_Ici).mul hG.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_indicator_one_mul_le _ _ x).trans (hM x))
  simp_rw [sub_mul]
  rw [integral_sub (hi 0) (hi h), integral_indicator_Ici_mul_gaussianReal G,
    integral_indicator_Ici_mul_gaussianReal G,
    intervalIntegral.integral_Ici_sub_Ici' hGi.integrableOn hGi.integrableOn]

theorem integral_indicator_sub_comp_affine (a h : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ w, ((Ici 0).indicator 1 (a + s * w) - (Ici h).indicator 1 (a + s * w))
        ∂gaussianReal 0 1 = normalCdf ((h - a) / s) - normalCdf (-a / s) := by
  have e : ∀ b w : ℝ, (Ici b).indicator (1 : ℝ → ℝ) (a + s * w) =
      (Ici ((b - a) / s)).indicator 1 w := by
    intro b w
    have hiff : b ≤ a + s * w ↔ (b - a) / s ≤ w := by
      rw [div_le_iff₀ hs]
      constructor <;> intro k <;> linarith
    by_cases hw : (b - a) / s ≤ w
    · rw [indicator_of_mem (mem_Ici.2 (hiff.2 hw)), indicator_of_mem (mem_Ici.2 hw)]
      rfl
    · rw [indicator_of_notMem (fun k ↦ hw (hiff.1 (mem_Ici.1 k))),
        indicator_of_notMem (fun k ↦ hw (mem_Ici.1 k))]
  have hI : ∀ b : ℝ, Integrable ((Ici b).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    fun b ↦ (integrable_const 1).indicator measurableSet_Ici
  simp_rw [e]
  rw [integral_sub (hI _) (hI _),
    integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Ici,
    gaussianReal_real_Ici, gaussianReal_real_Ici]
  rw [show (0 - a) / s = -a / s by ring]
  ring

end B0130
