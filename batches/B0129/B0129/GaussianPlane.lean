module

public import B0129.SignProduct
public import B0129.NormalBounds
public import B0070.Robust.Deficit

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open B0070

theorem integral_indicator_Ici_gaussianReal (c : ℝ) :
    ∫ t, (Ici c).indicator (1 : ℝ → ℝ) t ∂gaussianReal 0 1 = 1 - normalCdf c := by
  rw [integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici]

theorem integral_indicator_Ici_mul_gaussianReal (c : ℝ) :
    ∫ t, (Ici c).indicator (1 : ℝ → ℝ) t * t ∂gaussianReal 0 1 = phi c := by
  rw [integral_gaussianReal_eq]
  have he : (fun t ↦ phi t • ((Ici c).indicator (1 : ℝ → ℝ) t * t)) =
      (Ici c).indicator (fun t ↦ t * phi t) := by
    ext t
    by_cases ht : t ∈ Ici c <;> simp [ht, mul_comm]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_mul_phi]

theorem integrable_indicator_Ici_gaussianReal (c : ℝ) :
    Integrable ((Ici c).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Ici

theorem measurable_indicator_Ici (c : ℝ) : Measurable ((Ici c).indicator (1 : ℝ → ℝ)) :=
  measurable_const.indicator measurableSet_Ici

theorem abs_indicator_Ici_le (c t : ℝ) : |(Ici c).indicator (1 : ℝ → ℝ) t| ≤ 1 := by
  by_cases ht : t ∈ Ici c <;> simp [ht]

theorem integral_mul_coord_two {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫ x, f (x 0) * g (x 1) ∂γ[2] =
      (∫ t, f t ∂gaussianReal 0 1) * ∫ t, g t ∂gaussianReal 0 1 := by
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0) * g (x 1) :=
    (hf.comp (continuous_euclidean_apply 0).measurable).mul
      (hg.comp (continuous_euclidean_apply 1).measurable)
  rw [integral_stdGaussian_eq_integral_pi hF.aestronglyMeasurable]
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
    ![f, g]
  simpa [Fin.prod_univ_two] using h

theorem integral_coord_zero_two {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (x 0) ∂γ[2] = ∫ t, f t ∂gaussianReal 0 1 := by
  simpa using integral_mul_coord_two hf (measurable_const (a := (1 : ℝ)))

theorem integral_coord_one_two {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (x 1) ∂γ[2] = ∫ t, f t ∂gaussianReal 0 1 := by
  simpa using integral_mul_coord_two (measurable_const (a := (1 : ℝ))) hf

theorem linearGrowth_coord {m : ℕ} (i : Fin m) :
    LinearGrowth fun x : EuclideanSpace ℝ (Fin m) ↦ x i := by
  simpa only [inner_single_one] using linearGrowth_inner (EuclideanSpace.single i (1 : ℝ))

theorem LinearGrowth.bounded_mul {m : ℕ} {h g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : Measurable h) (h1 : ∀ x, |h x| ≤ 1) (hg : LinearGrowth g) :
    LinearGrowth fun x ↦ h x * g x := by
  obtain ⟨hgm, C, hC⟩ := hg
  refine ⟨hh.mul hgm, C, fun x ↦ ?_⟩
  rw [abs_mul]
  calc |h x| * |g x| ≤ 1 * |g x| := mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg _)
    _ ≤ C * (1 + ‖x‖) := by rw [one_mul]; exact hC x

theorem linearGrowth_indicator_Ici_coord {m : ℕ} (c : ℝ) (i : Fin m) :
    LinearGrowth fun x : EuclideanSpace ℝ (Fin m) ↦ (Ici c).indicator (1 : ℝ → ℝ) (x i) :=
  linearGrowth_of_abs_le ((measurable_indicator_Ici c).comp
    (continuous_euclidean_apply i).measurable) fun x ↦ abs_indicator_Ici_le c (x i)

theorem indicator_halfSpace_single {m : ℕ} (i : Fin m) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (halfSpace (EuclideanSpace.single i (1 : ℝ)) c).indicator
        (1 : EuclideanSpace ℝ (Fin m) → ℝ) x = (Ici c).indicator 1 (x i) := by
  simp only [Set.indicator_apply, halfSpace, mem_ofPred_eq, inner_single_one, mem_Ici,
    Pi.one_apply]

theorem eq_coord_smul_two (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp

theorem setIntegral_coord {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))} (i : Fin m) :
    (∫ x in A, x ∂γ[m]) i = ∫ x in A, x i ∂γ[m] := by
  have hI : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ x) ((γ[m]).restrict A) :=
    IsGaussian.integrable_id.integrableOn
  rw [← inner_single_one i (∫ x in A, x ∂γ[m]), ← integral_inner hI]
  simp_rw [inner_single_one]

theorem indicator_union_halfSpace_single (c d : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (halfSpace (EuclideanSpace.single 0 (1 : ℝ)) c ∪
        halfSpace (EuclideanSpace.single 1 (1 : ℝ)) d).indicator g x =
      ((Ici c).indicator 1 (x 0) + (Ici d).indicator 1 (x 1) -
        (Ici c).indicator 1 (x 0) * (Ici d).indicator 1 (x 1)) * g x := by
  simp only [Set.indicator_apply, mem_union, halfSpace, mem_ofPred_eq, inner_single_one,
    mem_Ici, Pi.one_apply]
  by_cases h1 : c ≤ x 0 <;> by_cases h2 : d ≤ x 1 <;> simp [h1, h2]

theorem measurableSet_union_halfSpace_single (c d : ℝ) :
    MeasurableSet (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) c ∪
      halfSpace (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) d) :=
  (measurableSet_halfSpace _ c).union (measurableSet_halfSpace _ d)

theorem stdGaussian_real_union_halfSpace_single (c d : ℝ) :
    (γ[2]).real (halfSpace (EuclideanSpace.single 0 (1 : ℝ)) c ∪
        halfSpace (EuclideanSpace.single 1 (1 : ℝ)) d) =
      1 - normalCdf c * normalCdf d := by
  rw [← integral_indicator_one (measurableSet_union_halfSpace_single c d)]
  simp_rw [indicator_union_halfSpace_single c d, Pi.one_apply, mul_one]
  have i0 := (linearGrowth_indicator_Ici_coord (m := 2) c 0).integrable
  have i1 := (linearGrowth_indicator_Ici_coord (m := 2) d 1).integrable
  have i01 := (linearGrowth_indicator_Ici_coord (m := 2) c 0).integrable_mul
    (linearGrowth_indicator_Ici_coord d 1)
  rw [integral_sub (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Ici c).indicator (1 : ℝ → ℝ) (x 0) + (Ici d).indicator 1 (x 1)) (i0.add i1) i01,
    integral_add i0 i1, integral_coord_zero_two (measurable_indicator_Ici c),
    integral_coord_one_two (measurable_indicator_Ici d),
    integral_mul_coord_two (measurable_indicator_Ici c) (measurable_indicator_Ici d),
    integral_indicator_Ici_gaussianReal, integral_indicator_Ici_gaussianReal]
  ring

theorem setIntegral_union_halfSpace_single (c d : ℝ) :
    ∫ x in halfSpace (EuclideanSpace.single 0 (1 : ℝ)) c ∪
        halfSpace (EuclideanSpace.single 1 (1 : ℝ)) d, x ∂γ[2] =
      (phi c * normalCdf d) • EuclideanSpace.single 0 (1 : ℝ) +
        (normalCdf c * phi d) • EuclideanSpace.single 1 (1 : ℝ) := by
  have hA := measurableSet_union_halfSpace_single c d
  have mc := measurable_indicator_Ici c
  have md := measurable_indicator_Ici d
  have hid : Measurable fun t : ℝ ↦ t := measurable_id
  have mcm : Measurable fun t : ℝ ↦ (Ici c).indicator (1 : ℝ → ℝ) t * t := mc.mul hid
  have mdm : Measurable fun t : ℝ ↦ (Ici d).indicator (1 : ℝ → ℝ) t * t := md.mul hid
  have lc := linearGrowth_indicator_Ici_coord (m := 2) c 0
  have ld := linearGrowth_indicator_Ici_coord (m := 2) d 1
  have lx0 := linearGrowth_coord (m := 2) 0
  have lx1 := linearGrowth_coord (m := 2) 1
  have h0 : ∫ x in halfSpace (EuclideanSpace.single 0 (1 : ℝ)) c ∪
      halfSpace (EuclideanSpace.single 1 (1 : ℝ)) d, x 0 ∂γ[2] = phi c * normalCdf d := by
    rw [← integral_indicator hA]
    simp_rw [indicator_union_halfSpace_single c d]
    have e : ∀ x : EuclideanSpace ℝ (Fin 2),
        ((Ici c).indicator (1 : ℝ → ℝ) (x 0) + (Ici d).indicator 1 (x 1) -
          (Ici c).indicator 1 (x 0) * (Ici d).indicator 1 (x 1)) * x 0 =
        (Ici c).indicator 1 (x 0) * x 0 + x 0 * (Ici d).indicator 1 (x 1) -
          (Ici c).indicator 1 (x 0) * x 0 * (Ici d).indicator 1 (x 1) := fun x ↦ by ring
    simp_rw [e]
    have i1 := lc.integrable_mul lx0
    have i2 := lx0.integrable_mul ld
    have i3 := (LinearGrowth.bounded_mul (h := fun x ↦ (Ici c).indicator (1 : ℝ → ℝ) (x 0))
      (mc.comp (continuous_euclidean_apply 0).measurable)
      (fun x ↦ abs_indicator_Ici_le c (x 0)) lx0).integrable_mul ld
    rw [integral_sub (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Ici c).indicator (1 : ℝ → ℝ) (x 0) * x 0 + x 0 * (Ici d).indicator 1 (x 1))
        (i1.add i2) i3, integral_add i1 i2, integral_coord_zero_two mcm,
      integral_mul_coord_two hid md, integral_mul_coord_two mcm md,
      integral_indicator_Ici_mul_gaussianReal, integral_indicator_Ici_gaussianReal,
      integral_id_gaussianReal]
    ring
  have h1 : ∫ x in halfSpace (EuclideanSpace.single 0 (1 : ℝ)) c ∪
      halfSpace (EuclideanSpace.single 1 (1 : ℝ)) d, x 1 ∂γ[2] = normalCdf c * phi d := by
    rw [← integral_indicator hA]
    simp_rw [indicator_union_halfSpace_single c d]
    have e : ∀ x : EuclideanSpace ℝ (Fin 2),
        ((Ici c).indicator (1 : ℝ → ℝ) (x 0) + (Ici d).indicator 1 (x 1) -
          (Ici c).indicator 1 (x 0) * (Ici d).indicator 1 (x 1)) * x 1 =
        (Ici c).indicator 1 (x 0) * x 1 + (Ici d).indicator 1 (x 1) * x 1 -
          (Ici c).indicator 1 (x 0) * ((Ici d).indicator 1 (x 1) * x 1) := fun x ↦ by ring
    simp_rw [e]
    have i1 := lc.integrable_mul lx1
    have i2 := ld.integrable_mul lx1
    have i3 := lc.integrable_mul (LinearGrowth.bounded_mul (h := fun x ↦ (Ici d).indicator
      (1 : ℝ → ℝ) (x 1)) (md.comp (continuous_euclidean_apply 1).measurable)
      (fun x ↦ abs_indicator_Ici_le d (x 1)) lx1)
    rw [integral_sub (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Ici c).indicator (1 : ℝ → ℝ) (x 0) * x 1 + (Ici d).indicator 1 (x 1) * x 1)
        (i1.add i2) i3, integral_add i1 i2, integral_coord_one_two mdm,
      integral_mul_coord_two mc hid, integral_mul_coord_two mc mdm,
      integral_indicator_Ici_mul_gaussianReal, integral_indicator_Ici_gaussianReal,
      integral_id_gaussianReal]
    ring
  rw [eq_coord_smul_two (∫ x in _, x ∂γ[2]), setIntegral_coord, setIntegral_coord, h0, h1]

end B0129
