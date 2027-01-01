module

public import B0206.Base.Carnot.DistanceLowerBound
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

namespace B0206.Base

namespace Stratification

open Filter Topology MeasureTheory

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

theorem coordinateMul_coordinateDilation (r : ℝ) (g y : CoordinateSpace 𝔤) :
    σ.coordinateMul (σ.coordinateDilation r g) (σ.coordinateDilation r y) =
      σ.coordinateDilation r (σ.coordinateMul g y) := by
  simp only [coordinateMul, coordinateDilation_apply, LinearEquiv.symm_apply_apply,
    σ.dilation_bchProduct]

theorem coordinateDilation_comp (r t : ℝ) :
    (σ.coordinateDilation r).comp (σ.coordinateDilation t) = σ.coordinateDilation (r * t) := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, coordinateDilation_apply,
    LinearEquiv.symm_apply_apply, σ.dilation_dilation]

theorem coordinateDilation_one : σ.coordinateDilation 1 = ContinuousLinearMap.id ℝ _ := by
  ext1 x
  simp [coordinateDilation_apply, σ.dilation_one]

omit [FiniteDimensional ℝ 𝔤] in
theorem det_comp_continuousLinearMap (A B : CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤) :
    (A.comp B).det = A.det * B.det := by
  show LinearMap.det ((A : CoordinateSpace 𝔤 →ₗ[ℝ] CoordinateSpace 𝔤).comp
    (B : CoordinateSpace 𝔤 →ₗ[ℝ] CoordinateSpace 𝔤)) = _
  exact LinearMap.det_comp _ _

theorem det_coordinateDilation_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (σ.coordinateDilation r).det ≠ 0 := by
  intro h
  have h1 := congrArg ContinuousLinearMap.det (σ.coordinateDilation_comp r r⁻¹)
  rw [mul_inv_cancel₀ hr, σ.coordinateDilation_one, det_comp_continuousLinearMap, h,
    zero_mul] at h1
  simp [ContinuousLinearMap.det] at h1

noncomputable def leftTranslationDeriv (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) :
    CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 :=
  (fderiv ℝ (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul q.1 q.2) p).comp
    (ContinuousLinearMap.inr ℝ _ _)

noncomputable def rightTranslationDeriv (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) :
    CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 :=
  (fderiv ℝ (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul q.1 q.2) p).comp
    (ContinuousLinearMap.inl ℝ _ _)

theorem hasFDerivAt_coordinateMul :
    ∀ p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤,
      HasFDerivAt (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul q.1 q.2)
        (fderiv ℝ (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
          σ.coordinateMul q.1 q.2) p) p := fun p =>
  (((σ.contDiff_coordinateMul (n := 1)).differentiable (by norm_num)) p).hasFDerivAt

theorem hasFDerivAt_coordinateMul_left (g x : CoordinateSpace 𝔤) :
    HasFDerivAt (fun y => σ.coordinateMul g y) (σ.leftTranslationDeriv (g, x)) x := by
  have h := (σ.hasFDerivAt_coordinateMul (g, x)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) g x)
  exact h

theorem hasFDerivAt_coordinateMul_right (g x : CoordinateSpace 𝔤) :
    HasFDerivAt (fun y => σ.coordinateMul y g) (σ.rightTranslationDeriv (x, g)) x := by
  have h := (σ.hasFDerivAt_coordinateMul (x, g)).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x g)
  exact h

theorem continuous_fderiv_coordinateMul :
    Continuous (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
      fderiv ℝ (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul q.1 q.2) p) :=
  (σ.contDiff_coordinateMul (n := 1)).continuous_fderiv (by norm_num)

theorem continuous_det_leftTranslationDeriv :
    Continuous fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => (σ.leftTranslationDeriv p).det :=
  ContinuousLinearMap.continuous_det.comp
    (σ.continuous_fderiv_coordinateMul.clm_comp continuous_const)

theorem continuous_det_rightTranslationDeriv :
    Continuous fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => (σ.rightTranslationDeriv p).det :=
  ContinuousLinearMap.continuous_det.comp
    (σ.continuous_fderiv_coordinateMul.clm_comp continuous_const)

omit [FiniteDimensional ℝ 𝔤] in
theorem det_comp_eq {A B C D : CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤}
    (h : A.comp B = C.comp D)
    (hB : B.det ≠ 0) (hC : C.det = B.det) : A.det = D.det := by
  have h1 := congrArg ContinuousLinearMap.det h
  rw [det_comp_continuousLinearMap, det_comp_continuousLinearMap, hC] at h1
  exact mul_right_cancel₀ hB (h1.trans (mul_comm _ _))

variable (h2 : 2 ≤ σ.step)
include h2

theorem coordinateMul_zero_left (y : CoordinateSpace 𝔤) : σ.coordinateMul 0 y = y := by
  rw [coordinateMul, map_zero, σ.bchProduct_zero_left' (by omega), LinearEquiv.apply_symm_apply]

theorem coordinateMul_neg_cancel_left (g y : CoordinateSpace 𝔤) :
    σ.coordinateMul (-g) (σ.coordinateMul g y) = y := by
  simp only [coordinateMul, map_neg, LinearEquiv.symm_apply_apply]
  rw [← σ.bchProduct_assoc, σ.bchProduct_neg_left (by omega), σ.bchProduct_zero_left' (by omega),
    LinearEquiv.apply_symm_apply]

theorem coordinateMul_cancel_left (g y : CoordinateSpace 𝔤) :
    σ.coordinateMul g (σ.coordinateMul (-g) y) = y := by
  have h := σ.coordinateMul_neg_cancel_left h2 (-g) y
  rwa [neg_neg] at h

theorem coordinateMul_neg_cancel_right (g y : CoordinateSpace 𝔤) :
    σ.coordinateMul (σ.coordinateMul y g) (-g) = y := by
  simp only [coordinateMul, map_neg, LinearEquiv.symm_apply_apply]
  rw [σ.bchProduct_assoc, σ.bchProduct_neg_right (by omega), σ.bchProduct_zero_right' (by omega),
    LinearEquiv.apply_symm_apply]

theorem coordinateMul_cancel_right (g y : CoordinateSpace 𝔤) :
    σ.coordinateMul (σ.coordinateMul y (-g)) g = y := by
  have h := σ.coordinateMul_neg_cancel_right h2 (-g) y
  rwa [neg_neg] at h

theorem leftTranslationDeriv_zero : σ.leftTranslationDeriv (0, 0) = ContinuousLinearMap.id ℝ _ := by
  have h := σ.hasFDerivAt_coordinateMul_left 0 0
  have hid : (fun y => σ.coordinateMul 0 y) = id := funext (σ.coordinateMul_zero_left h2)
  rw [hid] at h
  exact h.unique (hasFDerivAt_id 0)

theorem rightTranslationDeriv_zero :
    σ.rightTranslationDeriv (0, 0) = ContinuousLinearMap.id ℝ _ := by
  have h := σ.hasFDerivAt_coordinateMul_right 0 0
  have hid : (fun y => σ.coordinateMul y 0) = id := funext (σ.coordinateMul_zero_right h2)
  rw [hid] at h
  exact h.unique (hasFDerivAt_id 0)

omit h2 in
theorem det_leftTranslationDeriv_dilation {r : ℝ} (hr : r ≠ 0) (g x : CoordinateSpace 𝔤) :
    (σ.leftTranslationDeriv (σ.coordinateDilation r g, σ.coordinateDilation r x)).det =
      (σ.leftTranslationDeriv (g, x)).det := by
  have h1 := (σ.hasFDerivAt_coordinateMul_left (σ.coordinateDilation r g)
    (σ.coordinateDilation r x)).comp x (σ.coordinateDilation r).hasFDerivAt
  have h2' := (σ.coordinateDilation r).hasFDerivAt.comp x (σ.hasFDerivAt_coordinateMul_left g x)
  have hfun : ((fun y => σ.coordinateMul (σ.coordinateDilation r g) y) ∘
      ⇑(σ.coordinateDilation r)) = ⇑(σ.coordinateDilation r) ∘ fun y => σ.coordinateMul g y :=
    funext fun y => σ.coordinateMul_coordinateDilation r g y
  rw [hfun] at h1
  exact det_comp_eq (h1.unique h2') (σ.det_coordinateDilation_ne_zero hr) rfl

omit h2 in
theorem det_rightTranslationDeriv_dilation {r : ℝ} (hr : r ≠ 0) (g x : CoordinateSpace 𝔤) :
    (σ.rightTranslationDeriv (σ.coordinateDilation r x, σ.coordinateDilation r g)).det =
      (σ.rightTranslationDeriv (x, g)).det := by
  have h1 := (σ.hasFDerivAt_coordinateMul_right (σ.coordinateDilation r g)
    (σ.coordinateDilation r x)).comp x (σ.coordinateDilation r).hasFDerivAt
  have h2' := (σ.coordinateDilation r).hasFDerivAt.comp x (σ.hasFDerivAt_coordinateMul_right g x)
  have hfun : ((fun y => σ.coordinateMul y (σ.coordinateDilation r g)) ∘
      ⇑(σ.coordinateDilation r)) = ⇑(σ.coordinateDilation r) ∘ fun y => σ.coordinateMul y g :=
    funext fun y => σ.coordinateMul_coordinateDilation r y g
  rw [hfun] at h1
  exact det_comp_eq (h1.unique h2') (σ.det_coordinateDilation_ne_zero hr) rfl

omit h2 in
theorem det_eq_one_of_dilation {J : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 → ℝ} (hJ : Continuous J)
    (h0 : J (0, 0) = 1) (hdil : ∀ r : ℝ, r ≠ 0 → ∀ p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤,
      J (σ.coordinateDilation r p.1, σ.coordinateDilation r p.2) = J p)
    (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) : J p = 1 := by
  have ht : Tendsto (fun r : ℝ => (σ.coordinateDilation r p.1, σ.coordinateDilation r p.2))
      (𝓝[≠] 0) (𝓝 (0, 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((σ.tendsto_coordinateDilation_zero p.1).prodMk_nhds
      (σ.tendsto_coordinateDilation_zero p.2))
  have hlim := (hJ.tendsto (0, 0)).comp ht
  rw [h0] at hlim
  have hc : Tendsto (fun _ : ℝ => J p) (𝓝[≠] 0) (𝓝 1) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => hdil r hr p)
  exact tendsto_const_nhds_iff.1 hc

theorem det_leftTranslationDeriv (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) :
    (σ.leftTranslationDeriv p).det = 1 :=
  σ.det_eq_one_of_dilation σ.continuous_det_leftTranslationDeriv
    (by rw [σ.leftTranslationDeriv_zero h2]; simp [ContinuousLinearMap.det])
    (fun r hr q => σ.det_leftTranslationDeriv_dilation hr q.1 q.2) p

theorem det_rightTranslationDeriv (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) :
    (σ.rightTranslationDeriv p).det = 1 :=
  σ.det_eq_one_of_dilation σ.continuous_det_rightTranslationDeriv
    (by rw [σ.rightTranslationDeriv_zero h2]; simp [ContinuousLinearMap.det])
    (fun r hr q => σ.det_rightTranslationDeriv_dilation hr q.2 q.1) p

theorem volume_image_coordinateMul_left (g : CoordinateSpace 𝔤) {A : Set (CoordinateSpace 𝔤)}
    (hA : MeasurableSet A) : volume ((fun y => σ.coordinateMul g y) '' A) = volume A := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
    (fun x _ => (σ.hasFDerivAt_coordinateMul_left g x).hasFDerivWithinAt)
    (fun x _ y _ hxy => by
      have := congrArg (σ.coordinateMul (-g)) hxy
      simpa only [σ.coordinateMul_neg_cancel_left h2] using this)]
  simp only [σ.det_leftTranslationDeriv h2, abs_one, ENNReal.ofReal_one, lintegral_const,
    Measure.restrict_apply_univ, one_mul]

theorem volume_image_coordinateMul_right (g : CoordinateSpace 𝔤) {A : Set (CoordinateSpace 𝔤)}
    (hA : MeasurableSet A) : volume ((fun y => σ.coordinateMul y g) '' A) = volume A := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
    (fun x _ => (σ.hasFDerivAt_coordinateMul_right g x).hasFDerivWithinAt)
    (fun x _ y _ hxy => by
      have := congrArg (fun z => σ.coordinateMul z (-g)) hxy
      simpa only [σ.coordinateMul_neg_cancel_right h2] using this)]
  simp only [σ.det_rightTranslationDeriv h2, abs_one, ENNReal.ofReal_one, lintegral_const,
    Measure.restrict_apply_univ, one_mul]

theorem measurePreserving_coordinateMul_left (g : CoordinateSpace 𝔤) :
    MeasurePreserving (fun y => σ.coordinateMul g y) volume volume := by
  have hcont : Continuous fun y => σ.coordinateMul g y :=
    σ.continuous_coordinateMul_comp continuous_const continuous_id
  refine ⟨hcont.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hcont.measurable hA]
  have hpre : (fun y => σ.coordinateMul g y) ⁻¹' A = (fun y => σ.coordinateMul (-g) y) '' A := by
    ext y
    constructor
    · intro hy
      exact ⟨σ.coordinateMul g y, hy, σ.coordinateMul_neg_cancel_left h2 g y⟩
    · rintro ⟨a, ha, rfl⟩
      show σ.coordinateMul g (σ.coordinateMul (-g) a) ∈ A
      rwa [σ.coordinateMul_cancel_left h2]
  rw [hpre, σ.volume_image_coordinateMul_left h2 (-g) hA]

theorem measurePreserving_coordinateMul_right (g : CoordinateSpace 𝔤) :
    MeasurePreserving (fun y => σ.coordinateMul y g) volume volume := by
  have hcont : Continuous fun y => σ.coordinateMul y g :=
    σ.continuous_coordinateMul_comp continuous_id continuous_const
  refine ⟨hcont.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hcont.measurable hA]
  have hpre : (fun y => σ.coordinateMul y g) ⁻¹' A = (fun y => σ.coordinateMul y (-g)) '' A := by
    ext y
    constructor
    · intro hy
      exact ⟨σ.coordinateMul y g, hy, σ.coordinateMul_neg_cancel_right h2 g y⟩
    · rintro ⟨a, ha, rfl⟩
      show σ.coordinateMul (σ.coordinateMul a (-g)) g ∈ A
      rwa [σ.coordinateMul_cancel_right h2]
  rw [hpre, σ.volume_image_coordinateMul_right h2 (-g) hA]

end Stratification

end B0206.Base
