module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace B0206.Base

open MeasureTheory Set Filter Topology
open scoped ContDiff

class HomogeneousGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : outParam ℕ) where
  groupMul : E → E → E
  contDiff_groupMul : ContDiff ℝ (⊤ : WithTop ℕ∞) fun p : E × E => groupMul p.1 p.2
  groupMul_assoc : ∀ x y z, groupMul (groupMul x y) z = groupMul x (groupMul y z)
  groupMul_zero : ∀ x, groupMul x 0 = x
  zero_groupMul : ∀ x, groupMul 0 x = x
  groupMul_neg : ∀ x, groupMul x (-x) = 0
  horizontal : EuclideanSpace ℝ (Fin m) →L[ℝ] E
  horizontal_groupMul_horizontal : ∀ (v : EuclideanSpace ℝ (Fin m)) (s t : ℝ),
    groupMul (horizontal (s • v)) (horizontal (t • v)) = horizontal ((s + t) • v)
  measurePreserving_groupMul_left : ∀ g, MeasurePreserving (groupMul g)
  measurePreserving_groupMul_right : ∀ g, MeasurePreserving fun x => groupMul x g
  dilation : ℝ → E →L[ℝ] E
  dilation_groupMul : ∀ r x y, dilation r (groupMul x y) = groupMul (dilation r x) (dilation r y)
  dilation_dilation : ∀ r t x, dilation r (dilation t x) = dilation (r * t) x
  dilation_one : ∀ x, dilation 1 x = x
  dilation_horizontal : ∀ r v, dilation r (horizontal v) = horizontal (r • v)
  distance : E → E → ℝ
  continuous_distance : Continuous fun p : E × E => distance p.1 p.2
  distance_self : ∀ x, distance x x = 0
  distance_comm : ∀ x y, distance x y = distance y x
  distance_triangle : ∀ x y z, distance x z ≤ distance x y + distance y z
  distance_pos : ∀ x y, x ≠ y → 0 < distance x y
  distance_groupMul_left : ∀ p x y, distance (groupMul p x) (groupMul p y) = distance x y
  distance_dilation : ∀ r, 0 < r → ∀ x y,
    distance (dilation r x) (dilation r y) = r * distance x y
  isBounded_distance_le : Bornology.IsBounded {x | distance 0 x ≤ 1}
  distance_horizontal_le : ∀ v, distance 0 (horizontal v) ≤ ‖v‖
  exists_foldl_eq : ∀ g, ∃ l : List (EuclideanSpace ℝ (Fin m)),
    l.foldl (fun x v => groupMul x (horizontal v)) 0 = g

namespace HomogeneousGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [HomogeneousGroup E m]

theorem neg_groupMul (x : E) : groupMul (-x) x = 0 := by
  have h := groupMul_neg (-x)
  rwa [neg_neg] at h

theorem neg_groupMul_cancel (g y : E) : groupMul (-g) (groupMul g y) = y := by
  rw [← groupMul_assoc, neg_groupMul, zero_groupMul]

theorem groupMul_neg_cancel (g y : E) : groupMul g (groupMul (-g) y) = y := by
  rw [← groupMul_assoc, groupMul_neg, zero_groupMul]

theorem groupMul_groupMul_neg (g y : E) : groupMul (groupMul y g) (-g) = y := by
  rw [groupMul_assoc, groupMul_neg, groupMul_zero]

theorem groupMul_neg_groupMul (g y : E) : groupMul (groupMul y (-g)) g = y := by
  rw [groupMul_assoc, neg_groupMul, groupMul_zero]

theorem groupMul_left_cancel {g x y : E} (h : groupMul g x = groupMul g y) : x = y := by
  rw [← neg_groupMul_cancel g x, h, neg_groupMul_cancel]

theorem groupMul_right_cancel {g x y : E} (h : groupMul x g = groupMul y g) : x = y := by
  rw [← groupMul_groupMul_neg g x, h, groupMul_groupMul_neg]

theorem eq_neg_of_groupMul_eq_zero {x y : E} (h : groupMul x y = 0) : y = -x :=
  groupMul_left_cancel (h.trans (groupMul_neg x).symm)

theorem neg_groupMul_eq (x y : E) : -groupMul x y = groupMul (-y) (-x) := by
  refine (eq_neg_of_groupMul_eq_zero ?_).symm
  rw [groupMul_assoc, ← groupMul_assoc y, groupMul_neg, zero_groupMul, groupMul_neg]

theorem contDiff_groupMul_comp {n : WithTop ℕ∞} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f g : X → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => groupMul (f x) (g x) := by
  have h := ((contDiff_groupMul (E := E)).of_le le_top).comp (hf.prodMk hg)
  exact h

theorem continuous_groupMul : Continuous fun p : E × E => groupMul p.1 p.2 :=
  contDiff_groupMul.continuous

theorem continuous_groupMul_comp {X : Type*} [TopologicalSpace X] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => groupMul (f x) (g x) := by
  have h := continuous_groupMul.comp (hf.prodMk hg)
  exact h

theorem contDiff_groupMul_left {n : WithTop ℕ∞} (g : E) : ContDiff ℝ n (groupMul g) :=
  contDiff_groupMul_comp contDiff_const contDiff_id

theorem contDiff_groupMul_right {n : WithTop ℕ∞} (g : E) :
    ContDiff ℝ n fun x => groupMul x g :=
  contDiff_groupMul_comp contDiff_id contDiff_const

theorem continuous_groupMul_left (g : E) : Continuous (groupMul g) :=
  (contDiff_groupMul_left (n := 0) g).continuous

theorem continuous_groupMul_right (g : E) : Continuous fun x => groupMul x g :=
  (contDiff_groupMul_right (n := 0) g).continuous

noncomputable def leftTranslation (g : E) : E ≃ₜ E where
  toFun := groupMul g
  invFun := groupMul (-g)
  left_inv := neg_groupMul_cancel g
  right_inv := groupMul_neg_cancel g
  continuous_toFun := continuous_groupMul_left g
  continuous_invFun := continuous_groupMul_left (-g)

noncomputable def rightTranslation (g : E) : E ≃ₜ E where
  toFun x := groupMul x g
  invFun x := groupMul x (-g)
  left_inv := groupMul_groupMul_neg g
  right_inv := groupMul_neg_groupMul g
  continuous_toFun := continuous_groupMul_right g
  continuous_invFun := continuous_groupMul_right (-g)

theorem integral_groupMul_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E)
    (f : E → F) : ∫ x, f (groupMul g x) = ∫ x, f x :=
  (measurePreserving_groupMul_left g).integral_comp'
    (f := (leftTranslation g).toMeasurableEquiv) f

theorem integral_groupMul_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E)
    (f : E → F) : ∫ x, f (groupMul x g) = ∫ x, f x :=
  (measurePreserving_groupMul_right g).integral_comp'
    (f := (rightTranslation g).toMeasurableEquiv) f

theorem groupMul_horizontal_add (x : E) (v : EuclideanSpace ℝ (Fin m)) (s t : ℝ) :
    groupMul (groupMul x (horizontal (s • v))) (horizontal (t • v)) =
      groupMul x (horizontal ((s + t) • v)) := by
  rw [groupMul_assoc, horizontal_groupMul_horizontal]

theorem horizontal_zero_smul (v : EuclideanSpace ℝ (Fin m)) :
    (horizontal ((0 : ℝ) • v) : E) = 0 := by
  rw [zero_smul, map_zero]

theorem groupMul_horizontal_zero (x : E) (v : EuclideanSpace ℝ (Fin m)) :
    groupMul x (horizontal ((0 : ℝ) • v)) = x := by
  rw [horizontal_zero_smul, groupMul_zero]

theorem horizontal_neg_smul (t : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    (horizontal (-t • v) : E) = -horizontal (t • v) := by
  rw [neg_smul, map_neg]

theorem groupMul_horizontal_neg (x : E) (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    groupMul (groupMul x (horizontal (t • v))) (horizontal (-t • v)) = x := by
  rw [groupMul_horizontal_add, add_neg_cancel, groupMul_horizontal_zero]

theorem continuous_horizontalTranslation (v : EuclideanSpace ℝ (Fin m)) :
    Continuous fun p : E × ℝ => groupMul p.1 (horizontal (p.2 • v)) :=
  continuous_groupMul_comp continuous_fst
    (horizontal.continuous.comp (continuous_snd.smul continuous_const))

noncomputable def horizontalDirection (v : EuclideanSpace ℝ (Fin m)) (x : E) : E :=
  fderiv ℝ (fun p : E × E => groupMul p.1 p.2) (x, 0) (0, horizontal v)

theorem hasFDerivAt_groupMul (p : E × E) :
    HasFDerivAt (fun q : E × E => groupMul q.1 q.2)
      (fderiv ℝ (fun q : E × E => groupMul q.1 q.2) p) p :=
  ((contDiff_groupMul (E := E)).differentiable (by simp) p).hasFDerivAt

theorem hasDerivAt_groupMul_horizontal (y : E) (v : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun t : ℝ => groupMul y (horizontal (t • v))) (horizontalDirection v y) 0 := by
  have hl : HasFDerivAt (fun z => groupMul y z)
      ((fderiv ℝ (fun q : E × E => groupMul q.1 q.2) (y, 0)).comp
        (ContinuousLinearMap.inr ℝ E E)) (0 : E) :=
    (hasFDerivAt_groupMul (y, 0)).comp (0 : E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) y (0 : E))
  have h1 : HasDerivAt (fun t : ℝ => (horizontal (t • v) : E)) (horizontal v) 0 := by
    have h := ((horizontal : EuclideanSpace ℝ (Fin m) →L[ℝ] E).hasFDerivAt
      (x := (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const v)
    rw [one_smul] at h
    exact h
  have h := hl.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  exact h

theorem contDiff_horizontalDirection {n : WithTop ℕ∞} (v : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ n (horizontalDirection (E := E) v) := by
  have h1 := (contDiff_groupMul (E := E)).fderiv_right (m := n) le_top
  have h0 : ContDiff ℝ n fun x : E => (x, (0 : E)) := contDiff_id.prodMk contDiff_const
  exact (h1.comp h0).clm_apply contDiff_const

theorem continuous_horizontalDirection (v : EuclideanSpace ℝ (Fin m)) :
    Continuous (horizontalDirection (E := E) v) :=
  (contDiff_horizontalDirection (n := 0) v).continuous

theorem horizontalDirection_add (v w : EuclideanSpace ℝ (Fin m)) (x : E) :
    horizontalDirection (v + w) x = horizontalDirection v x + horizontalDirection w x := by
  simp only [horizontalDirection]
  rw [← map_add, Prod.mk_add_mk, add_zero, ← map_add horizontal]

theorem horizontalDirection_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) (x : E) :
    horizontalDirection (c • v) x = c • horizontalDirection v x := by
  simp only [horizontalDirection]
  rw [← map_smul, Prod.smul_mk, smul_zero, ← map_smul horizontal]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def leftInvariantField (v : EuclideanSpace ℝ (Fin m)) (φ : E → F) (x : E) : F :=
  fderiv ℝ φ x (horizontalDirection v x)

theorem hasDerivAt_horizontalLine {φ : E → F} (hφ : Differentiable ℝ φ) (x : E)
    (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s => φ (groupMul x (horizontal (s • v))))
      (leftInvariantField v φ (groupMul x (horizontal (t • v)))) t := by
  have hg : HasDerivAt (fun h : ℝ => φ (groupMul (groupMul x (horizontal (t • v)))
      (horizontal (h • v)))) (leftInvariantField v φ (groupMul x (horizontal (t • v))))
      (t - t) := by
    rw [sub_self]
    exact (hφ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_groupMul_horizontal _ v)
      (groupMul_horizontal_zero _ v).symm
  have hsh := hg.comp_sub_const t t
  refine hsh.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show φ (groupMul x (horizontal (s • v))) =
    φ (groupMul (groupMul x (horizontal (t • v))) (horizontal ((s - t) • v)))
  rw [groupMul_horizontal_add, add_sub_cancel]

theorem leftInvariantField_eq_deriv {φ : E → F} (hφ : Differentiable ℝ φ) (x : E)
    (v : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ => φ (groupMul x (horizontal (s • v)))) (leftInvariantField v φ x) 0 := by
  have h := hasDerivAt_horizontalLine hφ x v 0
  rwa [groupMul_horizontal_zero] at h

theorem leftInvariantField_comp_horizontal {φ : E → F} (hφ : Differentiable ℝ φ)
    (v : EuclideanSpace ℝ (Fin m)) (s : ℝ) (x : E) :
    leftInvariantField v (fun y => φ (groupMul y (horizontal (s • v)))) x =
      leftInvariantField v φ (groupMul x (horizontal (s • v))) := by
  have hd : Differentiable ℝ fun y => φ (groupMul y (horizontal (s • v))) :=
    hφ.comp ((contDiff_groupMul_right (n := 1) _).differentiable one_ne_zero)
  have h1 := leftInvariantField_eq_deriv hd x v
  have h2 := (hasDerivAt_horizontalLine hφ x v (0 + s)).comp_add_const 0 s
  simp only [groupMul_horizontal_add] at h1
  rw [zero_add] at h2
  exact h1.unique h2

theorem leftInvariantField_comp_horizontal_fun {φ : E → F} (hφ : Differentiable ℝ φ)
    (v : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    leftInvariantField v (fun y => φ (groupMul y (horizontal (s • v)))) =
      fun y => leftInvariantField v φ (groupMul y (horizontal (s • v))) :=
  funext (leftInvariantField_comp_horizontal hφ v s)

theorem leftInvariantField_comp_groupMul_left {φ : E → F} (hφ : Differentiable ℝ φ)
    (v : EuclideanSpace ℝ (Fin m)) (h x : E) :
    leftInvariantField v (fun y => φ (groupMul h y)) x = leftInvariantField v φ (groupMul h x) := by
  have hd : Differentiable ℝ fun y => φ (groupMul h y) :=
    hφ.comp ((contDiff_groupMul_left (n := 1) h).differentiable one_ne_zero)
  have h1 := leftInvariantField_eq_deriv hd x v
  have h2 := leftInvariantField_eq_deriv hφ (groupMul h x) v
  simp only [← groupMul_assoc] at h1
  exact h1.unique h2

theorem leftInvariantField_add_left (v w : EuclideanSpace ℝ (Fin m)) (φ : E → F) (x : E) :
    leftInvariantField (v + w) φ x = leftInvariantField v φ x + leftInvariantField w φ x := by
  rw [leftInvariantField, horizontalDirection_add, map_add]
  rfl

theorem leftInvariantField_smul_left (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) (φ : E → F)
    (x : E) : leftInvariantField (c • v) φ x = c • leftInvariantField v φ x := by
  rw [leftInvariantField, horizontalDirection_smul, map_smul]
  rfl

theorem leftInvariantField_add {φ ψ : E → F} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (v : EuclideanSpace ℝ (Fin m)) (x : E) :
    leftInvariantField v (φ + ψ) x = leftInvariantField v φ x + leftInvariantField v ψ x := by
  rw [leftInvariantField, fderiv_add (hφ x) (hψ x)]
  rfl

theorem leftInvariantField_sub {φ ψ : E → F} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (v : EuclideanSpace ℝ (Fin m)) (x : E) :
    leftInvariantField v (φ - ψ) x = leftInvariantField v φ x - leftInvariantField v ψ x := by
  rw [leftInvariantField, fderiv_sub (hφ x) (hψ x)]
  rfl

theorem leftInvariantField_smul (c : ℝ) {φ : E → F} (hφ : Differentiable ℝ φ)
    (v : EuclideanSpace ℝ (Fin m)) (x : E) :
    leftInvariantField v (c • φ) x = c • leftInvariantField v φ x := by
  rw [leftInvariantField, fderiv_const_smul (hφ x)]
  rfl

theorem leftInvariantField_const (c : F) (v : EuclideanSpace ℝ (Fin m)) (x : E) :
    leftInvariantField v (fun _ => c) x = 0 := by
  rw [leftInvariantField, fderiv_const_apply]
  rfl

theorem contDiff_leftInvariantField_of_le {φ : E → F} {k n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (hkn : k + 1 ≤ n) (v : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ k (leftInvariantField v φ) :=
  (hφ.fderiv_right hkn).clm_apply (contDiff_horizontalDirection v)

theorem contDiff_leftInvariantField {φ : E → F} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ (n + 1) φ) (v : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ n (leftInvariantField v φ) :=
  contDiff_leftInvariantField_of_le hφ le_rfl v

theorem contDiff_leftInvariantField_infty {φ : E → F} (hφ : ContDiff ℝ ∞ φ)
    (v : EuclideanSpace ℝ (Fin m)) : ContDiff ℝ ∞ (leftInvariantField v φ) :=
  (contDiff_infty_iff_fderiv.1 hφ).2.clm_apply (contDiff_horizontalDirection v)

theorem continuous_leftInvariantField {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (v : EuclideanSpace ℝ (Fin m)) : Continuous (leftInvariantField v φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_horizontalDirection v)

theorem support_leftInvariantField_subset (φ : E → F) (v : EuclideanSpace ℝ (Fin m)) :
    Function.support (leftInvariantField v φ) ⊆ tsupport φ := by
  intro x hx
  refine support_fderiv_subset ℝ fun h0 => hx ?_
  rw [leftInvariantField, h0]
  rfl

theorem hasCompactSupport_leftInvariantField {φ : E → F} (hφ : HasCompactSupport φ)
    (v : EuclideanSpace ℝ (Fin m)) : HasCompactSupport (leftInvariantField v φ) :=
  hφ.mono' (support_leftInvariantField_subset φ v)

theorem norm_horizontalLine_sub_le {φ : E → F} (hφ : Differentiable ℝ φ) {C : ℝ}
    {v : EuclideanSpace ℝ (Fin m)} (hC : ∀ x, ‖leftInvariantField v φ x‖ ≤ C) (x : E) (t : ℝ) :
    ‖φ (groupMul x (horizontal (t • v))) - φ x‖ ≤ C * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ (groupMul x (horizontal (s • v))))
    (fun s _ => (hasDerivAt_horizontalLine hφ x v s).hasDerivWithinAt)
    (fun s _ => hC _) convex_univ (mem_univ 0) (mem_univ t)
  rwa [groupMul_horizontal_zero, sub_zero, Real.norm_eq_abs] at h

theorem exists_bound_leftInvariantField {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin m)) :
    ∃ C, ∀ x, ‖leftInvariantField v φ x‖ ≤ C :=
  (continuous_leftInvariantField hφ v).bounded_above_of_compact_support
    (hasCompactSupport_leftInvariantField hφc v)

theorem contDiff_comp_groupMul_right {φ : E → F} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    (h : E) : ContDiff ℝ n fun y => φ (groupMul y h) :=
  hφ.comp (contDiff_groupMul_right h)

omit [NormedSpace ℝ F] in
theorem hasCompactSupport_comp_groupMul_right {φ : E → F} (hφ : HasCompactSupport φ) (h : E) :
    HasCompactSupport fun y => φ (groupMul y h) := by
  refine HasCompactSupport.intro (hφ.isCompact.image (continuous_groupMul_right (-h)))
    fun y hy => ?_
  by_contra h0
  exact hy ⟨groupMul y h, subset_tsupport φ h0, groupMul_groupMul_neg h y⟩

theorem contDiff_comp_groupMul_left {φ : E → F} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    (h : E) : ContDiff ℝ n fun y => φ (groupMul h y) :=
  hφ.comp (contDiff_groupMul_left h)

omit [NormedSpace ℝ F] in
theorem hasCompactSupport_comp_groupMul_left {φ : E → F} (hφ : HasCompactSupport φ) (h : E) :
    HasCompactSupport fun y => φ (groupMul h y) := by
  refine HasCompactSupport.intro (hφ.isCompact.image (continuous_groupMul_left (-h)))
    fun y hy => ?_
  by_contra h0
  exact hy ⟨groupMul h y, subset_tsupport φ h0, neg_groupMul_cancel h y⟩

end HomogeneousGroup

end B0206.Base
