module

public import B0206.Forest.Tree
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace B0206.Forest

open B0206.Base Set
open scoped ContDiff

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {σ : Stratification 𝔤}

omit [FiniteDimensional ℝ 𝔤] in
theorem sum_mul_le_norm_mul (v g : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    |∑ i, v i * g i| ≤ ‖v‖ * ‖g‖ := by
  have h := abs_real_inner_le_norm v g
  rw [PiLp.inner_apply] at h
  simpa [Real.inner_apply, mul_comm] using h

omit [FiniteDimensional ℝ 𝔤] in
theorem eq_sum_single (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

section Lipschitz

variable (σ) (h2 : 2 ≤ σ.step)
include h2

theorem hasDerivAt_shift {U : CoordinateSpace 𝔤 → ℝ}
    {G : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank)}
    (hU : ∀ x (v : EuclideanSpace ℝ (Fin σ.horizontalRank)), HasDerivAt
      (fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v)))) (∑ i, v i * G x i) 0)
    (x : CoordinateSpace 𝔤) (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v))))
      (∑ i, v i * G (σ.coordinateMul x (σ.coordinateHorizontal (t₀ • v))) i) t₀ := by
  set x₀ := σ.coordinateMul x (σ.coordinateHorizontal (t₀ • v))
  have h := hU x₀ v
  rw [← sub_self t₀] at h
  have h' := h.comp_sub_const t₀ t₀
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [x₀]
  rw [σ.coordinateMul_assoc, σ.coordinateMul_coordinateHorizontal_smul h2, add_sub_cancel]

theorem abs_sub_le_of_segment {U : CoordinateSpace 𝔤 → ℝ}
    {G : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank)} {B : ℝ}
    (hU : ∀ x (v : EuclideanSpace ℝ (Fin σ.horizontalRank)), HasDerivAt
      (fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v)))) (∑ i, v i * G x i) 0)
    (hG : ∀ y, ‖G y‖ ≤ B) (x : CoordinateSpace 𝔤) (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    |U (σ.coordinateMul x (σ.coordinateHorizontal v)) - U x| ≤ B * ‖v‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v))))
    (f' := fun t => ∑ i, v i * G (σ.coordinateMul x (σ.coordinateHorizontal (t • v))) i)
    (C := B * ‖v‖)
    (fun t _ => (hasDerivAt_shift σ h2 hU x v t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, mul_comm B]
      exact (sum_mul_le_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)))
  simpa [σ.coordinateMul_zero_right h2, Real.norm_eq_abs] using h

theorem abs_sub_le_of_polygon {U : CoordinateSpace 𝔤 → ℝ}
    {G : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank)} {B : ℝ}
    (hU : ∀ x (v : EuclideanSpace ℝ (Fin σ.horizontalRank)), HasDerivAt
      (fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v)))) (∑ i, v i * G x i) 0)
    (hG : ∀ y, ‖G y‖ ≤ B) :
    ∀ (l : List (EuclideanSpace ℝ (Fin σ.horizontalRank))) (x : CoordinateSpace 𝔤),
      |U (l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) x) - U x| ≤
        B * (l.map fun v => ‖v‖).sum
  | [], x => by simp
  | v :: l, x => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons, mul_add]
    have h1 := abs_sub_le_of_polygon hU hG l (σ.coordinateMul x (σ.coordinateHorizontal v))
    have h3 := abs_sub_le_of_segment σ h2 hU hG x v
    calc _ ≤ |U (l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v))
            (σ.coordinateMul x (σ.coordinateHorizontal v))) -
            U (σ.coordinateMul x (σ.coordinateHorizontal v))| +
          |U (σ.coordinateMul x (σ.coordinateHorizontal v)) - U x| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

theorem abs_sub_le_mul_coordinateDist {U : CoordinateSpace 𝔤 → ℝ}
    {G : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank)} {B : ℝ}
    (hU : ∀ x (v : EuclideanSpace ℝ (Fin σ.horizontalRank)), HasDerivAt
      (fun t : ℝ => U (σ.coordinateMul x (σ.coordinateHorizontal (t • v)))) (∑ i, v i * G x i) 0)
    (hG : ∀ y, ‖G y‖ ≤ B) (x y : CoordinateSpace 𝔤) :
    |U x - U y| ≤ B * σ.coordinateDist x y := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hG x)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨w, hw, hwl⟩ := σ.exists_polygonLength_lt h2 (x := (coordinateEquiv 𝔤).symm x)
    (y := (coordinateEquiv 𝔤).symm y) (show 0 < ε / (B + 1) by positivity)
  set l := w.map σ.horizontalEquiv.symm
  have hend : l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) x = y := by
    rw [σ.foldl_coordinateMul_coordinateHorizontal]
    have e : (l.map fun v => (σ.horizontalEquiv v : 𝔤)) = w.map Subtype.val := by
      simp [l, List.map_map, Function.comp_def]
    rw [e, hw, LinearEquiv.apply_symm_apply]
  have hlen : (l.map fun v => ‖v‖).sum = σ.polygonLength w := by
    simp only [l, Stratification.polygonLength, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    rw [← σ.sqrt_inner_horizontalEquiv, LinearEquiv.apply_symm_apply]
  have h := abs_sub_le_of_polygon σ h2 hU hG l x
  rw [hend, hlen, abs_sub_comm] at h
  have hd : σ.polygonLength w < σ.coordinateDist x y + ε / (B + 1) := hwl
  calc |U x - U y| ≤ B * σ.polygonLength w := h
    _ ≤ B * (σ.coordinateDist x y + ε / (B + 1)) := mul_le_mul_of_nonneg_left hd.le hB
    _ = B * σ.coordinateDist x y + ε * (B / (B + 1)) := by ring
    _ < B * σ.coordinateDist x y + ε := by
        have : B / (B + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        nlinarith

end Lipschitz

noncomputable def bumpFunction (P : TaylorData σ) (c : CoordinateSpace 𝔤) (k : ℤ)
    (x : CoordinateSpace 𝔤) : ℝ :=
  scale k * P.psi (displacement σ k c x)

noncomputable def bumpGradient (P : TaylorData σ) (c : CoordinateSpace 𝔤) (k : ℤ)
    (x : CoordinateSpace 𝔤) : EuclideanSpace ℝ (Fin σ.horizontalRank) :=
  P.g0 (displacement σ k c x)

section Bump

variable {P : TaylorData σ} (hP : Auxiliary.TaylorEstimates P) (h2 : 2 ≤ σ.step)
include hP h2

omit hP in
theorem displacement_coordinateMul_smul (c : CoordinateSpace 𝔤) (k : ℤ) (x : CoordinateSpace 𝔤)
    (i : Fin σ.horizontalRank) (t : ℝ) :
    displacement σ k c (σ.coordinateMul x (t • horizontalVector σ i)) =
      σ.coordinateMul (displacement σ k c x) (((100 : ℝ) ^ k * t) • horizontalVector σ i) := by
  rw [displacement, displacement, ← σ.coordinateMul_assoc, ← σ.coordinateMul_coordinateDilation,
    horizontalVector, ← map_smul, σ.coordinateDilation_coordinateHorizontal h2, smul_smul,
    map_smul]

omit hP h2 in
theorem contDiff_displacement (c : CoordinateSpace 𝔤) (k : ℤ) :
    ContDiff ℝ ∞ (displacement σ k c) := by
  have h1 : ContDiff ℝ ∞ fun x : CoordinateSpace 𝔤 => σ.coordinateMul (-c) x := by
    have h := (σ.contDiff_coordinateMul (n := ∞)).comp
      ((contDiff_const (c := -c)).prodMk (contDiff_id (𝕜 := ℝ) (E := CoordinateSpace 𝔤)))
    exact h
  have h := (σ.coordinateDilation ((100 : ℝ) ^ k)).contDiff.comp h1
  exact h

theorem hasDerivAt_bumpFunction_horizontalVector (c : CoordinateSpace 𝔤) (k : ℤ)
    (x : CoordinateSpace 𝔤) (i : Fin σ.horizontalRank) :
    HasDerivAt (fun t : ℝ => bumpFunction P c k (σ.coordinateMul x (t • horizontalVector σ i)))
      (bumpGradient P c k x i) 0 := by
  have hψ := hasDerivAt_psi hP (displacement σ k c x) i
  have hlin : HasDerivAt (fun t : ℝ => (100 : ℝ) ^ k * t) ((100 : ℝ) ^ k * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul _
  have hc := (HasDerivAt.comp_of_eq (0 : ℝ) hψ hlin (by simp)).const_mul (scale k)
  have e : scale k * (P.g0 (displacement σ k c x) i * ((100 : ℝ) ^ k * 1)) =
      bumpGradient P c k x i := by
    rw [mul_one, mul_comm (P.g0 _ i), ← mul_assoc, mul_comm (scale k), zpow_mul_scale, one_mul,
      bumpGradient]
  rw [e] at hc
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [bumpFunction, Function.comp_apply, displacement_coordinateMul_smul h2]

theorem hasDerivAt_bumpFunction (c : CoordinateSpace 𝔤) (k : ℤ) (x : CoordinateSpace 𝔤)
    (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    HasDerivAt
      (fun t : ℝ => bumpFunction P c k (σ.coordinateMul x (σ.coordinateHorizontal (t • v))))
      (∑ i, v i * bumpGradient P c k x i) 0 := by
  set φ : CoordinateSpace 𝔤 → ℝ := fun w => bumpFunction P c k (σ.coordinateMul x w)
  have hφ : Differentiable ℝ φ := by
    have h1 : ContDiff ℝ ∞ φ := by
      have hm : ContDiff ℝ ∞ fun w : CoordinateSpace 𝔤 => σ.coordinateMul x w := by
        have h := (σ.contDiff_coordinateMul (n := ∞)).comp
          ((contDiff_const (c := x)).prodMk (contDiff_id (𝕜 := ℝ) (E := CoordinateSpace 𝔤)))
        exact h
      have h := (contDiff_const (c := scale k)).mul
        ((contDiff_psi hP).comp ((contDiff_displacement (σ := σ) c k).comp hm))
      exact h
    exact h1.differentiable (by simp)
  set L := fderiv ℝ φ 0
  have hdir : ∀ w : CoordinateSpace 𝔤, HasDerivAt (fun t : ℝ => φ (t • w)) (L w) 0 := by
    intro w
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hφ 0).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
    rw [one_smul] at h
    exact h
  have hbasis : ∀ i, L (horizontalVector σ i) = bumpGradient P c k x i := fun i =>
    (hdir (horizontalVector σ i)).unique (hasDerivAt_bumpFunction_horizontalVector hP h2 c k x i)
  have hv : σ.coordinateHorizontal v = ∑ i, v i • horizontalVector σ i := by
    conv_lhs => rw [eq_sum_single v]
    simp [horizontalVector, map_sum, map_smul]
  have h := hdir (σ.coordinateHorizontal v)
  rw [hv, map_sum] at h
  simp only [map_smul, hbasis, smul_eq_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [φ, map_smul, hv]

end Bump

end B0206.Forest
