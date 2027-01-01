module

public import B0206.Base.Carnot.SecondOrderExpansion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace B0206.Base

namespace Stratification

open Filter Topology

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def leftInvariantField (Z : CoordinateSpace 𝔤) (φ : CoordinateSpace 𝔤 → F)
    (x : CoordinateSpace 𝔤) : F :=
  fderiv ℝ φ x (σ.leftTranslationDeriv (x, 0) Z)

theorem leftTranslationDeriv_apply (p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤)
    (Z : CoordinateSpace 𝔤) : σ.leftTranslationDeriv p Z =
      fderiv ℝ (fun q : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul q.1 q.2) p
        (0, Z) := rfl

theorem contDiff_leftTranslationDeriv_apply {n : WithTop ℕ∞} (Z : CoordinateSpace 𝔤) :
    ContDiff ℝ n fun x => σ.leftTranslationDeriv (x, 0) Z := by
  have h1 := (σ.contDiff_coordinateMul (n := n + 1)).fderiv_right le_rfl
  have h0 : ContDiff ℝ n fun x : CoordinateSpace 𝔤 => (x, (0 : CoordinateSpace 𝔤)) :=
    contDiff_id.prodMk contDiff_const
  have h2 := (h1.comp h0).clm_apply (contDiff_const (c := ((0 : CoordinateSpace 𝔤), Z)))
  exact h2

theorem contDiff_leftInvariantField {n : WithTop ℕ∞} {φ : CoordinateSpace 𝔤 → F}
    (hφ : ContDiff ℝ (n + 1) φ) (Z : CoordinateSpace 𝔤) :
    ContDiff ℝ n (σ.leftInvariantField Z φ) := by
  have h := (hφ.fderiv_right le_rfl).clm_apply (σ.contDiff_leftTranslationDeriv_apply Z)
  exact h

theorem leftInvariantField_sub {φ ψ : CoordinateSpace 𝔤 → F} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (Z : CoordinateSpace 𝔤) :
    σ.leftInvariantField Z (φ - ψ) = σ.leftInvariantField Z φ - σ.leftInvariantField Z ψ := by
  funext x
  simp only [leftInvariantField, Pi.sub_apply, fderiv_sub (hφ x) (hψ x)]
  rfl

theorem leftInvariantField_neg (φ : CoordinateSpace 𝔤 → F) (Z : CoordinateSpace 𝔤) :
    σ.leftInvariantField Z (-φ) = -σ.leftInvariantField Z φ := by
  funext x
  simp only [leftInvariantField, Pi.neg_apply, fderiv_neg, neg_apply]

theorem leftInvariantField_smul (c : ℝ) {φ : CoordinateSpace 𝔤 → F}
    (hφ : Differentiable ℝ φ) (Z : CoordinateSpace 𝔤) :
    σ.leftInvariantField Z (c • φ) = c • σ.leftInvariantField Z φ := by
  funext x
  simp only [leftInvariantField, Pi.smul_apply, fderiv_const_smul (hφ x),
    smul_apply]

theorem leftInvariantField_zero_left (φ : CoordinateSpace 𝔤 → F) :
    σ.leftInvariantField 0 φ = 0 := by
  funext x
  simp [leftInvariantField]

theorem support_leftInvariantField_subset (φ : CoordinateSpace 𝔤 → F) (Z : CoordinateSpace 𝔤) :
    Function.support (σ.leftInvariantField Z φ) ⊆ tsupport φ := by
  intro x hx
  by_contra h
  apply hx
  have hloc : φ =ᶠ[𝓝 x] fun _ => 0 := by
    rw [EventuallyEq, eventually_nhds_iff]
    exact ⟨(tsupport φ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
      (isClosed_tsupport φ).isOpen_compl, h⟩
  simp [leftInvariantField, hloc.fderiv_eq]

theorem hasCompactSupport_leftInvariantField {φ : CoordinateSpace 𝔤 → F}
    (hφ : HasCompactSupport φ) (Z : CoordinateSpace 𝔤) :
    HasCompactSupport (σ.leftInvariantField Z φ) :=
  hφ.mono' (σ.support_leftInvariantField_subset φ Z)

variable (h2 : 2 ≤ σ.step)
include h2

omit [FiniteDimensional ℝ 𝔤] in
theorem bchProduct_smul_add (x z : 𝔤) (a b : ℝ) :
    bchProduct σ.step (bchProduct σ.step x (a • z)) (b • z) =
      bchProduct σ.step x ((a + b) • z) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ σ.step by omega)
  rw [σ.bchProduct_assoc, hs, bchProduct_smul_smul]

omit h2 in
theorem coordinateMul_assoc (x y z : CoordinateSpace 𝔤) :
    σ.coordinateMul (σ.coordinateMul x y) z = σ.coordinateMul x (σ.coordinateMul y z) := by
  simp only [coordinateMul, LinearEquiv.symm_apply_apply, σ.bchProduct_assoc]

theorem coordinateMul_smul_add (x Z : CoordinateSpace 𝔤) (a b : ℝ) :
    σ.coordinateMul (σ.coordinateMul x (a • Z)) (b • Z) = σ.coordinateMul x ((a + b) • Z) := by
  simp only [coordinateMul, LinearEquiv.symm_apply_apply, map_smul]
  rw [σ.bchProduct_smul_add h2]

omit h2 in
theorem hasDerivAt_coordinateMul_smul (y Z : CoordinateSpace 𝔤) :
    HasDerivAt (fun t : ℝ => σ.coordinateMul y (t • Z)) (σ.leftTranslationDeriv (y, 0) Z) 0 := by
  have hf : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Z
  have h := (σ.hasFDerivAt_coordinateMul_left y 0).comp_hasDerivAt_of_eq 0 hf (by simp)
  exact h

theorem leftTranslationDeriv_comp_apply (x z W : CoordinateSpace 𝔤) :
    σ.leftTranslationDeriv (x, z) (σ.leftTranslationDeriv (z, 0) W) =
      σ.leftTranslationDeriv (σ.coordinateMul x z, 0) W := by
  have h1 := σ.hasDerivAt_coordinateMul_smul (σ.coordinateMul x z) W
  have h2' := (σ.hasFDerivAt_coordinateMul_left x z).comp_hasDerivAt_of_eq 0
    (σ.hasDerivAt_coordinateMul_smul z W) (by simp [σ.coordinateMul_zero_right h2])
  have hfun : ((fun y => σ.coordinateMul x y) ∘ fun t : ℝ => σ.coordinateMul z (t • W)) =
      fun t : ℝ => σ.coordinateMul (σ.coordinateMul x z) (t • W) :=
    funext fun t => (σ.coordinateMul_assoc x z (t • W)).symm
  rw [hfun] at h2'
  exact h2'.unique h1

theorem hasDerivAt_leftInvariantField {φ : CoordinateSpace 𝔤 → F} (hφ : Differentiable ℝ φ)
    (x Z : CoordinateSpace 𝔤) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => φ (σ.coordinateMul x (t • Z)))
      (σ.leftInvariantField Z φ (σ.coordinateMul x (t₀ • Z))) t₀ := by
  have hg : HasDerivAt (fun h : ℝ => φ (σ.coordinateMul (σ.coordinateMul x (t₀ • Z)) (h • Z)))
      (σ.leftInvariantField Z φ (σ.coordinateMul x (t₀ • Z))) (t₀ - t₀) := by
    rw [sub_self]
    have h := (hφ (σ.coordinateMul x (t₀ • Z))).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (σ.hasDerivAt_coordinateMul_smul (σ.coordinateMul x (t₀ • Z)) Z)
      (by simp [σ.coordinateMul_zero_right h2])
    exact h
  have hsh := hg.comp_sub_const t₀ t₀
  refine hsh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show φ (σ.coordinateMul x (t • Z)) =
    φ (σ.coordinateMul (σ.coordinateMul x (t₀ • Z)) ((t - t₀) • Z))
  rw [σ.coordinateMul_smul_add h2, add_sub_cancel]

theorem leftInvariantField_eq_deriv {φ : CoordinateSpace 𝔤 → F} (hφ : Differentiable ℝ φ)
    (x Z : CoordinateSpace 𝔤) :
    HasDerivAt (fun t : ℝ => φ (σ.coordinateMul x (t • Z))) (σ.leftInvariantField Z φ x) 0 := by
  have h := σ.hasDerivAt_leftInvariantField h2 hφ x Z 0
  rwa [zero_smul, σ.coordinateMul_zero_right h2] at h

omit h2 in
theorem coordinateBracket_swap (V W : CoordinateSpace 𝔤) :
    coordinateBracket 𝔤 W V = -coordinateBracket 𝔤 V W := by
  rw [coordinateBracket_apply, coordinateBracket_apply, ← lie_skew, map_neg]

theorem leftInvariantField_lie {φ : CoordinateSpace 𝔤 → F} (hφ : ContDiff ℝ 2 φ)
    (V W x : CoordinateSpace 𝔤) :
    σ.leftInvariantField V (σ.leftInvariantField W φ) x -
        σ.leftInvariantField W (σ.leftInvariantField V φ) x =
      σ.leftInvariantField (coordinateBracket 𝔤 V W) φ x := by
  set ψ : CoordinateSpace 𝔤 → F := fun z => φ (σ.coordinateMul x z) with hψdef
  have hmul : ContDiff ℝ 2 fun z => σ.coordinateMul x z := by
    have h0 : ContDiff ℝ 2 fun z : CoordinateSpace 𝔤 => (x, z) := contDiff_const.prodMk contDiff_id
    have h := (σ.contDiff_coordinateMul (n := 2)).comp h0
    exact h
  have hψ : ContDiff ℝ 2 ψ := hφ.comp hmul
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdψ : ∀ z, fderiv ℝ ψ z =
      (fderiv ℝ φ (σ.coordinateMul x z)).comp (σ.leftTranslationDeriv (x, z)) := fun z =>
    ((hφd _).hasFDerivAt.comp z (σ.hasFDerivAt_coordinateMul_left x z)).fderiv
  have hstep : ∀ U Y : CoordinateSpace 𝔤, ∀ s : ℝ,
      σ.leftInvariantField Y φ (σ.coordinateMul x (s • U)) =
        fderiv ℝ ψ (s • U) (σ.leftTranslationDeriv (s • U, 0) Y) := by
    intro U Y s
    rw [hdψ, ContinuousLinearMap.comp_apply, σ.leftTranslationDeriv_comp_apply h2]
    rfl
  have hfd : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : ∀ U Y : CoordinateSpace 𝔤,
      σ.leftInvariantField U (σ.leftInvariantField Y φ) x =
        fderiv ℝ (fderiv ℝ ψ) 0 U Y +
          fderiv ℝ ψ 0 ((1 / 2 : ℝ) • coordinateBracket 𝔤 U Y) := by
    intro U Y
    have hLY : Differentiable ℝ (σ.leftInvariantField Y φ) :=
      (σ.contDiff_leftInvariantField (n := 1) (hφ.of_le (by norm_num)) Y).differentiable
        (by norm_num)
    have h1 := σ.leftInvariantField_eq_deriv h2 hLY x U
    have hc : HasDerivAt (fun s : ℝ => fderiv ℝ ψ (s • U)) (fderiv ℝ (fderiv ℝ ψ) 0 U) 0 := by
      have hu : HasDerivAt (fun s : ℝ => s • U) U 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const U
      have h := (hfd 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)
      exact h
    have h3 := hc.clm_apply (σ.hasDerivAt_leftTranslationDeriv_smul h2 U Y)
    simp only [zero_smul, σ.leftTranslationDeriv_zero h2, ContinuousLinearMap.id_apply] at h3
    have h4 := h3.congr_of_eventuallyEq (Eventually.of_forall fun s => hstep U Y s)
    exact h1.unique h4
  have hsymm := (hψ.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp)
  rw [hsecond, hsecond, hsymm V W, coordinateBracket_swap V W, smul_neg, map_neg,
    add_sub_add_left_eq_sub, sub_neg_eq_add, ← map_add, ← add_smul]
  norm_num
  rw [hdψ, ContinuousLinearMap.comp_apply, σ.coordinateMul_zero_right h2]
  rfl

end Stratification

end B0206.Base
