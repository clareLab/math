module

public import B0206.Polynomial.Transfer
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import B0206.Base.Homogeneous.Ball
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset Filter Topology Metric
open scoped ContDiff

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable (h2 : 2 ≤ σ.step)

include h2 in
theorem isCompact_coordinateDist_le {R : ℝ} (hR : 0 < R) :
    IsCompact {x : CoordinateSpace 𝔤 | σ.coordinateDist 0 x ≤ R} := by
  let := σ.homogeneousGroup h2
  exact HomogeneousGroup.isCompact_homogeneousBall (E := CoordinateSpace 𝔤) hR

include h2 in
theorem exists_norm_lt_coordinateDist_lt_one :
    ∃ r : ℝ, 0 < r ∧ ∀ x : CoordinateSpace 𝔤, ‖x‖ < r → σ.coordinateDist 0 x < 1 := by
  have h := σ.tendsto_coordinateDist_zero h2
  rw [Metric.tendsto_nhds_nhds] at h
  obtain ⟨r, hr, hx⟩ := h 1 one_pos
  refine ⟨r, hr, fun x hxr => ?_⟩
  have := hx (x := x) (by rwa [dist_zero_right])
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

noncomputable def bumpRadius : ℝ := Classical.choose (exists_norm_lt_coordinateDist_lt_one σ h2)

theorem bumpRadius_pos : 0 < bumpRadius σ h2 :=
  (Classical.choose_spec (exists_norm_lt_coordinateDist_lt_one σ h2)).1

theorem coordinateDist_lt_one_of_norm_lt {x : CoordinateSpace 𝔤} (hx : ‖x‖ < bumpRadius σ h2) :
    σ.coordinateDist 0 x < 1 :=
  (Classical.choose_spec (exists_norm_lt_coordinateDist_lt_one σ h2)).2 x hx

noncomputable def bump : ContDiffBump (0 : CoordinateSpace 𝔤) where
  rIn := bumpRadius σ h2 / 4
  rOut := bumpRadius σ h2 / 2
  rIn_pos := by have := bumpRadius_pos σ h2; positivity
  rIn_lt_rOut := by have := bumpRadius_pos σ h2; linarith

theorem contDiff_bump : ContDiff ℝ ∞ (bump σ h2 : CoordinateSpace 𝔤 → ℝ) :=
  (bump σ h2).contDiff

theorem bump_zero : (bump σ h2 : CoordinateSpace 𝔤 → ℝ) 0 = 1 :=
  (bump σ h2).one_of_mem_closedBall (mem_closedBall_self (by
    have := bumpRadius_pos σ h2
    change (0 : ℝ) ≤ bumpRadius σ h2 / 4
    positivity))

theorem bump_eventuallyEq_zero {x : CoordinateSpace 𝔤} (hx : bumpRadius σ h2 / 2 < ‖x‖) :
    (bump σ h2 : CoordinateSpace 𝔤 → ℝ) =ᶠ[𝓝 x] 0 := by
  rw [← notMem_tsupport_iff_eventuallyEq, ContDiffBump.tsupport_eq, mem_closedBall,
    dist_zero_right, not_le]
  exact hx

theorem bumpRadius_le_norm {x : CoordinateSpace 𝔤} (hx : 1 ≤ σ.coordinateDist 0 x) :
    bumpRadius σ h2 ≤ ‖x‖ := by
  by_contra h
  exact absurd (coordinateDist_lt_one_of_norm_lt σ h2 (not_le.1 h)) (not_lt.2 hx)

theorem bump_eventuallyEq_zero_of_le {x : CoordinateSpace 𝔤} (hx : 1 ≤ σ.coordinateDist 0 x) :
    (bump σ h2 : CoordinateSpace 𝔤 → ℝ) =ᶠ[𝓝 x] 0 := by
  have h1 := bumpRadius_le_norm σ h2 hx
  have h0 := bumpRadius_pos σ h2
  exact bump_eventuallyEq_zero σ h2 (by linarith)

omit h2 in
theorem contDiff_coordinateMul_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → CoordinateSpace 𝔤} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => σ.coordinateMul (f x) (g x)) := by
  have h3 := (σ.contDiff_coordinateMul (n := ∞)).comp (hf.prodMk hg)
  simp only [Function.comp_def] at h3
  exact h3

variable {n : ℕ} (e : Fin n → CoordinateSpace 𝔤)

noncomputable def horizontalGradient (x : CoordinateSpace 𝔤) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => deriv (fun t : ℝ =>
    (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i))) 0

theorem horizontalGradient_apply (x : CoordinateSpace 𝔤) (i : Fin n) :
    horizontalGradient σ h2 e x i = deriv (fun t : ℝ =>
      (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i))) 0 := rfl

theorem contDiff_bump_line (i : Fin n) :
    ContDiff ℝ ∞ (Function.uncurry fun (x : CoordinateSpace 𝔤) (t : ℝ) =>
      (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i))) :=
  (contDiff_bump σ h2).comp (contDiff_coordinateMul_comp σ contDiff_fst
    (contDiff_snd.smul contDiff_const))

theorem contDiff_bump_line_right (x : CoordinateSpace 𝔤) (i : Fin n) :
    ContDiff ℝ ∞ (fun t : ℝ =>
      (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i))) :=
  (contDiff_bump σ h2).comp (contDiff_coordinateMul_comp σ contDiff_const
    (contDiff_id.smul contDiff_const))

theorem hasDerivAt_bump_line (x : CoordinateSpace 𝔤) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i)))
      (horizontalGradient σ h2 e x i) 0 := by
  rw [horizontalGradient_apply]
  exact ((contDiff_bump_line_right σ h2 e x i).differentiable (by simp)).differentiableAt.hasDerivAt

theorem contDiff_horizontalGradient : ContDiff ℝ ∞ (horizontalGradient σ h2 e) := by
  rw [contDiff_euclidean]
  intro i
  have h := (contDiff_bump_line σ h2 e i).fderiv (g := fun _ => (0 : ℝ)) contDiff_const
    (n := ∞) (m := ∞) (by simp)
  have h' := h.clm_apply (contDiff_const (c := (1 : ℝ)))
  exact h'

theorem horizontalGradient_eq_zero {x : CoordinateSpace 𝔤} (hx : bumpRadius σ h2 / 2 < ‖x‖) :
    horizontalGradient σ h2 e x = 0 := by
  have hz : ∀ i, deriv (fun t : ℝ =>
      (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i))) 0 = 0 := by
    intro i
    have hc : Continuous (fun t : ℝ => σ.coordinateMul x (t • e i)) :=
      (contDiff_coordinateMul_comp σ contDiff_const (contDiff_id.smul contDiff_const)).continuous
    have ht := hc.tendsto 0
    simp only [zero_smul, σ.coordinateMul_zero_right h2] at ht
    have hev : (fun t : ℝ => (bump σ h2 : CoordinateSpace 𝔤 → ℝ) (σ.coordinateMul x (t • e i)))
        =ᶠ[𝓝 0] fun _ => 0 := ht.eventually (bump_eventuallyEq_zero σ h2 hx)
    rw [hev.deriv_eq]
    simp
  rw [horizontalGradient]
  simp only [hz]
  rfl

theorem horizontalGradient_eventuallyEq_zero {x : CoordinateSpace 𝔤}
    (hx : bumpRadius σ h2 / 2 < ‖x‖) : horizontalGradient σ h2 e =ᶠ[𝓝 x] 0 := by
  have hopen : IsOpen {y : CoordinateSpace 𝔤 | bumpRadius σ h2 / 2 < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact horizontalGradient_eq_zero σ h2 e hy

theorem hasCompactSupport_horizontalGradient :
    HasCompactSupport (horizontalGradient σ h2 e) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : CoordinateSpace 𝔤)
    (bumpRadius σ h2 / 2)) fun x hx => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact horizontalGradient_eq_zero σ h2 e hx

theorem horizontalGradient_eventuallyEq_zero_of_le {x : CoordinateSpace 𝔤}
    (hx : 1 ≤ σ.coordinateDist 0 x) : horizontalGradient σ h2 e =ᶠ[𝓝 x] 0 := by
  have h1 := bumpRadius_le_norm σ h2 hx
  have h0 := bumpRadius_pos σ h2
  exact horizontalGradient_eventuallyEq_zero σ h2 e (by linarith)

end B0206.Polynomial
