module

public import B0206.Statements.Auxiliary

@[expose] public section

namespace B0206.Forest

open B0206.Base Filter Topology
open scoped ContDiff

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def scale (k : ℤ) : ℝ := (100 : ℝ) ^ (-k)

theorem scale_pos (k : ℤ) : 0 < scale k := zpow_pos (by norm_num) _

theorem zpow_mul_scale (k : ℤ) : (100 : ℝ) ^ k * scale k = 1 := by
  rw [scale, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]

theorem scale_add_one (k : ℤ) : scale (k + 1) = scale k / 100 := by
  rw [scale, scale, neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]

theorem scale_sub_one (k : ℤ) : scale (k - 1) = 100 * scale k := by
  have h := scale_add_one (k - 1)
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem scale_div_scale (j k : ℤ) : scale j / scale k = (100 : ℝ) ^ (k - j) := by
  rw [scale, scale, ← zpow_sub₀ (by norm_num)]
  ring_nf

theorem scale_le_scale {j k : ℤ} (h : k ≤ j) : scale j ≤ scale k :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem scale_le_one {j : ℤ} (h : 0 ≤ j) : scale j ≤ 1 := by
  simpa [scale] using scale_le_scale (k := 0) h

theorem coordinateDist_nonneg (x y : CoordinateSpace 𝔤) : 0 ≤ σ.coordinateDist x y :=
  σ.carnotCaratheodoryDist_nonneg _ _

theorem coordinateDist_self (x : CoordinateSpace 𝔤) : σ.coordinateDist x x = 0 :=
  σ.carnotCaratheodoryDist_self _

theorem coordinateDilation_dilation (r t : ℝ) (x : CoordinateSpace 𝔤) :
    σ.coordinateDilation r (σ.coordinateDilation t x) = σ.coordinateDilation (r * t) x := by
  rw [← σ.coordinateDilation_comp r t]
  rfl

theorem coordinateDilation_zero_right (r : ℝ) : σ.coordinateDilation r 0 = 0 := map_zero _

section Group

variable (h2 : 2 ≤ σ.step)
include h2

theorem coordinateDist_zero_neg_mul (x y : CoordinateSpace 𝔤) :
    σ.coordinateDist 0 (σ.coordinateMul (-x) y) = σ.coordinateDist x y := by
  rw [← σ.coordinateDist_coordinateMul_left h2 x, σ.coordinateMul_zero_right h2,
    σ.coordinateMul_cancel_left h2]

theorem coordinateMul_neg_mul_neg_mul (x y z : CoordinateSpace 𝔤) :
    σ.coordinateMul (σ.coordinateMul (-x) y) (σ.coordinateMul (-y) z) =
      σ.coordinateMul (-x) z := by
  rw [σ.coordinateMul_assoc, σ.coordinateMul_cancel_left h2]

theorem coordinateDist_zero_dilation {r : ℝ} (hr : 0 < r) (x : CoordinateSpace 𝔤) :
    σ.coordinateDist 0 (σ.coordinateDilation r x) = r * σ.coordinateDist 0 x := by
  have h := σ.coordinateDist_coordinateDilation h2 hr 0 x
  rwa [map_zero] at h

theorem coordinateDist_zero_dilation_neg_mul {r : ℝ} (hr : 0 < r) (x y : CoordinateSpace 𝔤) :
    σ.coordinateDist 0 (σ.coordinateDilation r (σ.coordinateMul (-x) y)) =
      r * σ.coordinateDist x y := by
  rw [coordinateDist_zero_dilation σ h2 hr, coordinateDist_zero_neg_mul σ h2]

theorem coordinateDist_zero_mul_le (x y : CoordinateSpace 𝔤) :
    σ.coordinateDist 0 (σ.coordinateMul x y) ≤ σ.coordinateDist 0 x + σ.coordinateDist 0 y := by
  calc σ.coordinateDist 0 (σ.coordinateMul x y)
      ≤ σ.coordinateDist 0 x + σ.coordinateDist x (σ.coordinateMul x y) :=
        σ.coordinateDist_triangle h2 _ _ _
    _ = σ.coordinateDist 0 x + σ.coordinateDist 0 y := by
        rw [← σ.coordinateDist_coordinateMul_left h2 x 0 y, σ.coordinateMul_zero_right h2]

theorem continuous_coordinateDist_left (x : CoordinateSpace 𝔤) :
    Continuous fun y => σ.coordinateDist x y := by
  have h := (σ.continuous_coordinateDist h2).comp
    ((continuous_const (y := x)).prodMk (continuous_id (X := CoordinateSpace 𝔤)))
  exact h

end Group

theorem continuous_coordinateMul_smul (x v : CoordinateSpace 𝔤) :
    Continuous fun t : ℝ => σ.coordinateMul x (t • v) :=
  σ.continuous_coordinateMul_comp continuous_const
    ((continuous_id (X := ℝ)).smul (continuous_const (y := v)))

section Package

variable {σ} {P : TaylorData σ} (hP : Auxiliary.TaylorEstimates P)
include hP

theorem norm_trans_le {h : CoordinateSpace 𝔤} {s : ℝ} (hh : σ.coordinateDist 0 h ≤ 100 / 99)
    (hs : 0 < s) (hs1 : s ≤ 1) : ‖P.trans h s‖ ≤ 2 :=
  hP.1 h s hh hs hs1

theorem trans_comp_trans (h₁ h₂ : CoordinateSpace 𝔤) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (P.trans h₁ s₁).comp (P.trans h₂ s₂) =
      P.trans (σ.coordinateMul h₂ (σ.coordinateDilation s₂ h₁)) (s₁ * s₂) :=
  hP.2.1 h₁ h₂ s₁ s₂ hs₁ hs₂

theorem trans_zero_one : P.trans 0 1 = ContinuousLinearMap.id ℝ _ :=
  hP.2.2.1

theorem rec_eq_zero {ζ : CoordinateSpace 𝔤} {τ : ℝ} (hζ : 1 ≤ σ.coordinateDist 0 ζ)
    (hτ : 0 < τ) : P.coefficients ζ τ = 0 :=
  hP.2.2.2.1 ζ τ hζ hτ

theorem norm_rec_one_le (ζ : CoordinateSpace 𝔤) : ‖P.coefficients ζ 1‖ ≤ P.CT :=
  hP.2.2.2.2.1 ζ

theorem norm_rec_sub_trans_le (ζ h : CoordinateSpace 𝔤) {τ : ℝ}
    (hh : σ.coordinateDist 0 h ≤ 100 / 99) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ‖P.coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) -
        P.trans h (1 / 100) (P.coefficients ζ τ)‖ ≤ P.CR * τ ^ (homDim σ + 1) :=
  (hP.2.2.2.2.2.1 ζ h τ hh hτ hτ1).1

theorem rec_eq_trans (ζ h : CoordinateSpace 𝔤) {τ : ℝ}
    (hh : σ.coordinateDist 0 h ≤ 100 / 99) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hζ : 3 ≤ σ.coordinateDist 0 ζ) :
    P.coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) =
      P.trans h (1 / 100) (P.coefficients ζ τ) :=
  (hP.2.2.2.2.2.1 ζ h τ hh hτ hτ1).2 hζ

theorem const_rec (ζ : CoordinateSpace 𝔤) {τ : ℝ} (hτ : 0 < τ) :
    P.const (P.coefficients ζ τ) = P.g0 ζ :=
  hP.2.2.2.2.2.2.1 ζ τ hτ

theorem norm_const_le (q : EuclideanSpace ℝ (Fin P.K)) : ‖P.const q‖ ≤ ‖q‖ :=
  hP.2.2.2.2.2.2.2.1 q

theorem contDiff_psi : ContDiff ℝ ∞ P.psi :=
  hP.2.2.2.2.2.2.2.2.1

theorem psi_zero : P.psi 0 = 1 :=
  hP.2.2.2.2.2.2.2.2.2.1

theorem psi_eventuallyEq_zero {x : CoordinateSpace 𝔤} (hx : 1 ≤ σ.coordinateDist 0 x) :
    P.psi =ᶠ[𝓝 x] 0 :=
  hP.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem continuous_g0 : Continuous P.g0 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.1

theorem hasDerivAt_psi (x : CoordinateSpace 𝔤) (i : Fin σ.horizontalRank) :
    HasDerivAt (fun t : ℝ => P.psi (σ.coordinateMul x (t • horizontalVector σ i))) (P.g0 x i) 0 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2 x i

theorem psi_eq_zero {x : CoordinateSpace 𝔤} (hx : 1 ≤ σ.coordinateDist 0 x) : P.psi x = 0 :=
  (psi_eventuallyEq_zero hP hx).eq_of_nhds

theorem g0_eq_zero (h2 : 2 ≤ σ.step) {x : CoordinateSpace 𝔤} (hx : 1 ≤ σ.coordinateDist 0 x) :
    P.g0 x = 0 := by
  ext i
  have h0 : σ.coordinateMul x ((0 : ℝ) • horizontalVector σ i) = x := by
    rw [zero_smul, σ.coordinateMul_zero_right h2]
  have hev : (fun t : ℝ => P.psi (σ.coordinateMul x (t • horizontalVector σ i))) =ᶠ[𝓝 0]
      fun _ => 0 := by
    have h := psi_eventuallyEq_zero hP hx
    rw [← h0] at h
    exact ((continuous_coordinateMul_smul σ x _).tendsto 0).eventually h
  have hd := (hasDerivAt_psi hP x i).congr_of_eventuallyEq hev.symm
  exact hd.unique (hasDerivAt_const 0 0)

end Package

end B0206.Forest
