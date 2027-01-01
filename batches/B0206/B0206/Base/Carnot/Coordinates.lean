module

public import B0206.Base.Lie.CarnotDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0206.Base

open Filter Topology Finset

abbrev CoordinateSpace (𝔤 : Type*) [AddCommGroup 𝔤] [Module ℝ 𝔤] : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔤))

noncomputable def coordinateEquiv (𝔤 : Type*) [AddCommGroup 𝔤] [Module ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] : 𝔤 ≃ₗ[ℝ] CoordinateSpace 𝔤 :=
  (Module.finBasis ℝ 𝔤).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ 𝔤)) ℝ).symm.toLinearEquiv

section Bracket

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

noncomputable def coordinateBracket :
    CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun x y => coordinateEquiv 𝔤
      ⁅(coordinateEquiv 𝔤).symm x, (coordinateEquiv 𝔤).symm y⁆)
      (fun x y z => by simp [add_lie]) (fun c x y => by simp [smul_lie])
      (fun x y z => by simp [lie_add]) (fun c x y => by simp [lie_smul]))

variable {𝔤}

theorem coordinateBracket_apply (x y : CoordinateSpace 𝔤) :
    coordinateBracket 𝔤 x y =
      coordinateEquiv 𝔤 ⁅(coordinateEquiv 𝔤).symm x, (coordinateEquiv 𝔤).symm y⁆ := rfl

theorem coordinateEquiv_lie (a b : 𝔤) :
    coordinateEquiv 𝔤 ⁅a, b⁆ = coordinateBracket 𝔤 (coordinateEquiv 𝔤 a) (coordinateEquiv 𝔤 b) := by
  simp [coordinateBracket_apply]

theorem contDiff_rightNormedBracket_cond {n : WithTop ℕ∞} :
    ∀ l : List Bool, ContDiff ℝ n (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
      coordinateEquiv 𝔤 (rightNormedBracket
        (l.map fun c => cond c ((coordinateEquiv 𝔤).symm p.1) ((coordinateEquiv 𝔤).symm p.2))))
  | [] => by simpa [rightNormedBracket] using contDiff_const
  | [c] => by
    cases c
    · simpa [rightNormedBracket] using contDiff_snd
    · simpa [rightNormedBracket] using contDiff_fst
  | c :: d :: l => by
    have ih := contDiff_rightNormedBracket_cond (n := n) (d :: l)
    have hc : ContDiff ℝ n (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
        coordinateEquiv 𝔤 (cond c ((coordinateEquiv 𝔤).symm p.1)
          ((coordinateEquiv 𝔤).symm p.2))) := by
      cases c
      · simpa using contDiff_snd
      · simpa using contDiff_fst
    have e : (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
        coordinateEquiv 𝔤 (rightNormedBracket ((c :: d :: l).map fun c =>
          cond c ((coordinateEquiv 𝔤).symm p.1) ((coordinateEquiv 𝔤).symm p.2)))) =
        fun p => coordinateBracket 𝔤
          (coordinateEquiv 𝔤 (cond c ((coordinateEquiv 𝔤).symm p.1)
            ((coordinateEquiv 𝔤).symm p.2)))
          (coordinateEquiv 𝔤 (rightNormedBracket ((d :: l).map fun c =>
            cond c ((coordinateEquiv 𝔤).symm p.1) ((coordinateEquiv 𝔤).symm p.2)))) := by
      funext p
      rw [← coordinateEquiv_lie]
      rfl
    rw [e]
    exact ((coordinateBracket 𝔤).contDiff.comp hc).clm_apply ih

end Bracket

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def coordinateMul (x y : CoordinateSpace 𝔤) : CoordinateSpace 𝔤 :=
  coordinateEquiv 𝔤 (bchProduct σ.step ((coordinateEquiv 𝔤).symm x) ((coordinateEquiv 𝔤).symm y))

noncomputable def coordinateDilation (r : ℝ) : CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 :=
  LinearMap.toContinuousLinearMap ((coordinateEquiv 𝔤).toLinearMap ∘ₗ σ.dilation r ∘ₗ
    (coordinateEquiv 𝔤).symm.toLinearMap)

noncomputable def coordinateDist (x y : CoordinateSpace 𝔤) : ℝ :=
  carnotCaratheodoryDist σ ((coordinateEquiv 𝔤).symm x) ((coordinateEquiv 𝔤).symm y)

theorem coordinateDilation_apply (r : ℝ) (x : CoordinateSpace 𝔤) :
    σ.coordinateDilation r x =
      coordinateEquiv 𝔤 (σ.dilation r ((coordinateEquiv 𝔤).symm x)) := rfl

theorem coordinateMul_eq_sum (x y : CoordinateSpace 𝔤) : σ.coordinateMul x y =
    ∑ n ∈ range σ.step, ∑ e : Fin (n + 1) → Fin (σ.step + 1) × Fin (σ.step + 1),
      if (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ σ.step then
        ((-1 : ℝ) ^ n / (((n : ℝ) + 1) * ((∑ i, (((e i).1 : ℕ) + (e i).2) : ℕ) : ℝ) *
          ((∏ i, (((e i).1 : ℕ).factorial * ((e i).2 : ℕ).factorial) : ℕ) : ℝ))) •
          coordinateEquiv 𝔤 (rightNormedBracket ((dynkinWord true false e).map fun c =>
            cond c ((coordinateEquiv 𝔤).symm x) ((coordinateEquiv 𝔤).symm y)))
      else 0 := by
  simp only [coordinateMul, bchProduct, map_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun e _ => ?_
  split_ifs
  · simp only [map_smul, ← dynkinWord_map, Bool.cond_true, Bool.cond_false]
  · exact map_zero _

theorem contDiff_coordinateMul {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul p.1 p.2) := by
  simp only [coordinateMul_eq_sum]
  refine ContDiff.sum fun m _ => ContDiff.sum fun e _ => ?_
  by_cases hc : (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ σ.step
  · simp only [ite_eq_left hc]
    exact (contDiff_rightNormedBracket_cond (𝔤 := 𝔤) _).const_smul (R := ℝ) _
  · simp only [ite_eq_right hc]
    exact contDiff_const

theorem continuous_coordinateMul :
    Continuous (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateMul p.1 p.2) :=
  (σ.contDiff_coordinateMul (n := 0)).continuous

theorem continuous_coordinateDilation_apply (x : CoordinateSpace 𝔤) :
    Continuous fun r : ℝ => σ.coordinateDilation r x := by
  simp only [coordinateDilation_apply]
  refine Submodule.iSup_induction (motive := fun y => Continuous fun r : ℝ =>
    coordinateEquiv 𝔤 (σ.dilation r y)) _ (σ.mem_iSup_layer ((coordinateEquiv 𝔤).symm x))
    (fun j a ha => ?_) (by simpa using continuous_const) (fun a b ha hb => ?_)
  · have h : ∀ r : ℝ, σ.dilation r a = r ^ ((j : ℕ) + 1) • a := fun r => σ.dilation_of_mem r ha
    simp only [h, map_smul]
    exact (continuous_pow _).smul continuous_const
  · simp only [map_add]
    exact ha.add hb

omit [FiniteDimensional ℝ 𝔤] in
theorem dilation_zero (x : 𝔤) : σ.dilation 0 x = 0 := by
  refine Submodule.iSup_induction (motive := fun y => σ.dilation 0 y = 0) _
    (σ.mem_iSup_layer x) (fun j a ha => ?_) (map_zero _) (fun a b ha hb => by
      rw [map_add, ha, hb, add_zero])
  rw [σ.dilation_of_mem 0 ha, zero_pow (by omega), zero_smul]

theorem tendsto_coordinateDilation_zero (x : CoordinateSpace 𝔤) :
    Tendsto (fun r : ℝ => σ.coordinateDilation r x) (𝓝 0) (𝓝 0) := by
  have h := (σ.continuous_coordinateDilation_apply x).tendsto 0
  rwa [coordinateDilation_apply, σ.dilation_zero, map_zero] at h

end Stratification

end B0206.Base
