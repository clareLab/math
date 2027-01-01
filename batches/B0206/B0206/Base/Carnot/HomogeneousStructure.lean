module

public import B0206.Base.Carnot.AdjointIdentity
public import B0206.Base.Carnot.DistanceContinuity
public import B0206.Base.Carnot.DistanceLowerBound
public import B0206.Base.Carnot.HaarMeasure
public import B0206.Base.Carnot.HorizontalBasis
public import B0206.Base.Homogeneous.Basic

@[expose] public section

namespace B0206.Base

namespace Stratification

open Filter Topology MeasureTheory
open scoped ContDiff

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def coordinateHorizontal :
    EuclideanSpace ℝ (Fin σ.horizontalRank) →L[ℝ] CoordinateSpace 𝔤 :=
  LinearMap.toContinuousLinearMap ((coordinateEquiv 𝔤).toLinearMap ∘ₗ (σ.layer 1).subtype ∘ₗ
    σ.horizontalEquiv.toLinearMap)

theorem coordinateHorizontal_apply (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.coordinateHorizontal v = coordinateEquiv 𝔤 (σ.horizontalEquiv v : 𝔤) := rfl

theorem foldl_coordinateMul_coordinateHorizontal :
    ∀ (l : List (EuclideanSpace ℝ (Fin σ.horizontalRank))) (x : CoordinateSpace 𝔤),
      l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) x =
        coordinateEquiv 𝔤 ((l.map fun v => (σ.horizontalEquiv v : 𝔤)).foldl (bchProduct σ.step)
          ((coordinateEquiv 𝔤).symm x))
  | [], x => by simp
  | v :: l, x => by
    rw [List.foldl_cons, foldl_coordinateMul_coordinateHorizontal l, List.map_cons,
      List.foldl_cons]
    simp only [coordinateMul, coordinateHorizontal_apply, LinearEquiv.symm_apply_apply]

variable (h2 : 2 ≤ σ.step)
include h2

theorem coordinateMul_neg_self (x : CoordinateSpace 𝔤) : σ.coordinateMul x (-x) = 0 := by
  simp only [coordinateMul, map_neg, σ.bchProduct_neg_right (by omega), map_zero]

theorem coordinateMul_coordinateHorizontal_smul (v : EuclideanSpace ℝ (Fin σ.horizontalRank))
    (s t : ℝ) : σ.coordinateMul (σ.coordinateHorizontal (s • v)) (σ.coordinateHorizontal (t • v)) =
      σ.coordinateHorizontal ((s + t) • v) := by
  simp only [coordinateMul, coordinateHorizontal_apply, LinearEquiv.symm_apply_apply, map_smul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ σ.step by omega)
  rw [hk, bchProduct_smul_smul, map_smul]

theorem coordinateDilation_coordinateHorizontal (r : ℝ)
    (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.coordinateDilation r (σ.coordinateHorizontal v) = σ.coordinateHorizontal (r • v) := by
  rw [coordinateDilation_apply, coordinateHorizontal_apply, coordinateHorizontal_apply,
    LinearEquiv.symm_apply_apply, σ.dilation_of_mem_layer_one (by omega) r
      (σ.horizontalEquiv v).property]
  simp only [map_smul, Submodule.coe_smul]

theorem coordinateDist_coordinateMul_left (p x y : CoordinateSpace 𝔤) :
    σ.coordinateDist (σ.coordinateMul p x) (σ.coordinateMul p y) = σ.coordinateDist x y := by
  simp only [coordinateDist, coordinateMul, LinearEquiv.symm_apply_apply]
  exact σ.carnotCaratheodoryDist_bchProduct_left (by omega) _ _ _

theorem coordinateDist_coordinateDilation {r : ℝ} (hr : 0 < r) (x y : CoordinateSpace 𝔤) :
    σ.coordinateDist (σ.coordinateDilation r x) (σ.coordinateDilation r y) =
      r * σ.coordinateDist x y := by
  simp only [coordinateDist, coordinateDilation_apply, LinearEquiv.symm_apply_apply]
  exact σ.carnotCaratheodoryDist_dilation (by omega) hr _ _

theorem isBounded_coordinateDist_le :
    Bornology.IsBounded {x : CoordinateSpace 𝔤 | σ.coordinateDist 0 x ≤ 1} := by
  obtain ⟨C, hC⟩ := σ.exists_norm_coordinateEquiv_le h2
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|C| * σ.step, fun x hx => ?_⟩
  have hx' : carnotCaratheodoryDist σ 0 ((coordinateEquiv 𝔤).symm x) ≤ 1 := by
    have := hx
    simp only [Set.mem_ofPred_eq, coordinateDist, map_zero] at this
    exact this
  have h0 := σ.carnotCaratheodoryDist_nonneg 0 ((coordinateEquiv 𝔤).symm x)
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := hC ((coordinateEquiv 𝔤).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  refine h.trans ?_
  have hsum : ∑ j : Fin σ.step, carnotCaratheodoryDist σ 0 ((coordinateEquiv 𝔤).symm x) ^
      ((j : ℕ) + 1) ≤ σ.step := by
    calc ∑ j : Fin σ.step, carnotCaratheodoryDist σ 0 ((coordinateEquiv 𝔤).symm x) ^
          ((j : ℕ) + 1) ≤ ∑ _j : Fin σ.step, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => pow_le_one₀ h0 hx'
      _ = σ.step := by simp
  calc C * ∑ j : Fin σ.step, carnotCaratheodoryDist σ 0 ((coordinateEquiv 𝔤).symm x) ^
        ((j : ℕ) + 1) ≤ |C| * ∑ j : Fin σ.step, carnotCaratheodoryDist σ 0
          ((coordinateEquiv 𝔤).symm x) ^ ((j : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self C)
          (Finset.sum_nonneg fun j _ => pow_nonneg h0 _)
    _ ≤ |C| * σ.step := mul_le_mul_of_nonneg_left hsum (abs_nonneg C)

theorem coordinateDist_zero_coordinateHorizontal_le
    (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.coordinateDist 0 (σ.coordinateHorizontal v) ≤ ‖v‖ := by
  have h := σ.carnotCaratheodoryDist_bchProduct_le 0 (σ.horizontalEquiv v)
  rw [σ.bchProduct_zero_left' (by omega), σ.sqrt_inner_horizontalEquiv] at h
  simp only [coordinateDist, coordinateHorizontal_apply, map_zero, LinearEquiv.symm_apply_apply]
  exact h

theorem exists_foldl_coordinateHorizontal_eq (g : CoordinateSpace 𝔤) :
    ∃ l : List (EuclideanSpace ℝ (Fin σ.horizontalRank)),
      l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) 0 = g := by
  obtain ⟨n, K, a, -, ha⟩ := σ.exists_horizontalProduct_eq h2 g
  refine ⟨List.ofFn a, ?_⟩
  rw [σ.foldl_coordinateMul_coordinateHorizontal, map_zero, ← ha, horizontalProduct, groupProduct,
    List.map_ofFn]
  rfl

@[instance_reducible]
noncomputable def homogeneousGroup : HomogeneousGroup (CoordinateSpace 𝔤) σ.horizontalRank where
  groupMul := σ.coordinateMul
  contDiff_groupMul := σ.contDiff_coordinateMul
  groupMul_assoc := σ.coordinateMul_assoc
  groupMul_zero := σ.coordinateMul_zero_right h2
  zero_groupMul := σ.coordinateMul_zero_left h2
  groupMul_neg := σ.coordinateMul_neg_self h2
  horizontal := σ.coordinateHorizontal
  horizontal_groupMul_horizontal := σ.coordinateMul_coordinateHorizontal_smul h2
  measurePreserving_groupMul_left := σ.measurePreserving_coordinateMul_left h2
  measurePreserving_groupMul_right := σ.measurePreserving_coordinateMul_right h2
  dilation := σ.coordinateDilation
  dilation_groupMul r x y := (σ.coordinateMul_coordinateDilation r x y).symm
  dilation_dilation r t x := by
    rw [← σ.coordinateDilation_comp r t]
    rfl
  dilation_one x := by rw [σ.coordinateDilation_one]; rfl
  dilation_horizontal := σ.coordinateDilation_coordinateHorizontal h2
  distance := σ.coordinateDist
  continuous_distance := σ.continuous_coordinateDist h2
  distance_self x := σ.carnotCaratheodoryDist_self _
  distance_comm := σ.coordinateDist_comm h2
  distance_triangle := σ.coordinateDist_triangle h2
  distance_pos x y hxy := σ.carnotCaratheodoryDist_pos h2
    (fun h => hxy ((coordinateEquiv 𝔤).symm.injective h))
  distance_groupMul_left := σ.coordinateDist_coordinateMul_left h2
  distance_dilation r hr := σ.coordinateDist_coordinateDilation h2 hr
  isBounded_distance_le := σ.isBounded_coordinateDist_le h2
  distance_horizontal_le := σ.coordinateDist_zero_coordinateHorizontal_le h2
  exists_foldl_eq := σ.exists_foldl_coordinateHorizontal_eq h2

theorem homogeneousGroup_leftInvariantField_iterate_eq {s : ℕ} (hs : s = σ.step) :
    letI := σ.homogeneousGroup h2
    ∀ (v w : EuclideanSpace ℝ (Fin σ.horizontalRank)) (φ : CoordinateSpace 𝔤 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ ψ : CoordinateSpace 𝔤 → ℝ, ContDiff ℝ ∞ ψ ∧
        HasCompactSupport ψ ∧ HomogeneousGroup.leftInvariantField w
          ((HomogeneousGroup.leftInvariantField v)^[s] φ) =
            HomogeneousGroup.leftInvariantField v ψ := by
  intro v w φ hφ hφc
  subst hs
  obtain ⟨ψ, hψ, hψc, he⟩ := σ.exists_leftInvariantField_iterate_eq h2 hφ
    (σ.coordinateHorizontal v) (σ.coordinateHorizontal w)
  exact ⟨ψ, hψ, hψc hφc, he⟩

end Stratification

end B0206.Base
