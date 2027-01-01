module

public import B0206.Base.Carnot.Coordinates
public import B0206.Polynomial.PolynomialCurve

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def layerProjection (j : Fin σ.step) : 𝔤 →ₗ[ℝ] 𝔤 :=
  (σ.layer ((j : ℕ) + 1)).subtype ∘ₗ
    DirectSum.component ℝ (Fin σ.step) (fun i => σ.layerFamily i) j ∘ₗ
      σ.decomposition.toLinearMap

theorem layerProjection_mem (j : Fin σ.step) (x : 𝔤) :
    layerProjection σ j x ∈ σ.layer ((j : ℕ) + 1) := Submodule.coe_mem _

theorem layerProjection_of_mem {i : Fin σ.step} {x : 𝔤} (hx : x ∈ σ.layer ((i : ℕ) + 1))
    (j : Fin σ.step) : layerProjection σ j x = if i = j then x else 0 := by
  simp only [layerProjection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    σ.decomposition_of_mem hx, ← DirectSum.lof_eq_of ℝ]
  by_cases hij : i = j
  · subst hij
    simp [DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dite_eq_right hij, ite_eq_right hij]
    simp

theorem layerProjection_of_mem_gradedPiece {k : ℕ} {x : 𝔤} (hx : x ∈ σ.gradedPiece k)
    (j : Fin σ.step) : layerProjection σ j x = if k = (j : ℕ) + 1 then x else 0 := by
  by_cases hk : 1 ≤ k ∧ k ≤ σ.step
  · rw [σ.gradedPiece_of hk] at hx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [layerProjection_of_mem σ (i := ⟨m, by omega⟩) hx j]
    by_cases hmj : m = (j : ℕ)
    · rw [ite_eq_left (Fin.ext hmj), ite_eq_left (by omega)]
    · rw [ite_eq_right (fun h => hmj (congrArg Fin.val h)), ite_eq_right (by omega)]
  · rw [σ.eq_zero_of_mem_gradedPiece hk hx, map_zero]
    simp

theorem sum_layerProjection (x : 𝔤) : ∑ j, layerProjection σ j x = x := by
  refine Submodule.iSup_induction (motive := fun x => ∑ j, layerProjection σ j x = x) _
    (σ.mem_iSup_layer x) (fun i a ha => ?_) (by simp) (fun a b ha hb => ?_)
  · simp only [layerProjection_of_mem σ ha, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [map_add, Finset.sum_add_distrib, ha, hb]

theorem layerProjection_layerProjection (i j : Fin σ.step) (x : 𝔤) :
    layerProjection σ j (layerProjection σ i x) = if i = j then layerProjection σ i x else 0 :=
  layerProjection_of_mem σ (layerProjection_mem σ i x) j

theorem dilation_eq_sum (r : ℝ) (x : 𝔤) :
    σ.dilation r x = ∑ j : Fin σ.step, r ^ ((j : ℕ) + 1) • layerProjection σ j x := by
  refine Submodule.iSup_induction (motive := fun x =>
    σ.dilation r x = ∑ j : Fin σ.step, r ^ ((j : ℕ) + 1) • layerProjection σ j x) _
    (σ.mem_iSup_layer x) (fun i a ha => ?_) (by simp) (fun a b ha hb => ?_)
  · simp only [layerProjection_of_mem σ ha, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, σ.dilation_of_mem r ha]
  · simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]

theorem layerProjection_dilation (r : ℝ) (j : Fin σ.step) (x : 𝔤) :
    layerProjection σ j (σ.dilation r x) = r ^ ((j : ℕ) + 1) • layerProjection σ j x := by
  rw [dilation_eq_sum, map_sum]
  simp only [map_smul, layerProjection_layerProjection, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem dilation_layerProjection (r : ℝ) (j : Fin σ.step) (x : 𝔤) :
    σ.dilation r (layerProjection σ j x) = r ^ ((j : ℕ) + 1) • layerProjection σ j x :=
  σ.dilation_of_mem r (layerProjection_mem σ j x)

theorem layerProjection_lie (j : Fin σ.step) (u v : 𝔤) :
    layerProjection σ j ⁅u, v⁆ = ∑ a : Fin σ.step, ∑ b : Fin σ.step,
      if (a : ℕ) + 1 + ((b : ℕ) + 1) = (j : ℕ) + 1 then
        ⁅layerProjection σ a u, layerProjection σ b v⁆ else 0 := by
  conv_lhs => rw [← sum_layerProjection σ u, sum_lie, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← sum_layerProjection σ v, lie_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact layerProjection_of_mem_gradedPiece σ (σ.lie_mem_gradedPiece _
    (σ.layer_le_gradedPiece a (layerProjection_mem σ a u)) _
    (σ.layer_le_gradedPiece b (layerProjection_mem σ b v))) j

noncomputable def lieBilinear : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤 :=
  LinearMap.mk₂ ℝ (fun x y => ⁅x, y⁆) (fun _ _ _ => add_lie _ _ _) (fun _ _ _ => smul_lie _ _ _)
    (fun _ _ _ => lie_add _ _ _) (fun _ _ _ => lie_smul _ _ _)

theorem isPolynomialCurve_layerProjection_rightNormedBracket (h y : 𝔤) :
    ∀ (l : List Bool) (j : Fin σ.step), IsPolynomialCurve ((j : ℕ) + 1) (fun t =>
      layerProjection σ j (rightNormedBracket (l.map fun c => cond c h (σ.dilation t y))))
  | [], j => by
    simpa [rightNormedBracket] using isPolynomialCurve_zero (W := 𝔤) ((j : ℕ) + 1)
  | [c], j => by
    cases c
    · simp only [List.map_cons, List.map_nil, rightNormedBracket, Bool.cond_false,
        layerProjection_dilation]
      exact isPolynomialCurve_monomial le_rfl _
    · simp only [List.map_cons, List.map_nil, rightNormedBracket, Bool.cond_true]
      exact isPolynomialCurve_const _ _
  | c :: d :: l, j => by
    have hc := isPolynomialCurve_layerProjection_rightNormedBracket h y [c]
    have ih := isPolynomialCurve_layerProjection_rightNormedBracket h y (d :: l)
    simp only [List.map_cons, List.map_nil, rightNormedBracket] at hc ⊢
    simp only [List.map_cons] at ih
    simp only [layerProjection_lie]
    refine isPolynomialCurve_sum _ fun a _ => isPolynomialCurve_sum _ fun b _ => ?_
    by_cases hab : (a : ℕ) + 1 + ((b : ℕ) + 1) = (j : ℕ) + 1
    · simp only [hab, ite_true]
      have := (hc a).bilinear (ih b) (lieBilinear (𝔤 := 𝔤))
      simp only [lieBilinear, LinearMap.mk₂_apply] at this
      exact this.mono hab.le
    · simp only [hab, ite_false]
      exact isPolynomialCurve_zero _

theorem isPolynomialCurve_layerProjection_bchProduct (h y : 𝔤) (j : Fin σ.step) :
    IsPolynomialCurve ((j : ℕ) + 1) (fun t =>
      layerProjection σ j (bchProduct σ.step h (σ.dilation t y))) := by
  simp only [bchProduct, map_sum]
  refine isPolynomialCurve_sum _ fun n _ => isPolynomialCurve_sum _ fun e _ => ?_
  by_cases hc : (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧
      ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ σ.step
  · have hw : ∀ t : ℝ, dynkinWord h (σ.dilation t y) e =
        (dynkinWord true false e).map fun c => cond c h (σ.dilation t y) := fun t =>
      dynkinWord_map (fun c => cond c h (σ.dilation t y)) true false e
    exact ((isPolynomialCurve_layerProjection_rightNormedBracket σ h y
      (dynkinWord true false e) j).smul _).congr fun t => by
        rw [ite_eq_left hc, map_smul, hw t]
  · simp only [hc, ite_false, map_zero]
    exact isPolynomialCurve_zero _

section Coordinates

variable [FiniteDimensional ℝ 𝔤]

noncomputable def coordinateLayerProjection (j : Fin σ.step) :
    CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤 :=
  LinearMap.toContinuousLinearMap ((coordinateEquiv 𝔤).toLinearMap ∘ₗ layerProjection σ j ∘ₗ
    (coordinateEquiv 𝔤).symm.toLinearMap)

theorem coordinateLayerProjection_apply (j : Fin σ.step) (x : CoordinateSpace 𝔤) :
    coordinateLayerProjection σ j x =
      coordinateEquiv 𝔤 (layerProjection σ j ((coordinateEquiv 𝔤).symm x)) := rfl

theorem sum_coordinateLayerProjection (x : CoordinateSpace 𝔤) :
    ∑ j, coordinateLayerProjection σ j x = x := by
  simp only [coordinateLayerProjection_apply, ← map_sum, sum_layerProjection,
    LinearEquiv.apply_symm_apply]

theorem coordinateDilation_eq_sum (r : ℝ) (x : CoordinateSpace 𝔤) :
    σ.coordinateDilation r x =
      ∑ j : Fin σ.step, r ^ ((j : ℕ) + 1) • coordinateLayerProjection σ j x := by
  simp only [Stratification.coordinateDilation_apply, coordinateLayerProjection_apply,
    dilation_eq_sum, map_sum, map_smul]

theorem coordinateLayerProjection_coordinateDilation (r : ℝ) (j : Fin σ.step)
    (x : CoordinateSpace 𝔤) : coordinateLayerProjection σ j (σ.coordinateDilation r x) =
      r ^ ((j : ℕ) + 1) • coordinateLayerProjection σ j x := by
  simp only [Stratification.coordinateDilation_apply, coordinateLayerProjection_apply,
    LinearEquiv.symm_apply_apply, layerProjection_dilation, map_smul]

theorem coordinateDilation_coordinateLayerProjection (r : ℝ) (j : Fin σ.step)
    (x : CoordinateSpace 𝔤) : σ.coordinateDilation r (coordinateLayerProjection σ j x) =
      r ^ ((j : ℕ) + 1) • coordinateLayerProjection σ j x := by
  simp only [Stratification.coordinateDilation_apply, coordinateLayerProjection_apply,
    LinearEquiv.symm_apply_apply, dilation_layerProjection, map_smul]

theorem isPolynomialCurve_coordinateLayerProjection_coordinateMul (h y : CoordinateSpace 𝔤)
    (j : Fin σ.step) : IsPolynomialCurve ((j : ℕ) + 1) (fun t =>
      coordinateLayerProjection σ j (σ.coordinateMul h (σ.coordinateDilation t y))) := by
  have := (isPolynomialCurve_layerProjection_bchProduct σ ((coordinateEquiv 𝔤).symm h)
    ((coordinateEquiv 𝔤).symm y) j).map (coordinateEquiv 𝔤).toLinearMap
  simpa [coordinateLayerProjection_apply, Stratification.coordinateMul,
    Stratification.coordinateDilation_apply] using this

theorem norm_coordinateDilation_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : CoordinateSpace 𝔤) :
    ‖σ.coordinateDilation t x‖ ≤ t * ∑ j, ‖coordinateLayerProjection σ j x‖ := by
  rw [coordinateDilation_eq_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc t ^ ((j : ℕ) + 1) = t ^ (j : ℕ) * t := pow_succ t j
    _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) ht0
    _ = t := one_mul t

end Coordinates

end B0206.Polynomial
