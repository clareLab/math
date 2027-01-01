module

public import B0206.Base.Lie.CarnotGroupLaw
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0206.Base

namespace Stratification

open Pointwise

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def dilation (r : ℝ) : 𝔤 →ₗ[ℝ] 𝔤 :=
  DirectSum.coeLinearMap σ.layerFamily ∘ₗ
    DirectSum.lmap (fun j : Fin σ.step => r ^ ((j : ℕ) + 1) • LinearMap.id) ∘ₗ
      σ.decomposition.toLinearMap

theorem dilation_of_mem (r : ℝ) {j : Fin σ.step} {x : 𝔤} (hx : x ∈ σ.layer ((j : ℕ) + 1)) :
    σ.dilation r x = r ^ ((j : ℕ) + 1) • x := by
  rw [dilation, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, σ.decomposition_of_mem hx, ← DirectSum.lof_eq_of ℝ,
    DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rfl

theorem dilation_of_mem_gradedPiece (r : ℝ) {k : ℕ} {x : 𝔤} (hx : x ∈ σ.gradedPiece k) :
    σ.dilation r x = r ^ k • x := by
  by_cases hk : 1 ≤ k ∧ k ≤ σ.step
  · rw [σ.gradedPiece_of hk] at hx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact σ.dilation_of_mem r (j := ⟨m, by omega⟩) hx
  · rw [σ.eq_zero_of_mem_gradedPiece hk hx, map_zero, smul_zero]

theorem dilation_lie (r : ℝ) (x y : 𝔤) :
    σ.dilation r ⁅x, y⁆ = ⁅σ.dilation r x, σ.dilation r y⁆ := by
  refine Submodule.iSup_induction (motive := fun x => ∀ y, σ.dilation r ⁅x, y⁆ =
    ⁅σ.dilation r x, σ.dilation r y⁆) _ (σ.mem_iSup_layer x)
    (fun i a ha y => ?_) (fun y => by simp) (fun a c ha hc y => ?_) y
  · refine Submodule.iSup_induction (motive := fun y => σ.dilation r ⁅a, y⁆ =
      ⁅σ.dilation r a, σ.dilation r y⁆) _ (σ.mem_iSup_layer y)
      (fun j b hb => ?_) (by simp) (fun b c hb hc => ?_)
    · have ha' := σ.layer_le_gradedPiece i ha
      have hb' := σ.layer_le_gradedPiece j hb
      rw [σ.dilation_of_mem_gradedPiece r (σ.lie_mem_gradedPiece _ ha' _ hb'),
        σ.dilation_of_mem_gradedPiece r ha', σ.dilation_of_mem_gradedPiece r hb',
        smul_lie, lie_smul, smul_smul, pow_add, mul_comm]
    · rw [lie_add, map_add, hb, hc, map_add, lie_add]
  · rw [add_lie, map_add, ha, hc, map_add, add_lie]

theorem dilation_bchProduct (r : ℝ) (s : ℕ) (a b : 𝔤) :
    σ.dilation r (bchProduct s a b) = bchProduct s (σ.dilation r a) (σ.dilation r b) :=
  map_bchProduct (σ.dilation r) (σ.dilation_lie r) s a b

theorem dilation_dilation (r t : ℝ) (x : 𝔤) :
    σ.dilation r (σ.dilation t x) = σ.dilation (r * t) x := by
  refine Submodule.iSup_induction (motive := fun x =>
    σ.dilation r (σ.dilation t x) = σ.dilation (r * t) x) _ (σ.mem_iSup_layer x)
    (fun i a ha => ?_) (by simp) (fun a c ha hc => by rw [map_add, map_add, ha, hc, map_add])
  have ha' := σ.layer_le_gradedPiece i ha
  rw [σ.dilation_of_mem_gradedPiece t ha', map_smul, σ.dilation_of_mem_gradedPiece r ha',
    σ.dilation_of_mem_gradedPiece (r * t) ha', smul_smul, mul_pow, mul_comm]

theorem dilation_one (x : 𝔤) : σ.dilation 1 x = x := by
  refine Submodule.iSup_induction (motive := fun x => σ.dilation 1 x = x) _ (σ.mem_iSup_layer x)
    (fun i a ha => ?_) (by simp) (fun a c ha hc => by rw [map_add, ha, hc])
  rw [σ.dilation_of_mem_gradedPiece 1 (σ.layer_le_gradedPiece i ha), one_pow, one_smul]

theorem dilation_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (σ.dilation r) := by
  intro x y h
  have := congrArg (σ.dilation r⁻¹) h
  rwa [σ.dilation_dilation, σ.dilation_dilation, inv_mul_cancel₀ hr, σ.dilation_one,
    σ.dilation_one] at this

theorem dilation_of_mem_layer_one (h : 1 ≤ σ.step) (r : ℝ) {v : 𝔤} (hv : v ∈ σ.layer 1) :
    σ.dilation r v = r • v := by
  rw [σ.dilation_of_mem_gradedPiece r (k := 1) (by rwa [σ.gradedPiece_of ⟨le_rfl, h⟩]),
    pow_one]

theorem foldl_dilation (r : ℝ) (x : 𝔤) (v : List 𝔤) :
    (v.map (σ.dilation r)).foldl (bchProduct σ.step) (σ.dilation r x) =
      σ.dilation r (v.foldl (bchProduct σ.step) x) := by
  induction v generalizing x with
  | nil => rfl
  | cons w v ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← σ.dilation_bchProduct, ih]

theorem sqrt_inner_smul {r : ℝ} (hr : 0 ≤ r) (w : σ.layer 1) :
    Real.sqrt (σ.inner (r • w) (r • w)) = r * Real.sqrt (σ.inner w w) := by
  rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self hr]

theorem carnotCaratheodoryDist_dilation (h : 1 ≤ σ.step) {r : ℝ} (hr : 0 < r) (x y : 𝔤) :
    carnotCaratheodoryDist σ (σ.dilation r x) (σ.dilation r y) =
      r * carnotCaratheodoryDist σ x y := by
  have hset : {ℓ | ∃ v : List (σ.layer 1),
      (v.map Subtype.val).foldl (bchProduct σ.step) (σ.dilation r x) = σ.dilation r y ∧
        ℓ = (v.map fun w => Real.sqrt (σ.inner w w)).sum} =
      r • {ℓ | ∃ v : List (σ.layer 1),
        (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧
          ℓ = (v.map fun w => Real.sqrt (σ.inner w w)).sum} := by
    have hmapv : ∀ (t : ℝ) (v : List (σ.layer 1)),
        ((v.map fun w => t • w).map Subtype.val) = (v.map Subtype.val).map (σ.dilation t) := by
      intro t v
      simp only [List.map_map]
      congr 1
      funext w
      simp [σ.dilation_of_mem_layer_one h t w.2]
    have hsum : ∀ {t : ℝ}, 0 ≤ t → ∀ v : List (σ.layer 1),
        ((v.map fun w => t • w).map fun w => Real.sqrt (σ.inner w w)).sum =
          t * (v.map fun w => Real.sqrt (σ.inner w w)).sum := by
      intro t ht v
      rw [List.map_map, show ((fun w => Real.sqrt (σ.inner w w)) ∘ fun w => t • w) =
        fun w => t * Real.sqrt (σ.inner w w) from funext fun w => σ.sqrt_inner_smul ht w,
        List.sum_map_mul_left]
    ext ℓ
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine Set.mem_smul_set.2
        ⟨((v.map fun w => r⁻¹ • w).map fun w => Real.sqrt (σ.inner w w)).sum,
        ⟨v.map fun w => r⁻¹ • w, ?_, rfl⟩, ?_⟩
      · apply σ.dilation_injective hr.ne'
        rw [← σ.foldl_dilation, hmapv, List.map_map]
        convert hv using 2
        rw [show (⇑(σ.dilation r) ∘ ⇑(σ.dilation r⁻¹)) = id from funext fun w => by
          simp [σ.dilation_dilation, mul_inv_cancel₀ hr.ne', σ.dilation_one], List.map_id]
      · rw [hsum (inv_nonneg.2 hr.le), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · intro hℓ
      obtain ⟨ℓ, ⟨v, hv, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hℓ
      refine ⟨v.map fun w => r • w, ?_, ?_⟩
      · rw [hmapv, σ.foldl_dilation, hv]
      · rw [hsum hr.le, smul_eq_mul]
  unfold carnotCaratheodoryDist
  rw [hset, Real.sInf_smul_of_nonneg hr.le, smul_eq_mul]

end Stratification

end B0206.Base
