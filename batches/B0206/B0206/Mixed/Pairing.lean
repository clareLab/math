module

public import B0206.Mixed.Forest

@[expose] public section

namespace B0206.Mixed

open Finset

namespace Forest

variable (T : NormedForest)

theorem pair_add_left (μ ν : T.DualFamily) (f : T.Family) :
    T.pair (μ + ν) f = T.pair μ f + T.pair ν f := by
  simp [NormedForest.pair, sum_add_distrib]

theorem pair_smul_left (c : ℝ) (μ : T.DualFamily) (f : T.Family) :
    T.pair (c • μ) f = c * T.pair μ f := by
  simp [NormedForest.pair, mul_sum]

theorem pair_add_right (μ : T.DualFamily) (f g : T.Family) :
    T.pair μ (f + g) = T.pair μ f + T.pair μ g := by
  simp [NormedForest.pair, sum_add_distrib]

theorem pair_smul_right (c : ℝ) (μ : T.DualFamily) (f : T.Family) :
    T.pair μ (c • f) = c * T.pair μ f := by
  simp [NormedForest.pair, mul_sum]

noncomputable def pairLin : T.DualFamily →ₗ[ℝ] Module.Dual ℝ T.Family :=
  LinearMap.mk₂ ℝ T.pair (pair_add_left T) (pair_smul_left T) (pair_add_right T)
    (pair_smul_right T)

noncomputable def pairRight : T.Family →ₗ[ℝ] Module.Dual ℝ T.DualFamily :=
  LinearMap.mk₂ ℝ (fun f μ => T.pair μ f) (fun f g μ => pair_add_right T μ f g)
    (fun c f μ => pair_smul_right T c μ f) (fun f μ ν => pair_add_left T μ ν f)
    (fun c f μ => pair_smul_left T c μ f)

theorem pairLin_apply (μ : T.DualFamily) (f : T.Family) : pairLin T μ f = T.pair μ f := rfl

theorem pairRight_apply (f : T.Family) (μ : T.DualFamily) : pairRight T f μ = T.pair μ f := rfl

theorem pair_single (μ : T.DualFamily) (v : T.Node) (x : T.X v) :
    T.pair μ (Pi.single v x) = μ v x := by
  unfold NormedForest.pair
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, map_zero])
    (by simp), Pi.single_eq_same]

theorem pairLin_injective : Function.Injective (pairLin T) := by
  intro μ ν h
  funext v
  ext x
  have := LinearMap.congr_fun h (Pi.single v x)
  rwa [pairLin_apply, pairLin_apply, pair_single, pair_single] at this

theorem pairLin_surjective : Function.Surjective (pairLin T) := by
  intro ℓ
  refine ⟨fun v => LinearMap.toContinuousLinearMap (ℓ ∘ₗ LinearMap.single ℝ T.X v), ?_⟩
  refine LinearMap.ext fun f => ?_
  rw [pairLin_apply]
  unfold NormedForest.pair
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_single]
  rw [← map_sum, Finset.univ_sum_single]

theorem pairRight_surjective : Function.Surjective (pairRight T) := by
  intro ℓ
  let ψ : ∀ v, Module.Dual ℝ (Module.Dual ℝ (T.X v)) := fun v =>
    (ℓ ∘ₗ LinearMap.single ℝ (fun v => StrongDual ℝ (T.X v)) v) ∘ₗ
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ (T.X v) ≃ₗ[ℝ] StrongDual ℝ (T.X v))
  refine ⟨fun v => (Module.evalEquiv ℝ (T.X v)).symm (ψ v), ?_⟩
  refine LinearMap.ext fun μ => ?_
  rw [pairRight_apply]
  unfold NormedForest.pair
  have key : ∀ v, μ v ((Module.evalEquiv ℝ (T.X v)).symm (ψ v)) =
      ℓ (Pi.single v (μ v)) := by
    intro v
    have h := congrArg (fun g => g (μ v).toLinearMap)
      ((Module.evalEquiv ℝ (T.X v)).apply_symm_apply (ψ v))
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h]
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.coe_single]
    congr 2
  rw [Finset.sum_congr rfl fun v _ => key v, ← map_sum, Finset.univ_sum_single]

noncomputable def tensorPair {n : ℕ} (M : Fin n → T.DualFamily) :
    Module.Dual ℝ (Fin n → T.Family) where
  toFun F := ∑ i, T.pair (M i) (F i)
  map_add' F G := by simp [pair_add_right, sum_add_distrib]
  map_smul' c F := by simp [pair_smul_right, mul_sum]

noncomputable def tensorPairRight {n : ℕ} (F : Fin n → T.Family) :
    Module.Dual ℝ (Fin n → T.DualFamily) where
  toFun M := ∑ i, T.pair (M i) (F i)
  map_add' M N := by simp [pair_add_left, sum_add_distrib]
  map_smul' c M := by simp [pair_smul_left, mul_sum]

theorem wDual_eq (p : ℝ) (μ : T.DualFamily) : T.wDual p μ = dualOf (T.wNorm p) (pairLin T μ) :=
  rfl

theorem circDual_eq (p : ℝ) (f : T.Family) :
    T.circDual p f = dualOf (T.circNorm p) (pairRight T f) := rfl

theorem tensorWDual_eq (p s : ℝ) {n : ℕ} (M : Fin n → T.DualFamily) :
    T.tensorWDual p s n M = dualOf (T.tensorW p s n) (tensorPair T M) := rfl

theorem tensorCircDual_eq (p s : ℝ) {n : ℕ} (F : Fin n → T.Family) :
    T.tensorCircDual p s n F = dualOf (T.circTensor p s n) (tensorPairRight T F) := rfl

end Forest

end B0206.Mixed
