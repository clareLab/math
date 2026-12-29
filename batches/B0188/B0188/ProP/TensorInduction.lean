module

public import B0188.LinearAlgebra.TensorHomotopy
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

noncomputable section

namespace B0188

open PiTensorProduct

variable {G : Type*} [Group G] (H : Subgroup G)

def cosetCocycle (g : G) (i : G ⧸ H) : H :=
  ⟨i.out⁻¹ * (g * (g⁻¹ • i).out), by
    apply QuotientGroup.eq.mp
    change (QuotientGroup.mk i.out : G ⧸ H) = g • QuotientGroup.mk (g⁻¹ • i).out
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq', smul_inv_smul]⟩

theorem cosetCocycle_mul (g h : G) (i : G ⧸ H) :
    cosetCocycle H (g * h) i = cosetCocycle H g i * cosetCocycle H h (g⁻¹ • i) := by
  apply Subtype.ext
  simp only [cosetCocycle, Subgroup.coe_mul, mul_inv_rev, mul_smul]
  simp [mul_assoc]

theorem cosetCocycle_one (i : G ⧸ H) : cosetCocycle H 1 i = 1 := by
  apply Subtype.ext
  simp [cosetCocycle]

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : H →* Module.End k V)

local notation "TV" => PiTensorProduct k (fun _ : G ⧸ H => V)

def tensorAction (g : G) : Module.End k TV :=
  PiTensorProduct.map (fun i => ρ (cosetCocycle H g i)) ∘ₗ
    (reindex k (fun _ : G ⧸ H => V) (MulAction.toPerm g)).toLinearMap

theorem tensorAction_tprod (g : G) (x : G ⧸ H → V) :
    tensorAction H ρ g (tprod k x) =
      tprod k (fun i => ρ (cosetCocycle H g i) (x (g⁻¹ • i))) := by
  rw [tensorAction, LinearMap.comp_apply, LinearEquiv.coe_coe, reindex_tprod, map_tprod]
  rfl

def tensorInduction : G →* Module.End k TV where
  toFun := tensorAction H ρ
  map_one' := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change tensorAction H ρ 1 (tprod k x) = tprod k x
    rw [tensorAction_tprod]
    simp only [cosetCocycle_one, map_one, one_apply_eq_self]
    apply congrArg (tprod k (s := fun _ : G ⧸ H => V))
    funext i
    rw [inv_one, one_smul]
  map_mul' g h := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change tensorAction H ρ (g * h) (tprod k x) =
      tensorAction H ρ g (tensorAction H ρ h (tprod k x))
    simp only [tensorAction_tprod, cosetCocycle_mul, map_mul, mul_apply_eq_comp]
    apply congrArg (tprod k (s := fun _ : G ⧸ H => V))
    funext i
    rw [mul_inv_rev, mul_smul]

theorem tensorInduction_map (σ : H →* Module.End k W) (f : V →ₗ[k] W)
    (hf : ∀ h x, f (ρ h x) = σ h (f x)) (g : G) :
    PiTensorProduct.map (fun _ : G ⧸ H => f) ∘ₗ tensorInduction H ρ g =
      tensorInduction H σ g ∘ₗ PiTensorProduct.map (fun _ : G ⧸ H => f) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change PiTensorProduct.map _ (tensorAction H ρ g (tprod k x)) =
    tensorAction H σ g (PiTensorProduct.map _ (tprod k x))
  simp only [tensorAction_tprod, map_tprod, hf]

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

theorem tensorDifferential_reindex (d : Module.End k V) (e : Equiv.Perm (G ⧸ H)) :
    let T := (reindex k (fun _ : G ⧸ H => V) e).toLinearMap
    tensorDifferential (G ⧸ H) d ∘ₗ T = T ∘ₗ tensorDifferential (G ⧸ H) d := by
  intro T
  rw [tensorDifferential, sum_comp_tensorMap, tensorMap_comp_sum]
  refine Fintype.sum_equiv e.symm _ _ fun i => ?_
  unfold T tensorComponent
  rw [← map_comp_reindex_eq]
  congr 2
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [h]

theorem tensorInduction_differential (d : Module.End k V)
    (hd : ∀ h, d ∘ₗ ρ h = ρ h ∘ₗ d) (g : G) :
    tensorDifferential (G ⧸ H) d ∘ₗ tensorInduction H ρ g =
      tensorInduction H ρ g ∘ₗ tensorDifferential (G ⧸ H) d := by
  change tensorDifferential (G ⧸ H) d ∘ₗ tensorAction H ρ g =
    tensorAction H ρ g ∘ₗ tensorDifferential (G ⧸ H) d
  rw [tensorAction, ← LinearMap.comp_assoc, tensorDifferential_comp d d _ (fun i => hd _),
    LinearMap.comp_assoc, tensorDifferential_reindex, LinearMap.comp_assoc]

end B0188
