module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Filter.Basic

@[expose] public section

noncomputable section

namespace B0188

open Filter Module

universe u v w z

variable {k : Type u} [Field k] {ι : Type v} {V : Type w} [AddCommGroup V] [Module k V]
  {Y : Type z} [AddCommGroup Y] [Module k Y]

def eventuallyZero (k : Type u) [Field k] (l : Filter ι) : Submodule k (ι → k) where
  carrier := {x | ∀ᶠ i in l, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {x y} hx hy := (hx.and hy).mono fun i h => by
    change x i + y i = 0
    rw [h.1, h.2, add_zero]
  smul_mem' a x hx := hx.mono fun i h => by
    change a * x i = 0
    rw [h, mul_zero]

theorem exists_linearForm_of_not_eventually_zero {l : Filter ι} (x : ι → k)
    (hx : ¬ ∀ᶠ i in l, x i = 0) :
    ∃ φ : Dual k (ι → k), φ x ≠ 0 ∧ ∀ y, (∀ᶠ i in l, y i = 0) → φ y = 0 := by
  let W := eventuallyZero k l
  have hn : W.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hn
  refine ⟨ψ.comp W.mkQ, hψ, fun y hy => ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy,
    map_zero]

variable [FiniteDimensional k V] (φ : Dual k (ι → k))

def linearLimit (x : ι → V) : V :=
  (Module.evalEquiv k V).symm
    { toFun := fun f => φ (fun i => f (x i))
      map_add' := fun f g => map_add φ (fun i => f (x i)) (fun i => g (x i))
      map_smul' := fun a f => map_smul φ a (fun i => f (x i)) }

theorem dual_linearLimit (x : ι → V) (f : Dual k V) :
    f (linearLimit φ x) = φ (fun i => f (x i)) := by
  rw [linearLimit, apply_evalEquiv_symm_apply]
  rfl

theorem map_linearLimit [FiniteDimensional k Y] (x : ι → V) (f : V →ₗ[k] Y) :
    f (linearLimit φ x) = linearLimit φ (fun i => f (x i)) := by
  apply (Module.evalEquiv k Y).injective
  apply LinearMap.ext
  intro g
  change (g.comp f) (linearLimit φ x) = g (linearLimit φ (fun i => f (x i)))
  rw [dual_linearLimit, dual_linearLimit]
  rfl

theorem linearLimit_mem {l : Filter ι} (hφ : ∀ y, (∀ᶠ i in l, y i = 0) → φ y = 0)
    (x : ι → V) (W : Submodule k V) (h : ∀ᶠ i in l, x i ∈ W) :
    linearLimit φ x ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero W, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  change (f.comp W.mkQ) (linearLimit φ x) = 0
  rw [dual_linearLimit]
  apply hφ
  exact h.mono fun i hi => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hi,
      map_zero]

end B0188
