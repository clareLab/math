module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

namespace B0136

variable {G V V' W : Type*} [Group G] [AddCommGroup V] [AddCommGroup V'] [AddCommGroup W]

def transportRepresentation (e : V ≃ₗ[ℤ] W) (ρ : Representation ℤ G V) :
    Representation ℤ G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by
    refine LinearMap.ext fun w => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun w => ?_
    simp

theorem transportRepresentation_apply (e : V ≃ₗ[ℤ] W) (ρ : Representation ℤ G V) (g : G)
    (w : W) : transportRepresentation e ρ g w = e (ρ g (e.symm w)) := rfl

theorem finrank_iInf_eigenspace_transport (e : V ≃ₗ[ℤ] W) (ρ : Representation ℤ G V)
    (χ : G → ℤ) :
    Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (transportRepresentation e ρ g) (χ g)) =
      Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ g) (χ g)) := by
  have h : (⨅ g, Module.End.eigenspace (transportRepresentation e ρ g) (χ g)) =
      (⨅ g, Module.End.eigenspace (ρ g) (χ g)).map e.toLinearMap := by
    ext w
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Submodule.mem_map,
      transportRepresentation_apply, LinearEquiv.coe_coe]
    constructor
    · intro hw
      refine ⟨e.symm w, fun g => ?_, by simp⟩
      apply e.injective
      rw [hw g, map_smul, LinearEquiv.apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩ g
      rw [LinearEquiv.symm_apply_apply, hv g, map_smul]
  rw [h, LinearEquiv.finrank_map_eq]

theorem exists_intertwining_of_transport (e : V ≃ₗ[ℤ] W) (e' : V' ≃ₗ[ℤ] W)
    (ρ : Representation ℤ G V) (ρ' : Representation ℤ G V') (f : W ≃ₗ[ℤ] W)
    (hf : ∀ g w, f (transportRepresentation e ρ g w) = transportRepresentation e' ρ' g (f w)) :
    ∃ f' : V ≃ₗ[ℤ] V', ∀ g v, f' (ρ g v) = ρ' g (f' v) := by
  refine ⟨e.trans (f.trans e'.symm), fun g v => ?_⟩
  have := hf g (e v)
  simp only [transportRepresentation_apply, LinearEquiv.symm_apply_apply] at this
  simp only [LinearEquiv.trans_apply]
  rw [this, LinearEquiv.symm_apply_apply]

theorem exists_basis_transport {κ : Type*} {m : ℕ} (e : V ≃ₗ[ℤ] W) (ρ : Representation ℤ G V)
    (g : G) (b : Module.Basis κ ℤ V) (σ : Equiv.Perm κ) (hσ : ∀ k, σ k ≠ k)
    (hb : ∀ k, ρ g (b k) = b (σ k)) (E : κ ≃ Fin m) :
    ∃ (b' : Module.Basis (Fin m) ℤ W) (σ' : Equiv.Perm (Fin m)), (∀ k, σ' k ≠ k) ∧
      ∀ k, transportRepresentation e ρ g (b' k) = b' (σ' k) := by
  refine ⟨(b.map e).reindex E, E.symm.trans (σ.trans E), fun k hk => ?_, fun k => ?_⟩
  · apply hσ (E.symm k)
    apply E.injective
    simpa using hk
  · simp [transportRepresentation_apply, hb]

end B0136
