module

public import B0062.Criterion.Main
public import B0062.Linear.Main
public import B0062.Sofic.Semidirect
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0062

open Statements

universe u

theorem isLinearSofic_EL {K : Type} [CommRing K] (k : Type u) [Field k] (f : K →+* k)
    (hf : Function.Injective f) : IsLinearSofic k (EL 4 (MonoidAlgebra K V)) := by
  classical
  rw [EL_eq_elementaryGroup]
  exact isLinearSofic_elementaryGroup f hf isSofic_V

theorem linearSoficNotSofic : Statements.LinearSoficNotSofic.{u} := by
  unfold Statements.LinearSoficNotSofic
  have hU := isFinitelyGeneratedRing_int U fg_U
  have hV := isFinitelyGeneratedRing_int V fg_V
  refine ⟨fg_V, isSofic_V, fg_EL hV, hasPropertyT_EL hV, ?_, not_isSofic hU⟩
  intro k _ _
  exact isLinearSofic_EL k (Int.castRingHom k) (Int.castRingHom k).injective_int

theorem linearSoficNotSoficFiniteField : Statements.LinearSoficNotSoficFiniteField.{u} := by
  unfold Statements.LinearSoficNotSoficFiniteField
  intro ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hU := isFinitelyGeneratedRing_zmod ℓ U fg_U
  have hV := isFinitelyGeneratedRing_zmod ℓ V fg_V
  refine ⟨fg_EL hV, hasPropertyT_EL hV, ?_, not_isSofic hU⟩
  intro k _ _
  exact isLinearSofic_EL k (ZMod.castHom (dvd_refl ℓ) k) (ZMod.castHom_injective k)

end B0062
