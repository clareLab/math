/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Ramification.NormalizationResidueSequence
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Full decomposition for the original local normalization -/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Pointwise

universe u v w

/-- The original decomposition inclusion is an equivalence when its literal
normalization is local. The local-field supplier proves this hypothesis for
its original valuation integer ring. -/
noncomputable def normalizationDecompositionEquivOfLocal
    (A : Type u) (K : Type v) (Ω : Type w) [CommRing A] [Field K] [Field Ω]
    [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] [IsGalois K Ω]
    [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
    (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal] :
    (normalizationDecompositionGroup A K Ω Q).carrier ≃* Gal(Ω/K) := by
  let : MulSemiringAction Gal(Ω/K) (normalizationCommAlgCat A Ω).carrier :=
    normalizationCommAlgGaloisAction A K Ω
  refine MulEquiv.ofBijective (normalizationDecompositionInclusion A K Ω Q)
    ⟨Subtype.val_injective, ?_⟩
  intro g
  refine ⟨⟨g, ?_⟩, rfl⟩
  change g • Q = Q
  rw [IsLocalRing.eq_maximalIdeal (inferInstance : Q.IsMaximal), Ideal.pointwise_smul_def]
  exact IsLocalRing.map_ringEquiv_maximalIdeal
    (MulSemiringAction.toRingEquiv Gal(Ω/K) (normalizationCommAlgCat A Ω).carrier g)

end JannsenWingberg
