/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameMarking
public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.JannsenWingberg.Arithmetic.LocalTameInertia
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.LocalTameCyclicCoordinates
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.JannsenWingberg.Tame.TameComparison
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Recognition of the original marked full tame quotient -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosure K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  [Fintype (IsLocalRing.ResidueField A)]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "q" => Fintype.card (IsLocalRing.ResidueField A)
local notation "T" => TameQuotient A K Ω Q

/-- The tame presentation maps to the same actual Frobenius and inertia marks. -/
@[expose] noncomputable def comparison : TamePresentation.Carrier q →ₜ* T :=
  TamePresentation.lift q (markedFrobenius A K Ω Q) (markedInertia A K Ω Q)
    (tameRelation A K Ω Q)

/-- The comparison preserves the chosen original arithmetic Frobenius. -/
theorem comparison_sigma :
    comparison A K Ω Q (TamePresentation.sigma q) = markedFrobenius A K Ω Q :=
  TamePresentation.lift_sigma q (markedFrobenius A K Ω Q) (markedInertia A K Ω Q)
    (tameRelation A K Ω Q)

/-- The comparison preserves the same chosen original inertia generator. -/
theorem comparison_tau :
    comparison A K Ω Q (TamePresentation.tau q) = markedInertia A K Ω Q :=
  TamePresentation.lift_tau q (markedFrobenius A K Ω Q) (markedInertia A K Ω Q)
    (tameRelation A K Ω Q)

/-- The same comparison preserves the intrinsic unramified degree. -/
theorem comparison_degree :
    (degree A K Ω Q).comp (comparison A K Ω Q) = TamePresentation.degree q := by
  apply TamePresentation.hom_ext
  · change degree A K Ω Q (comparison A K Ω Q (TamePresentation.sigma q)) = _
    rw [comparison_sigma, markedFrobenius_degree, TamePresentation.degree_sigma]
  · change degree A K Ω Q (comparison A K Ω Q (TamePresentation.tau q)) = _
    rw [comparison_tau, TamePresentation.degree_tau]
    apply MonoidHom.mem_ker.mp
    rw [degree_ker, ← markedInertia_range]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

/-- The same original inertia image and degree-one Frobenius fill the full tame quotient. -/
theorem comparison_surjective : Function.Surjective (comparison A K Ω Q) := by
  let f := comparison A K Ω Q
  let d := degree A K Ω Q
  have hmap (x : TamePresentation.Carrier q) : d (f x) = TamePresentation.degree q x :=
    DFunLike.congr_fun (comparison_degree A K Ω Q) x
  have hClosed : IsClosed (f.toMonoidHom.range : Set T) := by
    change IsClosed (Set.range f)
    exact (isCompact_range f.continuous_toFun).isClosed
  have hI : d.toMonoidHom.ker ≤ f.toMonoidHom.range := by
    rw [degree_ker, ← markedInertia_range]
    apply Subgroup.topologicalClosure_minimal _ _ hClosed
    apply Subgroup.zpowers_le.mpr
    exact ⟨TamePresentation.tau q, comparison_tau A K Ω Q⟩
  intro y
  obtain ⟨x, hx⟩ := TamePresentation.degree_surjective q (d y)
  have hy : y * (f x)⁻¹ ∈ d.toMonoidHom.ker := by
    change d (y * (f x)⁻¹) = 1
    rw [map_mul, map_inv, hmap, hx, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hI hy
  refine ⟨z * x, ?_⟩
  change f z = _ at hz
  change f (z * x) = y
  rw [map_mul, hz, mul_assoc, inv_mul_cancel, mul_one]

/-- The original inertia cyclic coordinates detect the kernel of the same comparison. -/
theorem comparison_injective : Function.Injective (comparison A K Ω Q) := by
  apply TamePresentation.injective_of_degree_and_inertia q (comparison A K Ω Q)
    (degree A K Ω Q) (comparison_degree A K Ω Q)
  intro n _ hn
  rw [comparison_tau]
  exact cyclicCoordinates A K Ω Q n hn

/-- The original full tame quotient has the marked presentation for its residue
cardinality, preserving the same Frobenius, inertia generator, and degree. -/
theorem exists_markedTameEquiv :
    ∃ e : TamePresentation.Carrier q ≃ₜ* T,
      e (TamePresentation.sigma q) = markedFrobenius A K Ω Q ∧
      e (TamePresentation.tau q) = markedInertia A K Ω Q ∧
      (degree A K Ω Q).comp (ContinuousMonoidHom.toContinuousMonoidHom e) =
        TamePresentation.degree q := by
  let f := comparison A K Ω Q
  have hbij : Function.Bijective f :=
    ⟨comparison_injective A K Ω Q, comparison_surjective A K Ω Q⟩
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous_toFun hbij
  have he (x : TamePresentation.Carrier q) : e x = f x :=
    ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2_apply
      f.toMonoidHom f.continuous_toFun hbij x
  refine ⟨e, (he _).trans (comparison_sigma A K Ω Q),
    (he _).trans (comparison_tau A K Ω Q), ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  change degree A K Ω Q (e x) = TamePresentation.degree q x
  rw [he]
  exact DFunLike.congr_fun (comparison_degree A K Ω Q) x

end JannsenWingberg.LocalTame
