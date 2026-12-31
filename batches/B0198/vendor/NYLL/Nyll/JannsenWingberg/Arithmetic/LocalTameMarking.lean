/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.LocalTameInertia
public import Nyll.JannsenWingberg.Arithmetic.LocalDecomposition
public import Nyll.JannsenWingberg.Arithmetic.LocalResidueAction
public import Nyll.JannsenWingberg.Arithmetic.LocalResidueDegree
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTameGenerators
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationInertiaAction

public import Nyll.JannsenWingberg.Tame.TameComparison
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildSubgroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalFiniteNormalizationInertiaConjugate
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.ProCGroups.Generation.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # Actual Frobenius and inertia marks on the original full tame quotient -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups.Generation

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosure K Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "I" => GrpCat.carrier (actualNormalizationInertiaGroup A K Ω Q)
local notation "T" => TameQuotient A K Ω Q
local notation "Z" => GrpCat.carrier (actualTameQuotientGroup A K Ω Q)

/-- Choose one generator in the original inertia group from its actual roots limit. -/
@[expose] noncomputable def inertiaRepresentative : I :=
  (ArithmeticTame.exists_inertia_tame_generator A K Ω Q).choose

/-- The chosen original inertia representative generates its actual tame quotient. -/
theorem inertiaRepresentative_generates :
    let P := actualNormalizationWildSubgroup A K Ω Q
    let _ : IsTopologicalGroup Z := by
      have : P.Normal := actualNormalizationWildSubgroup_normal A K Ω Q
      exact inferInstanceAs (IsTopologicalGroup (I ⧸ P))
    TopologicallyGenerates
      ({(actualTameQuotientProjection A K Ω Q).hom'
          (inertiaRepresentative A K Ω Q)} : Set Z) := by
  intro P hZ
  let q := (actualTameQuotientProjection A K Ω Q).hom'
  let t := inertiaRepresentative A K Ω Q
  have h : DenseRange (fun n : ℤ => q (t ^ n)) :=
    (ArithmeticTame.exists_inertia_tame_generator A K Ω Q).choose_spec
  apply topologicallyGenerates_iff_dense.mpr
  change Dense (Subgroup.closure ({q t} : Set Z) : Set Z)
  rw [← Subgroup.zpowers_eq_closure, Subgroup.coe_zpowers]
  simpa only [DenseRange, map_zpow] using h

variable [IsLocalRing (normalizationCommAlgCat A Ω).carrier]

/-- The chosen original inertia representative in the literal full tame quotient. -/
@[expose] noncomputable def markedInertia : T :=
  projection A K Ω Q (inertiaInclusion A K Ω Q (inertiaRepresentative A K Ω Q))

/-- The marked inertia generates exactly the image of the original inertia quotient. -/
theorem markedInertia_range :
    TamePresentation.ClosedCyclic (markedInertia A K Ω Q) =
      (tameInertia A K Ω Q).toMonoidHom.range := by
  let P := actualNormalizationWildSubgroup A K Ω Q
  have : P.Normal := actualNormalizationWildSubgroup_normal A K Ω Q
  have : CompactSpace Z := actualTameQuotientGroup_compactSpace A K Ω Q
  have : IsTopologicalGroup Z := inferInstanceAs (IsTopologicalGroup (I ⧸ P))
  rw [markedInertia, ← tameInertia_projection]
  exact topologicalClosure_zpowers_image_eq_range (tameInertia A K Ω Q) _
    (inertiaRepresentative_generates A K Ω Q)

variable [Fintype (IsLocalRing.ResidueField A)]

/-- The chosen actual arithmetic Frobenius in the same original tame quotient. -/
@[expose] noncomputable def markedFrobenius : T :=
  projection A K Ω Q (normalizationDecompositionEquivOfLocal A K Ω Q
    (ArithmeticTame.frobeniusLift A K Ω Q))

/-- The same marked Frobenius has intrinsic unramified degree one. -/
theorem markedFrobenius_degree :
    degree A K Ω Q (markedFrobenius A K Ω Q) =
      Multiplicative.ofAdd (1 : ClassFormation.ZHat) := by
  change degree A K Ω Q (projection A K Ω Q
    (normalizationDecompositionEquivOfLocal A K Ω Q
      (ArithmeticTame.frobeniusLift A K Ω Q))) = _
  rw [degree_projection]
  apply absoluteDegree_of_residueFrobenius
  intro z
  exact (localResidueAction_of_decomposition A K Ω Q
    (ArithmeticTame.frobeniusLift A K Ω Q) z).trans
      (ArithmeticTame.frobeniusLift_scalar A K Ω Q z)

/-- These same actual marks satisfy the tame relation for the original residue cardinality. -/
theorem tameRelation :
    markedFrobenius A K Ω Q * markedInertia A K Ω Q * (markedFrobenius A K Ω Q)⁻¹ =
      markedInertia A K Ω Q ^ Fintype.card (IsLocalRing.ResidueField A) := by
  let f := ArithmeticTame.frobeniusLift A K Ω Q
  let t := inertiaRepresentative A K Ω Q
  let π := projection A K Ω Q
  let j := actualNormalizationInertiaToDecomposition A K Ω Q
  let d := normalizationDecompositionEquivOfLocal A K Ω Q
  let c := originalFiniteNormalizationInertiaConjugate A K Ω Q f t
  have h := congrArg (tameInertia A K Ω Q)
    (ArithmeticTame.frobeniusLift_inertia_conjugation A K Ω Q t)
  change tameInertia A K Ω Q ((actualTameQuotientProjection A K Ω Q).hom' c) =
    tameInertia A K Ω Q (((actualTameQuotientProjection A K Ω Q).hom' t) ^
      Fintype.card (IsLocalRing.ResidueField A)) at h
  rw [map_pow, tameInertia_projection, tameInertia_projection] at h
  have hj : j c = f * j t * f⁻¹ :=
    actualNormalizationInertiaToDecomposition_conjugate A K Ω Q f t
  change π (d (j c)) = π (d (j t)) ^ Fintype.card (IsLocalRing.ResidueField A) at h
  simp only [hj, map_mul, map_inv] at h
  exact h

end JannsenWingberg.LocalTame
