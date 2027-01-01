/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Nyll.ProCGroups.Generation.Basic
public import Nyll.ProCGroups.ProC.InverseLimits.ContinuousExtensions
public import Nyll.JannsenWingberg.Profinite.FiniteBasis

/-!
# Free profinite groups on a discrete set

The profinite completion of the abstract free group provides the free profinite group with
prescribed images for its generators. The API below uses continuous homomorphisms directly.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FreeProfinite

open ProCGroups ProCGroups.Generation

universe u v

open ProfiniteGrp.ProfiniteCompletion in
/-- The free profinite group on the discrete set `X`. -/
abbrev Carrier (X : Type u) : Type u :=
  completion (GrpCat.of (FreeGroup X))

/-- The generator indexed by an element of `X`. -/
def of {X : Type u} (x : X) : Carrier X :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup X)) (FreeGroup.of x)

/-- The displayed generators topologically generate the free profinite group. -/
theorem topologicallyGenerates_range_of (X : Type u) :
    TopologicallyGenerates (Set.range (of : X → Carrier X)) := by
  let f : FreeGroup X →* Carrier X :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FreeGroup X))).hom
  have hRange : Set.range (of : X → Carrier X) = f '' Set.range FreeGroup.of :=
    Set.range_comp f (FreeGroup.of : X → FreeGroup X)
  rw [TopologicallyGenerates, hRange, ← MonoidHom.map_closure,
    FreeGroup.closure_range_of, Subgroup.map_top]
  rw [SetLike.ext'_iff, Subgroup.topologicalClosure_coe, Subgroup.coe_top,
    MonoidHom.coe_range]
  exact dense_iff_closure_eq.mp
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of (FreeGroup X)))

/-- Continuous homomorphisms from the free profinite group agree when they agree on generators. -/
theorem hom_ext {X : Type u} {G : Type v} [Group G] [TopologicalSpace G] [T2Space G]
    {f g : Carrier X →ₜ* G} (h : ∀ x : X, f (of x) = g (of x)) : f = g := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates (topologicallyGenerates_range_of X)
  rintro _ ⟨x, rfl⟩
  exact h x

section Lift

variable {X : Type u} {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- An assignment extends uniquely into a profinite group in an independent universe. -/
theorem existsUnique_lift (f : X → G) :
    ∃! g : Carrier X →ₜ* G, ∀ x, g (of x) = f x := by
  apply ProC.existsUnique_continuousExtension_of_finiteQuotients (C := FiniteGroupClass.allFinite)
    of ProC.hasOpenNormalBasisInClassAcrossUniverses_allFinite f
  intro Q _ _ _ _ _ q
  let fQ := GrpCat.ofHom (FreeGroup.lift fun x => q (f x))
  let g : Carrier X →ₜ* Q := (ProfiniteGrp.ProfiniteCompletion.lift
    (P := ProfiniteGrp.of Q) fQ).hom
  have h (x : X) : g (of x) = q (f x) := by
    have hη := CategoryTheory.ConcreteCategory.congr_hom
      (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of Q) fQ)
      (FreeGroup.of x)
    change g (of x) = FreeGroup.lift (fun x => q (f x)) (FreeGroup.of x) at hη
    exact hη.trans FreeGroup.lift_apply_of
  refine ⟨g, h, fun g' hg' => hom_ext (fun x => (hg' x).trans (h x).symm)⟩

/-- The continuous homomorphism extending an assignment of generator images. -/
def lift (f : X → G) : Carrier X →ₜ* G :=
  Classical.choose (existsUnique_lift f).exists

/-- The lift evaluates on a basis element by the generator assignment. -/
@[simp] theorem lift_of (f : X → G) (x : X) : lift f (of x) = f x :=
  Classical.choose_spec (existsUnique_lift f).exists x

end Lift

end JannsenWingberg.FreeProfinite

end
