module

public import B0188.ProP.InducedDifferential
public import B0188.ProP.RowTransition
public import B0188.ProP.RowInjective
public import B0188.ProP.CosetRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type} {R : Type u} [Field R]
  {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
  {t : Multiplicative ℤ_[p] →* H} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
  {D : FoxDerivatives f t he hp hH b}


namespace FoxDerivatives

structure Level {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
    [CompactSpace f.ker] {t : Multiplicative ℤ_[p] →* H}
    {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
    {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
    (D : FoxDerivatives f t he hp hH b) (U : OpenNormalSubgroup G) : Type (max u v) where
  subgroup : OpenNormalSubgroup G
  le : subgroup ≤ U
  presentation : Presentation D
  eq : presentation.U = subgroupIntersection H subgroup

namespace Level

variable {U : OpenNormalSubgroup G} (hu : U.toSubgroup ≤ H) (i : Level D U)

include hu in
omit [CompactSpace G] in
theorem subgroup_le : i.subgroup.toSubgroup ≤ H := fun _ h => hu (i.le h)

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] [CharP R p]
  {n : ℕ} [NeZero n] (hn : p = n + 1) (ht : Continuous t)

abbrev action (hu : U.toSubgroup ≤ H) (n : ℕ) :=
  i.presentation.quotientAction n i.subgroup (i.subgroup_le hu) i.eq

omit [CompactSpace G] in
theorem equivariant :
    EquivariantDifferential (i.action hu n) (i.presentation.inducedDifferential n hn ht) where
  proj m g x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective i.subgroup.toSubgroup g
    exact i.presentation.tensorProjection_action n m g x
  differential g x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective i.subgroup.toSubgroup g
    exact LinearMap.congr_fun (i.presentation.inducedAction_differential n g) x
  aug g x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective i.subgroup.toSubgroup g
    exact i.presentation.tensorAugmentation_action n g x

variable {a c : ℕ} (T : Mat (completedGroupAlgebra G R) a c)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CharP R p] in
theorem map_quotient {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    (T.map (quotientEvaluation R V)).map (mapDomainAlgHom R R (quotientHom h)) =
      T.map (quotientEvaluation R W) :=
  Matrix.ext fun j l => quotientEvaluation_compatible R h (T j l)

local instance quotientFintype (W : OpenNormalSubgroup G) : Fintype (GroupQuotient W) :=
  Fintype.ofFinite _

def rowDifferential (hu : U.toSubgroup ≤ H) (hn : p = n + 1) (ht : Continuous t) :=
  RowModule.differential (map_quotient T i.le) (i.equivariant hu hn ht)

variable (hG : IsProPGroup p G) (hp' : ∀ g : G, g ^ p ∈ U → g ∈ H)

instance rowAddCommGroup {k C Q V : Type*} [Field k] [Group C] [Fintype C]
    [Group Q] [AddCommGroup V] [Module k V] (π : C →* Q) (ρ : C →* Module.End k V)
    (M : Mat (MonoidAlgebra k C) a c) :
    AddCommGroup (RowModule π ρ M) := inferInstance

include hG hp' in
theorem injective (j : ℕ) :
    Module.Injective (MonoidAlgebra R (GroupQuotient U))
      ((i.rowDifferential T hu hn ht).complex.X (j + 1)) := by
  apply GradedDifferential.complex_injective
  obtain ⟨α, _, l, hr, hfree⟩ := i.presentation.exists_permutation_basis n hG i.subgroup
    (i.subgroup_le hu) i.eq (fun g hg => hp' g (i.le hg))
  exact RowModule.injective _ _ _ l hr hfree

end Level

end FoxDerivatives

end B0188
