module

public import B0198.Cohomology.Localization
public import B0198.Cohomology.QuadraticObstruction

public section

namespace B0198.Cohomology.Localization

variable {X Y : DiscreteModule} (r : Localization X Y) {H J : Subgroup X.G}

def toSubgroup (hr : ∀ g, r.res g ∈ H) : Localization (X.restrict H) Y where
  res := r.res.codRestrict H hr
  continuous := r.continuous.subtype_mk _
  incl := r.incl
  equivariant := r.equivariant

theorem index_comap (hr : ∀ g, r.res g ∈ H) (hi : J.relIndex H = 2)
    {τ : Y.G} (ht : r.res τ ∉ J) : (J.comap r.res).index = 2 := by
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨τ, ht, fun g => ?_⟩
  by_cases hg : r.res g ∈ J
  · exact Or.inr hg
  · left
    rw [Subgroup.mem_comap, map_mul]
    exact (Subgroup.mul_mem_iff_of_index_two (H := J.subgroupOf H) hi
      (a := ⟨_, hr g⟩) (b := ⟨_, hr τ⟩)).mpr (iff_of_false hg ht)

theorem factor_pull (hr : ∀ g, r.res g ∈ H) (x : X.A) :
    (r.toSubgroup hr).pull ((X.restrict H).factorSet (J.subgroupOf H) x) =
      Y.factorSet (J.comap r.res) (r.incl x) := by
  classical
  funext g h
  change r.incl (if r.res g ∈ J ∨ r.res h ∈ J then 0 else x) =
    if r.res g ∈ J ∨ r.res h ∈ J then 0 else r.incl x
  split
  · exact map_zero _
  · rfl

theorem factor_boundary (hr : ∀ g, r.res g ∈ H) {c : X.Two} {x : X.A}
    (he : IsBoundary (X.restriction H c - (X.restrict H).factorSet (J.subgroupOf H) x))
    (hb : IsBoundary (r.pull c)) : IsBoundary (Y.factorSet (J.comap r.res) (r.incl x)) := by
  have e := (r.toSubgroup hr).pull_boundary he
  rw [map_sub, factor_pull] at e
  apply IsBoundary.of_sub (b := r.pull c) _ hb
  rw [← neg_sub]
  exact e.neg

end B0198.Cohomology.Localization

namespace B0198.Cohomology

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]

theorem unit_fixed {x : (unitsModule K L).A} {J : Subgroup Gal(L/K)}
    (hx : (unitsModule K L).Invariants J x) :
    unitValue (K := K) (L := L) x ∈ fixedField J :=
  (mem_fixedField_iff J _).mpr fun g hg =>
    congrArg (unitValue (K := K) (L := L)) (hx g hg)

theorem fixed_unit (z : L) (hz : z ≠ 0) {J : Subgroup Gal(L/K)} (h : z ∈ fixedField J) :
    (unitsModule K L).Invariants J (Additive.ofMul (Units.mk0 z hz)) := by
  intro g hg
  apply congrArg Additive.ofMul
  exact Units.ext ((mem_fixedField_iff J z).mp h g hg)

end B0198.Cohomology
