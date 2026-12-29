module

public import B0188.ProP.InducedComplex

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
  {t : Multiplicative ℤ_[p] →* H} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
  {D : FoxDerivatives f t he hp hH b}

namespace FoxDerivatives.Presentation

variable (P : Presentation D) (n : ℕ)


variable [Finite (G ⧸ H)]

local notation "B" => MonoidAlgebra R (GroupQuotient P.U)

def tensorBasis {α : Type*} (l : Module.Basis α B (P.expandedSpace n)) :
    Module.Basis (G ⧸ H → GroupQuotient P.U × α) R (P.inducedSpace n) :=
  inducedBasis H ((MonoidAlgebra.basis _ R).smulTower l)

omit [CompactSpace G] in
theorem quotientAction_basis {α : Type*} (l : Module.Basis α B (P.expandedSpace n))
    (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H) (hU : P.U = subgroupIntersection H U)
    (g : GroupQuotient U) (x : G ⧸ H → GroupQuotient P.U × α) :
    ∃ y, P.quotientAction n U hu hU g (P.tensorBasis n l x) = P.tensorBasis n l y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup g
  let r := fun h : H => fun j : GroupQuotient P.U × α =>
    (QuotientGroup.mk' P.U.toSubgroup h * j.1, j.2)
  exact ⟨_, tensorInduction_basis H (P.expandedAction n) _ g x r (P.expandedAction_basis n l)⟩

theorem quotientAction_stabilizer {α : Type*} (l : Module.Basis α B (P.expandedSpace n))
    (hG : IsProPGroup p G) (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H)
    (hU : P.U = subgroupIntersection H U) (hp' : ∀ g : G, g ^ p ∈ U → g ∈ H)
    (g : GroupQuotient U) (x : G ⧸ H → GroupQuotient P.U × α)
    (hx : P.quotientAction n U hu hU g (P.tensorBasis n l x) = P.tensorBasis n l x) : g = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup g
  let r := fun h : H => fun j : GroupQuotient P.U × α =>
    (QuotientGroup.mk' P.U.toSubgroup h * j.1, j.2)
  have hr (h : H) (j : GroupQuotient P.U × α) (hj : r h j = j) : h.val ∈ U.toSubgroup := by
    have hh : QuotientGroup.mk' P.U.toSubgroup h = 1 :=
      mul_right_cancel ((congrArg Prod.fst hj).trans (one_mul j.1).symm)
    have hm : h ∈ P.U.toSubgroup := by
      rwa [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff] at hh
    rw [hU] at hm
    exact hm
  obtain ⟨a, ha⟩ := hG.isPGroup_quotient U (QuotientGroup.mk' U.toSubgroup g)
  rw [← map_pow, QuotientGroup.coe_mk', QuotientGroup.eq_one_iff] at ha
  rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]
  exact tensorInduction_stabilizer H (P.expandedAction n) _ U.toSubgroup r
    (P.expandedAction_basis n l) hr p hp' x g ⟨a, ha⟩ hx

theorem exists_permutation_basis (hG : IsProPGroup p G) (U : OpenNormalSubgroup G)
    (hu : U.toSubgroup ≤ H) (hU : P.U = subgroupIntersection H U)
    (hp' : ∀ g : G, g ^ p ∈ U → g ∈ H) :
    ∃ (α : Type (max u v w)) (_ : Finite α) (l : Module.Basis α R (P.inducedSpace n)),
      (∀ g x, ∃ y, P.quotientAction n U hu hU g (l x) = l y) ∧
      (∀ g x, P.quotientAction n U hu hU g (l x) = l x → g = 1) := by
  let l := Module.Free.chooseBasis B (P.expandedSpace n)
  exact ⟨_, inferInstance, P.tensorBasis n l, P.quotientAction_basis n l U hu hU,
    P.quotientAction_stabilizer n l hG U hu hU hp'⟩

end FoxDerivatives.Presentation

end B0188
