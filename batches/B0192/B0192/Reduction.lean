module

public import B0192.CrossedProduct.Transfer

@[expose] public section

namespace B0192

universe u

open CrossedProduct MulAction

theorem IsHughesFreeEmbeddable.isLocallyIndicable {G : Type u} [Group G]
    (h : IsHughesFreeEmbeddable G) : IsLocallyIndicable G :=
  h.1

theorem isHughesFreeEmbeddable_of_graphCombination (h : GraphCombination.{u}) (G : Type u)
    [Group G] (T : TreeAction G) (hT : ∀ v : T.V, IsHughesFreeEmbeddable (stabilizer G v))
    (hG : IsLocallyIndicable G) : IsHughesFreeEmbeddable G := by
  refine ⟨hG, fun K _ X => ?_⟩
  have hv : ∀ v : T.V, ∃ j : DivRep (X.sub (stabilizer G v)), X.IsHughesFree _ j := fun v =>
    X.hasHughesFree_of_restrict _ ((hT v).2 K (X.restrict _))
  choose i hi using hv
  obtain ⟨⟨U, hU⟩, hall⟩ := h G K T X i hG hi
  exact ⟨_, hall U hU⟩

theorem groupCombination_of_graphCombination (h : GraphCombination.{u}) :
    GroupCombination.{u} := fun G _ T hT =>
  ⟨IsHughesFreeEmbeddable.isLocallyIndicable, isHughesFreeEmbeddable_of_graphCombination h G T hT⟩

def TreeAction.restrict {G : Type u} [Group G] (T : TreeAction G) (L : Subgroup G) :
    TreeAction L where
  V := T.V
  graph := T.graph
  isTree := T.isTree
  action := inferInstance
  map_adj g _ _ h := T.map_adj (g : G) h
  no_inversion g _ _ h h' := T.no_inversion (g : G) h h'

def stabilizerInclusion {G : Type u} [Group G] (T : TreeAction G) (L : Subgroup G) (v : T.V) :
    stabilizer L v →* stabilizer G v :=
  (L.subtype.comp (stabilizer L v).subtype).codRestrict (stabilizer G v) fun g => g.2

theorem stabilizerInclusion_injective {G : Type u} [Group G] (T : TreeAction G)
    (L : Subgroup G) (v : T.V) : Function.Injective (stabilizerInclusion T L v) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

theorem hereditaryGroupCombination_of_groupCombination (h : GroupCombination.{u}) :
    HereditaryGroupCombination.{u} := by
  intro G _ T hG hv L
  refine (h L (T.restrict L) fun v => ?_).2
    (isLocallyIndicable_of_injective L.subtype L.subtype_injective hG)
  exact isHughesFreeEmbeddable_of_mulEquiv
    (MonoidHom.ofInjective (stabilizerInclusion_injective T L v)).symm
    (hv v (stabilizerInclusion T L v).range)

theorem hereditaryGroupCombination_of_graphCombination (h : GraphCombination.{u}) :
    HereditaryGroupCombination.{u} :=
  hereditaryGroupCombination_of_groupCombination (groupCombination_of_graphCombination h)

end B0192
