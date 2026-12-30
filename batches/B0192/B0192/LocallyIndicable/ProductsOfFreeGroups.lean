module

public import B0192.LocallyIndicable.AbelianEdges
public import B0192.GraphRing.FreeQuotient
public import B0192.CrossedProduct.ExtensionClosure
public import B0192.Descent.FreeProduct

@[expose] public section

namespace B0192

open MulAction

universe u

variable {G H K : Type u} [Group G] [Group H] [DivisionRing K]

namespace EmbedsInProductOfFreeGroups

theorem of_injective (hg : EmbedsInProductOfFreeGroups G) (f : H →* G)
    (hi : Function.Injective f) : EmbedsInProductOfFreeGroups H := by
  obtain ⟨ι, κ, p, hp⟩ := hg
  exact ⟨ι, κ, p.comp f, hp.comp hi⟩

theorem of_equiv (e : G ≃* H) (hg : EmbedsInProductOfFreeGroups G) :
    EmbedsInProductOfFreeGroups H := hg.of_injective e.symm.toMonoidHom e.symm.injective

theorem residuallyFree (hg : EmbedsInProductOfFreeGroups G) : IsResiduallyFree G := by
  obtain ⟨ι, κ, f, hf⟩ := hg
  intro g h
  by_cases hg' : (f g).1 = 1
  · refine ⟨κ, (MonoidHom.snd _ _).comp f, fun he => h (hf ?_)⟩
    rw [map_one]
    exact Prod.ext hg' he
  exact ⟨ι, (MonoidHom.fst _ _).comp f, hg'⟩

theorem hereditarily_embeddable (hg : EmbedsInProductOfFreeGroups G) :
    IsHereditarilyHughesFreeEmbeddable G := by
  obtain ⟨ι, κ, f, hf⟩ := hg
  let p := (MonoidHom.fst (FreeGroup ι) (FreeGroup κ)).comp f
  let i := ((MonoidHom.snd (FreeGroup ι) (FreeGroup κ)).comp f).comp p.ker.subtype
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (hf (Prod.ext (show (f x.val).1 = (f y.val).1 from
      (MonoidHom.mem_ker.mp x.2).trans (MonoidHom.mem_ker.mp y.2).symm) he))
  exact isHereditarilyHughesFreeEmbeddable_of_free_quotient p
    (isHereditarilyHughesFreeEmbeddable_of_injective i hi
      (isHereditarilyHughesFreeEmbeddable_freeGroup κ))

end EmbedsInProductOfFreeGroups

theorem TreeAction.hereditarily_embeddable_of_abelian_edges (T : TreeAction G)
    (hv : ∀ x : T.V, EmbedsInProductOfFreeGroups (stabilizer G x))
    (he : ∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a) :
    IsHereditarilyHughesFreeEmbeddable G :=
  hereditaryGroupCombination G T (T.locallyIndicable_of_abelian_edges
    (fun x => (hv x).residuallyFree) he) (fun x => (hv x).hereditarily_embeddable)

theorem TreeAction.linnell_of_abelian_edges (T : TreeAction G)
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (ht : IsTorsionFreeGroup G)
    (hv : ∀ x : T.V, IsResiduallyFree (stabilizer N x))
    (he : ∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer N x ⊓ stabilizer N y), a * b = b * a)
    (hl : ∀ x : T.V, HasLinnellDivisionRings K (stabilizer G x)) :
    HasLinnellDivisionRings K G := by
  have hn := (T.restrict N).locallyIndicable_of_abelian_edges hv he
  intro X
  have hh (x : T.V) : ∃ t : DivRep (X.sub (stabilizer G x)), X.IsLinnell _ t := by
    obtain ⟨i, hi, _⟩ := hl x (X.restrict _)
    exact ⟨_, X.isLinnell_of_restrict _ hi⟩
  choose i hi using hh
  exact (graphDescent G K T N X i ht hn hi).1

end B0192
