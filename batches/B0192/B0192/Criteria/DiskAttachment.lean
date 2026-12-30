module

public import B0192.Complex.EdgeDeletion
public import B0192.CrossedProduct.CoherenceReduction
public import B0192.GraphRing.Relators.Theorems
public import B0192.Tree.RelatorEquiv

public section

namespace B0192.PolygonalComplex

universe u

variable {X : PolygonalComplex.{u}}

theorem coherent_presentation_insert (S : Set X.D) (d : X.D) {ι : Type u}
    (e : X.Presentation S ≃* FreeGroup ι) (k : Type u) [Field k] :
    IsCoherent (MonoidAlgebra k (X.Presentation (insert d S))) := by
  let w := X.projection S (X.boundary d).word
  obtain ⟨a⟩ := X.exists_equiv_delete_disk S d
  obtain ⟨b, _, _, _⟩ := exists_equiv_relator e w
  let f := a.symm.trans b
  exact isCoherent_groupAlgebra_of_left k
    (isLeftCoherent_groupAlgebra_of_injective f.toMonoidHom f.injective
      (oneRelatorCoherence ι k (e w)).1)

theorem free_presentation_of_section (S : Set X.D)
    (r : FreeGroup X.E →* FreeGroup X.E) (hr : ∀ a ∈ S, r (X.boundary a).word = 1)
    (he : ∀ e, X.projection S (r (FreeGroup.of e)) = X.projection S (FreeGroup.of e)) :
    ∃ ι : Type u, Nonempty (X.Presentation S ≃* FreeGroup ι) := by
  obtain ⟨s, hs⟩ := projection_lift (X := X) (S := S) r hr
  have hh : Function.LeftInverse (X.projection S) s := by
    intro g
    obtain ⟨w, rfl⟩ := X.projection_surjective S g
    rw [hs]
    have h : (X.projection S).comp r = X.projection S := FreeGroup.ext_hom _ _ he
    exact DFunLike.congr_fun h w
  have hi : Function.Injective s := hh.injective
  have : IsFreeGroup (X.Presentation S) :=
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hi).symm
  exact ⟨_, ⟨(IsFreeGroup.mulEquiv (X.Presentation S)).symm⟩⟩

end B0192.PolygonalComplex
