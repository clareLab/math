module

public import B0192.CrossedProduct.CyclicKernel
public import B0192.CrossedProduct.FoxResolution
public import B0192.CrossedProduct.FiniteIndexTransfer
public import B0192.CrossedProduct.Transfer

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {ι G k : Type u} [Group G] [Field k]

theorem isLeftCoherent_oneRelator_subgroup (p : FreeGroup ι →* G)
    (hs : Function.Surjective p) (w : FreeGroup ι) (hp : p.ker = Subgroup.normalClosure {w})
    (hg : IsLocallyIndicable G) (H : Subgroup G) [H.Normal]
    (he : (groupAlgebra k H).HasHughesFree ⊤) : IsLeftCoherent (MonoidAlgebra k H) := by
  let b := Finsupp.basisSingleOne (ι := ι) (R := MonoidAlgebra k G)
  obtain ⟨δ, d, _, _, _, hδ, hd⟩ := exists_power_boundary p b hs
    (w := w) (n := 1) (by rwa [pow_one])
  exact isLeftCoherent_of_cyclic_kernel H he b δ hδ hg _ hd

theorem isCoherent_oneRelator_of_isHughesFreeEmbeddable (k : Type u) [Field k]
    (p : FreeGroup ι →* G) (hs : Function.Surjective p) (w : FreeGroup ι)
    (hp : p.ker = Subgroup.normalClosure {w}) (he : IsHughesFreeEmbeddable G) :
    IsCoherent (MonoidAlgebra k G) := by
  let H := (⊤ : Subgroup G)
  have hh := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv.symm he
  apply isCoherent_groupAlgebra_of_left
  apply isLeftCoherent_groupAlgebra_of_finiteIndex H
  exact isLeftCoherent_oneRelator_subgroup p hs w hp he.1 H (hh.2 k _)

theorem oneRelatorCoherence_of_embedding (k : Type u) [Field k] (w : FreeGroup ι)
    (he : IsHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {w})) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {w})) :=
  isCoherent_oneRelator_of_isHughesFreeEmbeddable k (QuotientGroup.mk' _)
    QuotientGroup.mk_surjective w (QuotientGroup.ker_mk' _) he

end B0192
