module

public import B0192.GraphRing.Relators.Theorems
public import B0192.CrossedProduct.PowerSubgroup
public import B0192.CrossedProduct.AmalgamPower
public import B0192.Tree.RootOrder

public section

namespace B0192

universe u

theorem exactRootOrder : ExactRootOrder.{u} := by
  intro ι w hw n hn
  exact finite_quotient_power_relator hw hn

theorem productBasis : ProductBasis.{u} := by
  intro A B _ _ w ha hb hl hr hp
  exact (oneRelatorProduct_relativeCombination_and_basis ha hb
    (w := w) ⟨hl, hr⟩ (by rintro ⟨z, n, hn, he⟩; exact hp z n hn he)).2

theorem poweredProductSubgroups : PoweredProductSubgroups.{u} := by
  intro A B _ _ w ha hb hl hr hp n hn H
  have ha' := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)).1
  have hb' := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hb ⊤)).1
  obtain ⟨s, e, hs, he⟩ := productBasis A B w ha' hb' hl hr hp
  exact hereditarily_embeddable_power_subgroup_iff hn e
    (fun g => isConj_iff.mpr ⟨s g, (he g).symm⟩) (conjugate_basis_orbit s e hs he)
    (oneRelatorProductHereditary A B w ha hb hl hr hp) H


end B0192
