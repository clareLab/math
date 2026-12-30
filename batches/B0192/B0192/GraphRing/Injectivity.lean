module

public import B0192.GraphRing.Cosets

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L : Subgroup G} {D : DivRep (X.sub L)}

theorem injective_of_independentCosets_bot (hi : X.IndependentCosets D ⊥) :
    Function.Injective D.map := by
  refine (injective_iff_map_eq_zero D.map).2 fun x hx => ?_
  obtain ⟨p, hp⟩ := (X.restrict_bijective L).2 x
  dsimp only at hp
  let c := fun a => D.map (X.restrictCoeff L (p a))
  have hc (a) : c a ∈ X.coefficientField D ⊥ :=
    Subfield.subset_closure ⟨_, X.coeff_mem_sub ⊥ (p a), rfl⟩
  have hh := X.sum_eq_zero_of_independentCosets hi p.support id
    (fun a _ b _ h => Subtype.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp h)))
    c (fun a _ => hc a) (by
      rw [← hp, map_finsuppSum] at hx
      simp only [map_mul] at hx
      exact hx)
  rw [← hp]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h0 : p a = 0 := (D.map.comp (X.restrictCoeff L)).injective
    ((hh a ha).trans (map_zero _).symm)
  simp [h0]

end B0192.CrossedProduct
