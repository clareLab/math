module

public import B0036.Marginal
public import B0031.Main

@[expose] public section

namespace B0036

open Matrix Function B0031.Statements B0036.Statements
open scoped ComplexOrder

theorem crossing_marginals : CrossingMarginals := by
  intro κ _ _ a b c d S T haS haT hbS hbT hcT hcS hdS hdT n σ hσ htr hyp
  have h : Distinct a b c d :=
    ⟨ne_of_mem_of_not_mem haT hbT, ne_of_mem_of_not_mem haS hcS, ne_of_mem_of_not_mem haS hdS,
      ne_of_mem_of_not_mem hbS hcS, ne_of_mem_of_not_mem hbS hdS, ne_of_mem_of_not_mem hcT hdT⟩
  obtain ⟨hMS, hDS⟩ :=
    marginal_posSemidef_and_le S σ hcS hdS h.cd hσ (place_cutAB h haS hbS hcS hdS)
  obtain ⟨hMT, hDT⟩ :=
    marginal_posSemidef_and_le T σ hbT hdT h.bd hσ (place_cutAC h haT hcT hbT hdT)
  have hS := marginalOn_posSemidef S hσ
  have hT := marginalOn_posSemidef T hσ
  have hres := B0031.no_simultaneous_smoothing n (σ.submatrix (placeN a b c d) (placeN a b c d))
    (hσ.submatrix _) ((trace_submatrix_le hσ (placeN_injective h)).trans htr) (by
      rcases hyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨purity_le_of_le_submatrix hS (inN_injective S haS hbS h.ab) hMS hDS h1,
          purity_le_of_le_submatrix hT (inN_injective T haT hcT h.ac) hMT hDT h2⟩
      · exact Or.inr
          ⟨posSemidef_smul_one_sub_of_le_submatrix (inN_injective S haS hbS h.ab) hDS h1,
            posSemidef_smul_one_sub_of_le_submatrix (inN_injective T haT hcT h.ac) hDT h2⟩)
  rw [overlap_eq h σ]
  exact hres

end B0036
