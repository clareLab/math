module

public import B0194.Rank.CenterInduction
public import B0194.Rank.TranslatedMatrix

@[expose] public noncomputable section

namespace B0194

open Matrix MonoidAlgebra
open scoped Classical

variable {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ] (H : Subgroup G)

theorem exists_coset_expansion (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : G → Matrix ι κ (MonoidAlgebra ℂ H))
    (he : ∀ u a b (h : H), (N u a b).coeff h = (M a b).coeff (h.val * u⁻¹)) :
    ∃ S : Finset G, M = ∑ u ∈ S,
      (N u).map (mapDomain H.subtype) * groupDiagonal κ u⁻¹ := by
  let c : G ⧸ H → G := Quotient.out
  have hc : ∀ x, ((c x : G) : G ⧸ H) = x := QuotientGroup.out_eq'
  let T := Finset.univ.biUnion fun p : ι × κ => (M p.1 p.2).coeff.support
  let S := T.image fun g => c (g⁻¹ : G)
  refine ⟨S, ?_⟩
  ext a b g
  simp only [Matrix.sum_apply, groupDiagonal, mul_diagonal, Matrix.map_apply,
    coeff_sum, Finsupp.finsetSum_apply, coeff_mul_single_apply, inv_inv, mul_one]
  let u := c (g⁻¹ : G)
  have hu : g * u ∈ H := by
    have hh := QuotientGroup.eq.mp (hc (g⁻¹ : G)).symm
    rwa [inv_inv] at hh
  have hz (v : G) (hv : v ∈ S) (hne : v ≠ u) :
      (mapDomain H.subtype (N v a b)).coeff (g * v) = 0 := by
    apply coeff_mapDomain_outside
    rw [Subgroup.range_subtype]
    intro hm
    have ht : ((g⁻¹ : G) : G ⧸ H) = v := QuotientGroup.eq.mpr (by rwa [inv_inv])
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hc] at ht
    exact hne (congrArg c ht.symm)
  have hh : (mapDomain H.subtype (N u a b)).coeff (g * u) = (M a b).coeff g := by
    refine (coeff_mapDomain_injective H.subtype_injective (N u a b) ⟨_, hu⟩).trans ?_
    rw [he]
    simp
  rw [Finset.sum_eq_single u hz, hh]
  intro hn
  rw [hh]
  by_contra hg
  apply hn
  exact Finset.mem_image.mpr ⟨g, Finset.mem_biUnion.mpr
    ⟨(a, b), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hg⟩, rfl⟩

end B0194
