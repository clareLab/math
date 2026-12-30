module

public import B0194.Rank.LocalSelection
public import B0194.Rank.ProjectedSolutions

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {G H ι : Type u} [Group G] [Group H] [Fintype ι]

theorem VirtuallyLocallyIndicable.denominator (hv : VirtuallyLocallyIndicable G) :
    ∃ d : ℕ, 0 < d ∧ RankDenominator G d := by
  obtain ⟨L, _, hl⟩ := hv
  exact ⟨1 * L.index, Nat.mul_pos zero_lt_one L.index_pos,
    RankDenominator.of_finiteIndex L hl.integralRanks.denominator⟩

theorem isPP_of_local {i : H →* G} (hi : Function.Injective i)
    (hp : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)
    (W : InvariantSubspace ι H) (hw : IsPP (induced hi W)) : IsPP W := by
  obtain ⟨L, hl, Y, hy, he⟩ := hw.exists_subgroup (fun L => VirtuallyLocallyIndicable L) hp
  let J := L.comap i
  let Z := restrictedSpace J.subtype_injective W
  have hz : induced (comapInclusion_injective hi L) Z = Y := by
    unfold Z J
    rw [← restrictedSpace_induced hi L W, ← he, restrictedSpace_induced_self]
  have hc := hl.reflects_ppClosure (comapInclusion_injective hi L) Z (by
    rw [hz]
    exact hy.closure)
  obtain ⟨d, hd, hr⟩ := hl.denominator
  have hZ := hc.isPP (hr.comap _ (comapInclusion_injective hi L)) hd
  have h : W = induced J.subtype_injective Z := by
    apply induced_injective hi
    rw [← he, ← hz, induced_induced, induced_induced]
    rfl
  rw [h]
  exact hZ.induce _

theorem isProjectedSolution_induced_iff {i : H →* G} (hi : Function.Injective i)
    (hp : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)
    (W : InvariantSubspace ι H) :
    IsProjectedSolution (induced hi W).1 ↔ IsProjectedSolution W.1 := by
  rw [isProjectedSolution_iff, isProjectedSolution_iff]
  exact ⟨isPP_of_local hi hp W, fun h => h.induce hi⟩

end B0194
