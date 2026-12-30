module

public import B0194.Rank.NearestSubspace
public import B0194.Rank.CosetReflection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {G H ι : Type u} [Group G] [Group H] {i : H →* G} (hi : Function.Injective i)
  (L : Subgroup G) [Fintype ι]

omit [Fintype ι] in
theorem restrictedSpace_induced_self (X : InvariantSubspace ι H) :
    restrictedSpace hi (induced hi X) = X := by
  apply Subtype.ext
  ext x
  change homExtend hi ι x ∈ (induced hi X).1 ↔ x ∈ X.1
  refine ⟨fun h => ?_, homExtend_mem_induced _ X⟩
  have he := homRestrict_mem_of_mem_induced hi X h
  rwa [homRestrict_homExtend] at he

theorem induced_intersection (hl : SelectionInduction L)
    (X : InvariantSubspace ι L) (hx : PPClosure X)
    (Z : InvariantSubspace ι H) (he : induced hi Z = induced L.subtype_injective X) :
    PPClosure Z := by
  let J := L.comap i
  let Y := restrictedSpace J.subtype_injective Z
  have h : induced (comapInclusion_injective hi L) Y = X := by
    unfold Y J
    rw [← restrictedSpace_induced hi L Z, he, restrictedSpace_induced_self]
  have hy : PPClosure Y := hl.reflects (comapInclusion_injective hi L) Y (by rw [h]; exact hx)
  have hz : Z = induced J.subtype_injective Y := by
    apply induced_injective hi
    rw [he, ← h, induced_induced, induced_induced]
    rfl
  rw [hz]
  exact hy.induce _

theorem nearest_subspace_of_injective_endomorphisms (hl : SelectionInduction L)
    (hs : ∀ g ∉ i.range, ∃ ψ : G →* G, Function.Injective ψ ∧ ψ.comp i = i ∧
      g ∉ ψ.range ∧ ∀ l ∈ L, ψ l ∈ L)
    (W : InvariantSubspace ι H) (Y : InvariantSubspace ι L) (hy : PPClosure Y) :
    ∃ Z : InvariantSubspace ι H, PPClosure Z ∧
      dimDist dim W Z ≤ dimDist dim (induced hi W) (induced L.subtype_injective Y) := by
  obtain ⟨X, hx, hm⟩ := exists_greatest_nearest_subspace L.subtype_injective (induced hi W)
  have he : ∃ Z, induced hi Z = induced L.subtype_injective X := by
    refine ⟨_, induced_restrictedSpace hi _ ?_⟩
    intro a b g hg
    obtain ⟨ψ, hp, hf, hn, hL⟩ := hs g hg
    let f := (ψ.comp L.subtype).codRestrict L fun l => hL _ l.property
    have hj : Function.Injective f := fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))
    have hw : induced hp (induced hi W) = induced hi W :=
      (induced_induced hi hp W).trans (induced_congr _ _ hf _)
    have ht : induced L.subtype_injective (induced hj X) =
        induced hp (induced L.subtype_injective X) := by
      rw [induced_induced, induced_induced]
      rfl
    have hq : induced hj X = X := by
      apply eq_of_le_of_dim_le _ _ _ (dim_induced hj X).ge
      apply (hm _ (hx.induce hj)).2
      rw [ht, ← dimDist_induced hp (induced hi W) (induced L.subtype_injective X), hw]
    rw [← hq, ht, starProjection_induced_single, homExtend_apply_of_not_mem hp _ _ hn]
  obtain ⟨Z, hz⟩ := he
  refine ⟨Z, induced_intersection hi L hl X hx Z hz, ?_⟩
  rw [← dimDist_induced hi, hz]
  exact (hm Y hy).1

end B0194
