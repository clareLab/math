module

public import B0194.Rank.SeparableSupport

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {ι H G : Type u} [Group H] [Group G] [Fintype ι]
  {i : H →* G} (hi : Function.Injective i)

theorem isSeparableSubgroup_of_finiteIndex (K : Subgroup G) [K.FiniteIndex] :
    IsSeparableSubgroup K := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun h => h.1
  · exact iInf_le_of_le K (iInf_le _ ⟨le_rfl, inferInstance⟩)

theorem selection_subgroup_finiteIndex (K : Subgroup G) [K.FiniteIndex]
    (W : InvariantSubspace ι K) (t : ℝ) :
    selection (induced K.subtype_injective W) t = induced K.subtype_injective (selection W t) := by
  let Z := selection (induced K.subtype_injective W) t
  let Y := restrictedSpace K.subtype_injective Z
  have hs : IsSeparableSubgroup K.subtype.range := by
    rw [K.range_subtype]
    exact isSeparableSubgroup_of_finiteIndex _
  have he : induced K.subtype_injective Y = Z := selection_induced_separable _ hs W t
  have hy : PPClosure Y := (ppClosure_induced_finiteIndex K Y).mp (by
    rw [he]
    exact selection_mem _ _)
  rw [selection_induced_le K.subtype_injective W t Y hy he]
  exact he.symm

theorem selection_induced_finiteIndex [i.range.FiniteIndex]
    (W : InvariantSubspace ι H) (t : ℝ) :
    selection (induced hi W) t = induced hi (selection W t) := by
  let e : H ≃* i.range :=
    MulEquiv.ofBijective i.rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have he (X : InvariantSubspace ι H) : induced hi X =
      induced i.range.subtype_injective (induced (φ := e.toMonoidHom) e.injective X) := by
    exact (induced_induced (φ := e.toMonoidHom) (ψ := i.range.subtype)
      e.injective i.range.subtype_injective X).symm
  rw [he W, he (selection W t), selection_subgroup_finiteIndex, selection_equiv]

end B0194
