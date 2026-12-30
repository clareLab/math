module

public import B0194.Rank.OrbitMatrix
public import B0194.Rank.SimultaneousSelection
public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

variable {ι H G : Type*} [Group H] [Group G] [Fintype ι]

theorem isPP_of_finite [Finite H] (X : InvariantSubspace ι H) : IsPP X := by
  have : CompleteSpace X.1 := X.2.1.completeSpace_coe
  let T := X.1.starProjection
  have ht : CommutesWithRightTranslations T := starProjection_commutes _ X.2.2
  obtain ⟨A, ha⟩ := exists_convolution_of_finite_columns T ht fun _ => Set.toFinite _
  have he : mapInv (convolveCLM A) (convolveCLM_commutes A) ⊤ = X := by
    apply le_antisymm
    · rw [mapInv_le_iff, ← ha]
      exact fun x _ => X.1.starProjection_apply_mem x
    · intro x hx
      have hh := map_mem_mapInv (convolveCLM A) (convolveCLM_commutes A)
        (X := ⊤) (x := x) (by rw [val_top]; exact Submodule.mem_top)
      have hA : convolveCLM A x = x := by
        rw [← ha]
        exact Submodule.starProjection_eq_self_iff.mpr hx
      rwa [hA] at hh
  rw [← he]
  exact IsPP.top.map A

theorem selection_nonpos (X : InvariantSubspace ι H) {t : ℝ} (ht : t ≤ 0) :
    selection X t = ⊤ := by
  apply top_unique
  apply le_selection _ _ IsPP.top.closure
  rw [inf_top_eq]
  have h1 := isDimension.mono (inf_le_left : X ⊓ selection X t ≤ X)
  have h2 := isDimension.mono (le_top : selection X t ≤ ⊤)
  linarith [mul_le_mul_of_nonpos_left h2 ht]

theorem selection_gt_one (X : InvariantSubspace ι H) {t : ℝ} (ht : 1 < t) :
    selection X t = ⊥ := by
  have hb : dim (⊥ : InvariantSubspace ι H) = 0 := by rw [dim, val_bot, vnDim_bot]
  have he := objective_le X t IsPP.bot.closure
  rw [inf_bot_eq, hb, mul_zero] at he
  have h := isDimension.mono (inf_le_right : X ⊓ selection X t ≤ selection X t)
  symm
  apply eq_of_le_of_dim_le _ _ bot_le
  rw [hb]
  by_contra! hpos
  linarith [mul_lt_mul_of_pos_right ht hpos]

theorem selection_induced_of_isPP {φ : H →* G} (hi : Function.Injective φ)
    {X : InvariantSubspace ι H} (hx : IsPP X) (t : ℝ) :
    selection (induced hi X) t = induced hi (selection X t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [selection_nonpos _ ht, selection_nonpos _ ht, induced_top]
  rcases lt_trichotomy t 1 with h | rfl | h
  · rw [selection_self (hx.induce hi).closure ht h, selection_self hx.closure ht h]
  · rw [selection_self_one (hx.induce hi).closure, selection_self_one hx.closure]
  · rw [selection_gt_one _ h, selection_gt_one _ h, induced_bot]

end B0194
