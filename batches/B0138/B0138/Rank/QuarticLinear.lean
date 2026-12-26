module

public import B0138.Rank.Elimination

@[expose] public section

namespace B0138

theorem largeFieldLinearRankBound :
    LargeFieldLinearRankBound (max 16 ((48 * denseConst 3) ^ 2)) (2 * (18 * denseConst 3)) := by
  refine largeFieldLinearRankBound_of_halving _ (18 * denseConst 3)
    ((show 9 ≤ 16 by norm_num).trans (le_max_left _ _))
    fun K _ _ _ n T r hq hT hr hTr => ?_
  obtain ⟨T', h1, h2⟩ := exists_halving (K := K) (denseConst 3) hq
    (fun T r hr hTr => exists_system_rank_fibreMatrix_le T hr hTr)
    (fun T Γ β hq3 hΓ0 hrank => exists_schurCorrection T Γ β hq3 hΓ0 hrank)
    (fun S Γ t m hm hmq ht hΓ0 hrank => exists_elimination S Γ t m hm hmq ht hΓ0 hrank)
    T r hT hr hTr
  refine ⟨T', h1, ?_⟩
  push_cast
  exact h2

theorem quarticLinearRankBound : QuarticLinearRankBound :=
  quarticLinearRankBound_of_large (le_max_of_le_left (by norm_num)) largeFieldLinearRankBound

end B0138
