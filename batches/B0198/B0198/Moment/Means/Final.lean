module

public import B0198.Moment.Means.Rows
public import B0198.Moment.Means.RayModulusNorm
public import B0198.Moment.Means.PhaseSums

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem rowCharacters (hrec : B0198.Moment.Local.BinaryCupReciprocity)
    (htame : B0198.Moment.Local.TameCupError) (hsec : B0198.Moment.Local.SectionFamilies)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) : RowCharacters := by
  intro D d
  refine ⟨fun p q p' q' l l' m m' hp hq hp' hq' hpq hpq' hp'q hp'q' hl hl' hm hm' hD hM =>
      row_reversal hrec htame hsec hbig d p q p' q' l l' m m' hp hq hp' hq' hpq hpq' hp'q hp'q'
        hl hl' hm hm' hD hM,
    fun p q lp lq mp mq hp _ _ hlp hlq hmp hmq =>
      row_character hsec hbig d p q lp lq mp mq hp hlp hlq hmp hmq, ?_⟩
  obtain ⟨C, hC⟩ := rayModulus_norm_le D.F (enlargedSet D)
  refine ⟨C, ?_⟩
  intro T _ _ _ p Z _ hZ
  exact hC T p Z hZ

end B0198.Moment.Means
