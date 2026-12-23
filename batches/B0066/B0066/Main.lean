module

public import B0066.CharacteristicThree
public import B0066.LargeCharacteristic

@[expose] public section

namespace B0066

open B0055.Statements

theorem quarticRankBound : Statements.QuarticRankBound := by
  intro p n R P T hp hp2 hP hT hPT
  have := Fact.mk hp
  have hPT' : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h) := fun h x =>
    (hPT h x).trans (toCircle_eq_toAddCircle (T h))
  by_cases h3 : p = 3
  · subst h3
    exact exists_factors_char_three n R P T hP hT hPT'
  · exact exists_factors_large_char p n R (hp.five_le_of_ne_two_of_ne_three hp2 h3) P T hT hPT'

end B0066
