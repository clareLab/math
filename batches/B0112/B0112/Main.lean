module

public import B0112.Residue
public import B0112.SameSize

public section

namespace B0112

universe u

theorem quotientsSameSizeRankStableIff : Statements.QuotientsSameSizeRankStableIff.{u} :=
  fun F _ I => ⟨(representationDimensionsGcd F I).1,
    fun d r P φ hφ hker => sameSizeRankStable_iff_setGcd_le_one F I d r P φ hφ hker⟩

end B0112
