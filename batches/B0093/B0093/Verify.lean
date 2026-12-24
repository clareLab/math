module

public import B0093.Minimax
public import B0093.Clairvoyant
public import B0093.Index.MinimumSize
public import B0093.Index.IndexSizeBound
public import B0093.Index.BlockParity
public import B0093.Statements.Main

public section

namespace B0093

theorem R0216 : Statements.MemorylessMinimax := by
  intro K _ _
  refine ⟨fun T => memorylessMinimax T, ?_⟩
  obtain ⟨O, hO, hbound⟩ := memorylessUpperBound (K := K)
  refine ⟨O, hO, fun F σ => ?_⟩
  obtain ⟨k, hk, hle⟩ := hbound F σ
  exact hle.trans (harmonicBound_le_minimaxValue _ _ _ hk)

theorem R0217 : Statements.ClairvoyantOptimum := by
  intro K _ _
  refine ⟨fun σ => ⟨clairvoyantOptimalCost σ, fun C hC => ?_⟩,
    fun L hL => clairvoyantDeletions L hL⟩
  exact clairvoyantValue_le_clairvoyantQueries C σ [] Finset.univ ∅ fun X _ => hC (∅ ∪ X)

theorem R0218 : Statements.ComplementCharacterisation :=
  fun _ _ _ d q c => complementCharacterisation d q c

theorem R0219 : Statements.MinimumIndexSize :=
  ⟨fun _ _ _ d q hN => minimumIndexSize d q hN,
    fun _ _ _ _ _ d q n c p hp hS hqd hN => minimumIndexStructure d q n c p hp hS hqd hN⟩

theorem R0220 : Statements.IndexSizeWithoutComplement := by
  intro I S _ _ _ d q c p hp
  refine ⟨fun D U hD hUD t => indexSizeBound d q c p hp D U hD hUD t, fun t hN => ?_⟩
  rcases le_or_gt q d with hqd | hqd
  · exact indexSizeWithoutComplement d q t c p hp hqd hN
  · rw [Nat.sub_eq_zero_of_le hqd.le, zero_mul, pow_zero]
    exact Fintype.card_pos_iff.mpr ⟨c ∅⟩

theorem R0221 : Statements.ProbeLimitedIndexSize := by
  intro I _ _
  refine ⟨fun S _ d q r c p hp hqd =>
    ⟨fun t ht => probeLimitedIndexSize_bound d q r t c p hp hqd ht,
      fun hS W hW => (twoStateProbeBound d q r c p hp hS hqd W hW).1⟩,
    fun d b r hd hN => blockParityScheme d b r hd hN, fun b r => singlePositionCriterion b r⟩

#print axioms R0216
#print axioms R0217
#print axioms R0218
#print axioms R0219
#print axioms R0220
#print axioms R0221

end B0093
