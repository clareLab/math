module

public import B0177.Comparison.State
public import B0177.Envelope.Example
public import B0177.Envelope.Involution
public import B0177.Rank.Basic
public import B0177.Length.Example

@[expose] public section

namespace B0177

universe u

theorem rankCondition_iff_sylvesterRank : Criteria.RankConditionIffSylvesterRank.{u} := by
  intro R _
  constructor
  · intro h
    exact exists_sylvesterRank_of_rankCondition
  · rintro ⟨r⟩
    exact r.rankCondition

theorem stablyFinite_sylvesterRank : Criteria.StablyFiniteSylvesterRank.{u} := by
  intro R _ _ _
  exact exists_sylvesterRank_of_rankCondition

theorem projectiveState_extension : Criteria.ProjectiveStateExtension.{u} := by
  intro R _ χ
  exact exists_sylvesterRank_extending_state χ

theorem matrixTest_sharpSize : Criteria.MatrixTestSharpSize := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨lengthRank (ZMod (p ^ 2)), fun m n M => ?_, not_satisfiesMatrixTest_two_pow, ?_⟩
  · rw [lengthRank_rank, Nat.card_zmod, Nat.cast_pow, Real.log_pow]
    norm_num
  · intro n hn
    rw [Set.mem_ofPred_eq, satisfiesMatrixTest_iff] at hn
    simp only [not_forall, not_le] at hn
    obtain ⟨X, J₁, J₂, h⟩ := hn
    exact le_of_defectBound_lt (fun j h0 hj => isUnit_natCast_zmod h0 hj) _ _ _
      (card_fun_zmod n) h

end B0177
