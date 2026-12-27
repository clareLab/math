module

public import B0099.Jordan.Reindex
public import B0099.PartialShift.Filtration
public import B0099.PartialShift.Stability
public import B0099.Statements.Main

@[expose] public section

namespace B0099

open B0044 (partialMapMatrix)

universe u

theorem secondShift_matrix_eq (K L : ℕ) (F : Type*) [Field F] :
    (Matrix.of fun p q : Fin (2 * K) × Fin L => if p.1 = q.1 ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) then (1 : F)
      else 0) = partialMapMatrix F (secondShift K L) :=
  Matrix.ext fun p q => if_congr (by rw [secondShift_eq_some, Fin.ext_iff]) rfl rfl

theorem firstShift_matrix_eq (K L : ℕ) (F : Type*) [Field F] :
    (Matrix.of fun p q : Fin (2 * K) × Fin L =>
      if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then (1 : F) else 0) =
      partialMapMatrix F (firstShift K L) :=
  Matrix.ext fun p q => if_congr (by rw [firstShift_eq_some, Fin.ext_iff]) rfl rfl

theorem commutingPairRankDistance : Statements.CommutingPairRankDistance.{u} := by
  refine ⟨fun K L hK hL F _ => ?_, fun F _ ε δ hε H =>
    ⟨(delta_le_of_stable ε δ hε H).1, (delta_le_of_stable ε δ hε H).2.2.1⟩⟩
  intro A B
  rw [show A = partialMapMatrix F (secondShift K L) from secondShift_matrix_eq K L F,
    show B = partialMapMatrix F (firstShift K L) from firstShift_matrix_eq K L F]
  refine ⟨commutator_rank K L F hK hL, weighted_rank_distance K L F,
    ⟨partialMapMatrix F (truncatedFirstShift K L), secondShift_mul_truncatedFirstShift K L F,
      rank_firstShift_sub_truncatedFirstShift K L F hK⟩,
    ⟨partialMapMatrix F (cyclicSecondShift K L), cyclicSecondShift_mul_firstShift K L F,
      rank_secondShift_sub_cyclicSecondShift K L F hL⟩, fun r => ?_⟩
  intro Ar Br
  exact ⟨commutator_rank_blockDiagonal K L F r hK hL,
    weighted_rank_distance_blockDiagonal K L F r⟩

theorem nilpotentCentralizerDistance : Statements.NilpotentCentralizerDistance.{u} :=
  fun F _ q r hq hr => nilpotent_centralizer_distance F q r hq hr

theorem filtrationCompatibleCommutingPairs :
    Statements.FiltrationCompatibleCommutingPairs.{u} := by
  intro K L hK hL F _ A B
  rw [show A = partialMapMatrix F (secondShift K L) from secondShift_matrix_eq K L F,
    show B = partialMapMatrix F (firstShift K L) from firstShift_matrix_eq K L F]
  refine ⟨fun A' B' hc h => filtration_compatible K L F A' B' hc h,
    ⟨partialMapMatrix F (truncatedFirstShift K L), secondShift_mul_truncatedFirstShift K L F,
      fun p q h => ?_, rank_firstShift_sub_truncatedFirstShift K L F hK⟩,
    partialMapMatrix F (cyclicSecondShift K L), cyclicSecondShift_mul_firstShift K L F,
    fun p q h => ?_, rank_secondShift_sub_cyclicSecondShift K L F hL⟩
  · rw [partialMapMatrix_apply] at h
    by_cases h1 : truncatedFirstShift K L q = some p
    · exact ((truncatedFirstShift_eq_some K L p q).mp h1).1
    · rw [ite_eq_right h1] at h
      exact absurd rfl h
  · rw [partialMapMatrix_apply] at h
    by_cases h1 : cyclicSecondShift K L q = some p
    · exact Fin.ext ((cyclicSecondShift_eq_some K L p q).mp h1).1
    · rw [ite_eq_right h1] at h
      exact absurd rfl h

end B0099
