module

public import B0034.Matroid
public import B0034.Matrix.Converse
public import B0034.Height.LowerBound

@[expose] public section

namespace B0034

open Finset B0034.Statements

universe u

theorem two_bases_pairing : Statements.TwoBasesPairing.{u} := by
  intro α n M b c hb hc hbc hE hB hC
  obtain ⟨h1, σ, hσ⟩ := (matroidTwoBases hb hc hbc hE hB hC).exists_perm
  rw [matroidTwoBases_numBases] at h1
  refine ⟨h1, σ, fun I => ?_⟩
  have h := hσ I
  rw [matroidTwoBases_ρ, coe_map, Equiv.coe_toEmbedding] at h
  unfold TwoBases.s at h
  rw [matroidTwoBases_numBases] at h
  exact h

theorem few_minors_near_monomial : Statements.FewMinorsNearMonomial.{u} := by
  intro K _ n A
  exact ⟨two_pow_rank_le_minorCount A, exists_monomial_rank_sub_le A,
    fun P b hP h => ⟨le_rank_add_of_rank_sub_le A P hP h, minorCount_le_of_rank_sub_le A P hP h⟩⟩

theorem height_near_monomial : Statements.HeightNearMonomial.{u} := by
  intro K _ _ n A
  have h1 := log_minorCount_div_two_le_graphHeight A
  have h2 : Real.log 2 / 2 * A.rank ≤ Real.log (minorCount A) / 2 := by
    have h3 : Real.log ((2 : ℝ) ^ A.rank) ≤ Real.log (minorCount A) :=
      Real.log_le_log (by positivity) (by exact_mod_cast two_pow_rank_le_minorCount A)
    rw [Real.log_pow] at h3
    linarith
  refine ⟨h1, h2, ?_⟩
  obtain ⟨P, hP, hrank⟩ := exists_monomial_rank_sub_le A
  refine ⟨P, hP, hrank.trans ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : Real.logb 2 (minorCount A) ≤ 2 * graphHeight A / Real.log 2 := by
    rw [← Real.log_div_log, div_le_div_iff_of_pos_right hlog2]
    linarith
  linarith

end B0034
