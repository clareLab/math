module

public import B0177.Main
public import B0177.MatrixTest.Criterion

public section

namespace B0177

open Matrix PPFormula MatrixTest

universe u

namespace MatrixTest

theorem rankOf_sq_of_dyadic {R : Type u} [Ring R] {p : ℕ} (r : SylvesterRank R)
    (h : let X := level R p
         let J := dyadic R p 0
         let K := dyadic R p 1
         r.rank (concatCols (J * X) (K * X)) ≤ r.rank X + r.rank (X ^ 2) +
           2 * r.rank ((X + 1) * J - J * X) + 2 * r.rank ((X + 1) * K - K * X)) :
    r.rankOf ((p : R) ^ 2) = r.rankOf (p : R) := by
  have hp : 0 < size p := by
    unfold size
    have : 2 ≤ 2 ^ (p + 1) := Nat.le_self_pow (by omega) 2
    omega
  have he := dim_le_of_implies r (projection hp)
  unfold mapFun at he
  replace he := he.trans (dim_map_le r _ _)
  rw [dim_kerSmul_inf_rangeSmul, dim_intersection] at he
  have hk := dim_le_of_implies r (joint_kernel (p := p))
  rw [dim_bot] at hk
  have hj := dim_eq_kernel_add_map r (fromCols (dyadic R p 0) (dyadic R p 1))
    ((image (level R p)).prod (image (level R p)))
  rw [dim_prod, dim_image, dim_fromCols] at hj
  have hh := h
  change r.rank (concatCols (dyadic R p 0 * level R p) (dyadic R p 1 * level R p)) ≤
    r.rank (level R p) + r.rank (level R p ^ 2) +
      2 * r.rank ((level R p + 1) * dyadic R p 0 - dyadic R p 0 * level R p) +
      2 * r.rank ((level R p + 1) * dyadic R p 1 - dyadic R p 1 * level R p) at hh
  rw [dyadic_commute (by decide : 0 ≤ 1), dyadic_commute le_rfl, sub_self, sub_self,
    r.rank_zero] at hh
  exact le_antisymm (by rw [pow_two]; exact r.rankOf_mul_le _ _) (by linarith)

end MatrixTest

theorem matrixInequality : Statements.MatrixInequality.{u} := by
  constructor
  · intro R _ r
    refine ⟨⟨fun h => h.satisfiesMatrixTest, fun h => ?_⟩,
      ⟨fun h p _ => h.satisfiesMatrixTest (size p) (level R p) (dyadic R p 0) (dyadic R p 1),
        fun h => ?_⟩⟩
    · obtain ⟨U, _, s, f, hu, _, hf⟩ := (regularRankMatrixTest R r).mpr h
      exact ⟨U, inferInstance, s, f, hu, hf⟩
    · exact isRegular_of_rankOf_sq_eq R r fun p hp => rankOf_sq_of_dyadic r (h p hp)
  · intro p hp
    obtain ⟨r, hr, hl⟩ := matrixTest_sharpSize p hp
    have hn : ¬ r.SatisfiesMatrixTest (2 ^ (p + 1) - 1) := hl.1
    exact ⟨r, hr, fun h => hn (h.satisfiesMatrixTest _), hl⟩

end B0177
