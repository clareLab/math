module

public import B0188.ProP.MatrixUnits
public import B0188.ProP.ResidualSylvester
public import B0188.Rank.ColumnSpace

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Matrix

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b c r : ℕ}

theorem quotientRank_mul_le_left (P : Mat (completedGroupAlgebra G k) a r)
    (Q : Mat (completedGroupAlgebra G k) r b) (U : OpenNormalSubgroup G) :
    quotientRank ((P * Q).map (toLocalization G k)) U ≤
      quotientRank (P.map (toLocalization G k)) U := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  rw [quotientRank_of_field, quotientRank_of_field, Matrix.map_mul, regularMatrix_mul]
  exact rank_mul_le_left _ _

theorem exists_maximal_quotientRank_factorization (A : Mat (completedGroupAlgebra G k) a b)
    (hr : innerRank A = r) (U : OpenNormalSubgroup G) :
    ∃ (P : Mat (completedGroupAlgebra G k) a r) (Q : Mat (completedGroupAlgebra G k) r b),
      A = P * Q ∧ ∀ (T : Mat (completedGroupAlgebra G k) a r) (V), A = T * V →
        quotientRank (T.map (toLocalization G k)) U ≤
          quotientRank (P.map (toLocalization G k)) U := by
  subst r
  let R := fun P : Mat (completedGroupAlgebra G k) a (innerRank A) =>
    quotientRank (P.map (toLocalization G k)) U
  let S := {n : ℕ | ∃ P Q, A = P * Q ∧ R P = n}
  obtain ⟨P, Q, h⟩ := exists_innerRank_factorization A
  have hn : S.Nonempty := ⟨R P, P, Q, h, rfl⟩
  have hb : BddAbove S := by
    let _ := Fintype.ofFinite (GroupQuotient U)
    refine ⟨Fintype.card (Fin a × GroupQuotient U), ?_⟩
    rintro _ ⟨M, _, _, rfl⟩
    unfold R
    rw [quotientRank_of_field]
    exact rank_le_card_height _
  obtain ⟨T, V, ht, he⟩ := Nat.sSup_mem hn hb
  refine ⟨T, V, ht, fun M N hm => ?_⟩
  exact (le_csSup hb (show R M ∈ S from ⟨M, N, hm, rfl⟩)).trans he.ge

variable [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p]
  (hG : IsProPGroup p G) (ch : SeparatingChain G) (hr : HasIntegralApproximation G k)

include hG ch hr in
theorem HasIntegralApproximation.exists_greatest_leftFactor
    (A : Mat (completedGroupAlgebra G k) a b) :
    ∃ (P : Mat (completedGroupAlgebra G k) a (innerRank A))
      (Q : Mat (completedGroupAlgebra G k) (innerRank A) b),
      A = P * Q ∧ (∀ n, Function.Injective
        (fun X : Mat (completedGroupAlgebra G k) (innerRank A) n => P * X)) ∧
      ∀ (T : Mat (completedGroupAlgebra G k) a (innerRank A)) (V), A = T * V →
        ∃ F, T = P * F := by
  obtain ⟨i, hi⟩ := ((tendsto_order.mp (hr A ch)).1 ((innerRank A : ℝ) - 1)
    (sub_lt_self _ zero_lt_one)).exists
  let U := ch.subgroup i
  let _ := Fintype.ofFinite (GroupQuotient U)
  have hc : (0 : ℝ) < U.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    exact_mod_cast Nat.card_pos
  have hlt : innerRank A * U.toSubgroup.index <
      quotientRank (A.map (toLocalization G k)) U + U.toSubgroup.index := by
    have hh := (lt_div_iff₀ hc).mp hi
    rw [sub_mul, one_mul, sub_lt_iff_lt_add] at hh
    exact_mod_cast hh
  obtain ⟨P, Q, hp, hmax⟩ := exists_maximal_quotientRank_factorization A rfl U
  have hs := HasIntegralApproximation.isSylvesterDomain ch hr
  refine ⟨P, Q, hp, fun n => injective_of_full_column_rank hs P
    (innerRank_le_of_leftFactor A P Q hp), fun T V ht => ?_⟩
  obtain ⟨L, E, F, hE, hF⟩ := exists_common_leftFactor hs A rfl P T Q V hp ht
  have hl : A = L * (E * Q) := hp.trans (by rw [hE, Matrix.mul_assoc])
  have hle := hmax L _ hl
  rw [hE] at hle
  have hl' := quotientRank_mul_le_left L (E * Q) U
  rw [← hl] at hl'
  obtain ⟨e, he⟩ := isUnit_of_quotientRank hG U L E
    (hlt.trans_le (Nat.add_le_add_right hl' _)) hle
  refine ⟨e.inv * F, ?_⟩
  rw [hF, hE, ← he, Matrix.mul_assoc, ← Matrix.mul_assoc e.val, Units.val_inv,
    Matrix.one_mul]

end B0188
