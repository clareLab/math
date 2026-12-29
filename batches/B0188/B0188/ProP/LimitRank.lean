module

public import B0188.Statements.Auxiliary
public import B0188.ProP.BlockRank
public import B0183.ProP.NoetherianApproximation

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R]

theorem normalizedRank_sylvester (U : OpenNormalSubgroup G) :
    IsSylvesterMatrixRank (S := LocalizedGroupAlgebra G R) (fun {_ _} A => normalizedRank A U) := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  refine ⟨?_, ?_, ?_, ?_, fun {_ _ _ _} A D => normalizedRank_diagonal A D U,
    fun {_ _ _ _} A B D => normalizedRank_triangular A B D U⟩
  · intro a b A
    unfold normalizedRank
    positivity
  · intro a b
    have hz : quotientMatrix (0 : Mat (LocalizedGroupAlgebra G R) a b) U = 0 := by
      ext
      simp [quotientMatrix]
    simp [normalizedRank, quotientRank, hz]
  · intro a
    have he : quotientMatrix (1 : Mat (LocalizedGroupAlgebra G R) a a) U = 1 := by
      ext ⟨i, g⟩ ⟨j, h⟩
      by_cases hij : i = j <;>
        simp [quotientMatrix, Matrix.one_apply, hij, MonoidAlgebra.one_def, Finsupp.single_apply,
          mul_inv_eq_one, Prod.ext_iff, eq_comm (a := (1 : GroupQuotient U))]
    have hc : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    dsimp only [normalizedRank, quotientRank]
    rw [he, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, hc, Nat.cast_mul,
      mul_div_cancel_right₀ _ (by positivity)]
  · intro a b c A B
    dsimp only [normalizedRank, quotientRank]
    rw [quotientMatrix_mul]
    exact le_min (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _))
      (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)) (Nat.cast_nonneg _))

theorem isSylvesterMatrixRank_of_rankLimit (ch : SeparatingChain G)
    (r : ∀ {a b : ℕ}, Mat (LocalizedGroupAlgebra G R) a b → ℝ)
    (hr : ∀ {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b), RankLimit A (r A)) :
    IsSylvesterMatrixRank @r := by
  have h := fun n => normalizedRank_sylvester (R := R) (ch.subgroup n)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b A
    exact ge_of_tendsto (hr A ch) (Eventually.of_forall fun i => (h i).1 A)
  · intro a b
    refine tendsto_nhds_unique (hr _ ch) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i => ((h i).2.1 a b).symm
  · intro a
    refine tendsto_nhds_unique (hr _ ch) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i => ((h i).2.2.1 a).symm
  · intro a b c A B
    apply le_of_tendsto_of_tendsto (hr _ ch) ((hr A ch).min (hr B ch))
    exact Eventually.of_forall fun i => (h i).2.2.2.1 A B
  · intro a b c d A D
    refine tendsto_nhds_unique (hr _ ch) (((hr A ch).add (hr D ch)).congr' ?_)
    exact Eventually.of_forall fun i => (normalizedRank_diagonal A D _).symm
  · intro a b c d A B D
    apply le_of_tendsto_of_tendsto ((hr A ch).add (hr D ch)) (hr _ ch)
    exact Eventually.of_forall fun i => normalizedRank_triangular A B D _

theorem exists_integral_sylvesterMatrixRank [T2Space G] {p : ℕ} [Fact p.Prime]
    [IsLocalRing R] [IsNoetherianRing R] [CharP (ResidueField R) p]
    (hG : IsProPGroup p G) {X : Type w} (b : FreeProPBasis p G X) (ch : SeparatingChain G) :
    ∃ r : ∀ {m n : ℕ}, Mat (LocalizedGroupAlgebra G R) m n → ℕ,
      IsSylvesterMatrixRank (S := LocalizedGroupAlgebra G R) (fun {_ _} A => r A) ∧
      ∀ {m n : ℕ} (A : Mat (LocalizedGroupAlgebra G R) m n),
        RankLimit A (r A) ∧ QuotientRankBound A (r A) := by
  choose r hr using fun (m n : ℕ) (A : Mat (LocalizedGroupAlgebra G R) m n) =>
    noetherianFreeApproximation p R G hG X b A
  exact ⟨fun {_ _} A => r _ _ A, isSylvesterMatrixRank_of_rankLimit ch
    (fun {_ _} A => (r _ _ A : ℝ)) (fun {_ _} A => (hr _ _ A).1), fun {_ _} A => hr _ _ A⟩

end B0188
