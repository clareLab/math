module

public import B0188.ProP.RegularImage
public import B0183.ProP.RestrictionRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Matrix

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {k : Type u} [Field k]
  {a b : ℕ}

theorem isUnit_of_quotientEvaluation (A : Mat (completedGroupAlgebra G k) b b)
    (h : ∀ U, IsUnit (A.map (quotientEvaluation k U))) : IsUnit A := by
  let B := fun U => (↑((h U).unit⁻¹) : Mat (MonoidAlgebra k (GroupQuotient U)) b b)
  have hl (U) : B U * A.map (quotientEvaluation k U) = 1 := (h U).unit.inv_val
  have hr (U) : A.map (quotientEvaluation k U) * B U = 1 := (h U).unit.val_inv
  have he (U V : OpenNormalSubgroup G) (hu : U ≤ V) :
      (B U).map (quotientAlgebraMap k hu) = B V := by
    have hc : (A.map (quotientEvaluation k U)).map (quotientAlgebraMap k hu) =
        A.map (quotientEvaluation k V) := Matrix.ext fun i j => (A i j).property U V hu
    have hh := congrArg (fun M => M.map (quotientAlgebraMap k hu)) (hl U)
    rw [Matrix.map_mul, hc, Matrix.map_one _ (map_zero _) (map_one _)] at hh
    exact left_inv_eq_right_inv hh (hr V)
  let X : Mat (completedGroupAlgebra G k) b b := Matrix.of fun i j =>
    ⟨fun U => B U i j, fun U V hu => congrFun (congrFun (he U V hu) i) j⟩
  have ext' (M : Mat (completedGroupAlgebra G k) b b)
      (hm : ∀ U, M.map (quotientEvaluation k U) = 1) : M = 1 := by
    refine Matrix.ext fun i j => Subtype.ext (funext fun U => ?_)
    have hh : M.map (quotientEvaluation k U) =
        (1 : Mat (completedGroupAlgebra G k) b b).map (quotientEvaluation k U) := by
      rw [hm, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun hh i) j
  refine ⟨⟨A, X, ext' _ fun U => ?_, ext' _ fun U => ?_⟩, rfl⟩
  · rw [Matrix.map_mul]
    exact hr U
  · rw [Matrix.map_mul]
    exact hl U

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {p : ℕ} [Fact p.Prime] [CharP k p] (hG : IsProPGroup p G)
  (U : OpenNormalSubgroup G) [Fintype (GroupQuotient U)]

omit [T2Space G] [CharP k p] in
theorem quotientRank_of_field (A : Mat (completedGroupAlgebra G k) a b) :
    quotientRank (A.map (toLocalization G k)) U =
      (regularMatrix (A.map (quotientEvaluation k U))).rank := by
  rw [quotientRank_regularMatrix, regularMatrix_map]
  let φ := algebraMap k (FractionRing k)
  exact le_antisymm (rank_map_le_of_injective φ (RingHom.id _) Function.injective_id _)
    (rank_map_le_of_injective (RingHom.id _) φ φ.injective _)

include hG in
theorem isUnit_of_quotientRank (A : Mat (completedGroupAlgebra G k) a b)
    (E : Mat (completedGroupAlgebra G k) b b)
    (ha : b * U.toSubgroup.index < quotientRank (A.map (toLocalization G k)) U +
      U.toSubgroup.index)
    (he : quotientRank (A.map (toLocalization G k)) U ≤
      quotientRank ((A * E).map (toLocalization G k)) U) : IsUnit E := by
  let W : OpenNormalSubgroup G := ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩
  have hw (V : OpenNormalSubgroup G) : V ≤ W := fun _ _ => Subgroup.mem_top _
  have : Subsingleton (GroupQuotient W) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  let _ := Fintype.ofFinite (GroupQuotient W)
  have hc : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [quotientRank_of_field, hc] at ha
  rw [quotientRank_of_field, quotientRank_of_field, Matrix.map_mul] at he
  obtain ⟨Y, hy⟩ := exists_map_rightInverse_of_rank (hG.isPGroup_quotient U)
    (quotientHom (hw U)) _ _ ha he
  have hm (V : OpenNormalSubgroup G) : (E.map (quotientEvaluation k V)).map
      (mapDomainAlgHom k k (quotientHom (hw V))) = E.map (quotientEvaluation k W) :=
    Matrix.ext fun i j => (E i j).property V W (hw V)
  rw [hm] at hy
  apply isUnit_of_quotientEvaluation
  intro V
  let _ := Fintype.ofFinite (GroupQuotient V)
  exact isUnit_of_map_rightInverse (hG.isPGroup_quotient V) (quotientHom (hw V)) _ Y
    (by rw [hm, hy])

end B0188
