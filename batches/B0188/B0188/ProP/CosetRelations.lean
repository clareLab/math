module

public import B0188.ProP.CosetStability
public import B0188.ProP.FiniteQuotient

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H) (ch : SeparatingChain G)
  {T : Mat (completedGroupAlgebra G k) a b}
  {E : Mat (completedGroupAlgebra H k) (a * H.index) (b * H.index)}
  {Z : Mat (completedGroupAlgebra G k) b c}
  {N : Mat (completedGroupAlgebra H k) (b * H.index) (c * H.index)}
  (j : Fin H.index)

theorem IsCosetRestriction.mul (ht : IsCosetRestriction H e T E)
    (hz : IsCosetRestriction H e Z N) : IsCosetRestriction H e (T * Z) (E * N) := by
  intro U hu
  let _ := Fintype.ofFinite (GroupQuotient U)
  rw [Matrix.map_mul, ht U hu, hz U hu, Matrix.map_mul,
    cosetMatrix_mul _ _ (cosetMap_bijective H U e hu)]

omit [CompactSpace G] in
theorem IsCosetRestriction.quotient_zero_of_column (ht : IsCosetRestriction H e T E)
    (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H)
    (hz : (E.submatrix id (fun l => finProdFinEquiv (l, j))).map
      (quotientEvaluation k (subgroupIntersection H U)) = 0) :
    T.map (quotientEvaluation k U) = 0 := by
  refine Matrix.ext fun l m => cosetColumn_injective _ _ (cosetMap_bijective H U e hu) j ?_
  funext i
  have hh := congrFun (congrFun (ht U hu) (finProdFinEquiv (l, i))) (finProdFinEquiv (m, j))
  rw [cosetMatrix_apply] at hh
  refine hh.symm.trans ((congrFun (congrFun hz (finProdFinEquiv (l, i))) m).trans ?_)
  ext
  simp [coeff_cosetEntry]

include ch ho in
theorem IsCosetRestriction.zero_of_column (ht : IsCosetRestriction H e T E)
    (hz : E.submatrix id (fun l => finProdFinEquiv (l, j)) = 0) : E = 0 := by
  refine Matrix.ext fun i l => Subtype.ext (funext fun V => ?_)
  have : T2Space G := hausdorff_of_chain ch
  obtain ⟨U, hu, hv⟩ := exists_subgroupIntersection_le H ho V
  have h := ht.quotient_zero_of_column H e j U hu (by rw [hz]; ext; simp)
  have he := ht U hu
  rw [h] at he
  have hh : (E i l).val (subgroupIntersection H U) = 0 := by
    refine (congrFun (congrFun he i) l).trans ?_
    ext
    simp [cosetMatrix, coeff_cosetEntry]
  rw [← (E i l).property _ V hv, hh, map_zero]
  rfl

variable (P : Mat (completedGroupAlgebra H k) (a * H.index) b)
  (M : Mat (completedGroupAlgebra H k) b (b * H.index))
  (hi : ∀ n, Function.Injective (fun X : Mat (completedGroupAlgebra H k) b n => P * X))
  (ht : IsCosetRestriction H e T (P * M))
  (hp : P = (P * M).submatrix id (fun l => finProdFinEquiv (l, j)))

include hi hp in
omit [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H] in
theorem cosetColumn_identity :
    M.submatrix id (fun l => finProdFinEquiv (l, j)) = 1 := by
  apply hi b
  dsimp only
  rw [Matrix.mul_one]
  exact hp.symm

include hi hp ht ch ho in
theorem cosetColumn_relations (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H)
    (Y : Mat (MonoidAlgebra k (GroupQuotient U)) b c) :
    let V := subgroupIntersection H U
    let L := M.map (quotientEvaluation k V) *
      cosetMatrix (quotientInclusion H U) (cosetRepresentatives H U e) Y
    L.submatrix id (fun l => finProdFinEquiv (l, j)) = 0 → L = 0 := by
  intro V L hl
  obtain ⟨Z, hz⟩ := exists_map_quotientEvaluation U Y
  obtain ⟨N, hn⟩ := exists_cosetRestriction H ho e Z ch
  let s := fun l : Fin c => finProdFinEquiv (l, j)
  let W := (M * N).submatrix id s
  have hh : (M * N).map (quotientEvaluation k V) = L := by
    rw [Matrix.map_mul, hn U hu, hz]
  let I := (1 : Mat (completedGroupAlgebra H k) (b * H.index) (b * H.index)).submatrix
    id (fun l : Fin b => finProdFinEquiv (l, j))
  have hm : M * I = 1 := by
    change (M * (1 : Mat (completedGroupAlgebra H k) (b * H.index) (b * H.index))).submatrix
      id (fun l : Fin b => finProdFinEquiv (l, j)) = _
    rw [Matrix.mul_one]
    exact cosetColumn_identity H j P M hi hp
  obtain ⟨R, D, hd, hw⟩ := exists_cosetMatrix_of_column H ho e ch j (I * W)
  have hd0 : R.map (quotientEvaluation k U) = 0 := by
    apply hd.quotient_zero_of_column H e j U hu
    have hW : W.map (quotientEvaluation k V) = 0 :=
      (congrArg (fun A => A.submatrix id s) hh).trans hl
    rw [← hw, Matrix.map_mul, hW, Matrix.mul_zero]
  have hh' : IsCosetRestriction H e (T * (Z - R)) (P * M * (N - D)) := by
    apply ht.mul H e
    intro I hI
    rw [Matrix.map_sub _ (map_sub _), hn I hI, hd I hI, Matrix.map_sub _ (map_sub _)]
    ext
    simp [cosetMatrix, coeff_cosetEntry]
  have hzero : (P * M * (N - D)).submatrix id s = 0 := by
    have he : M * D.submatrix id s = W := by
      rw [← hw, ← Matrix.mul_assoc, hm, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_sub M]
    change P * ((M * N - M * D).submatrix id s) = 0
    rw [Matrix.submatrix_sub]
    change P * (W - M * D.submatrix id s) = _
    rw [he, sub_self, Matrix.mul_zero]
  have h0 := hh'.zero_of_column H ho e ch j hzero
  rw [Matrix.mul_assoc] at h0
  have h1 := hi _ (show P * (M * (N - D)) = P * 0 by rw [h0, Matrix.mul_zero])
  have hd' := hd U hu
  rw [hd0] at hd'
  have he : D.map (quotientEvaluation k V) = 0 := by
    refine hd'.trans ?_
    ext
    simp [cosetMatrix, coeff_cosetEntry]
  change M * (N - D) = 0 at h1
  have h2 := congrArg (fun A => A.map (quotientEvaluation k V)) h1
  rw [Matrix.mul_sub, Matrix.map_sub _ (map_sub _), hh, Matrix.map_mul, he,
    Matrix.mul_zero, sub_zero] at h2
  exact h2.trans (by ext; simp)

end B0188
