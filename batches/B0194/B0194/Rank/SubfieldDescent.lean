module

public import B0194.Rank.SubfieldDouble

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix

universe u v

variable {G H : Type u} [Group G] [Group H] {k : Subfield ℂ}
  {i : H →* G} (hi : Function.Injective i)
  {J : Subgroup (GroupDouble i)} (hj : J ≤ (doubleMap i false).range)
  (hm : RelativelyMaximal k (GroupDouble i) J)
  {ι κ μ : Type v} [Fintype ι] [Fintype κ] [Fintype μ]

include hi hj hm

theorem RelativelyMaximal.exists_incidenceCost_lt
    (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix ι μ (MonoidAlgebra k G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, IsPPOver k Y ∧
      incidenceCost hi (A.map (toComplexHom k G)) (B.map (toComplexHom k G)) Y <
        vnRank (stackedMatrix (doubleMap i false) (doubleMap i true)
          (A.map (toComplexHom k G)) (B.map (toComplexHom k G))) + ε := by
  let a := (Fintype.equivFin ι).symm
  let b := (Fintype.equivFin κ).symm
  let c := (Fintype.equivFin μ).symm
  let P := A.map (toComplexHom k G)
  let Q := B.map (toComplexHom k G)
  obtain ⟨Y, hy, hl⟩ := triangularSubring.exists_dimDist_lt_tau hi hj hm
    (A.submatrix a b) (B.submatrix a c) ε hε
  have hh := incidenceCost_sub_vnRank hi (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) (P.submatrix a b) (Q.submatrix a c) Y
  have ht : incidenceCost hi (P.submatrix a b) (Q.submatrix a c) Y <
      vnRank (stackedMatrix (doubleMap i false) (doubleMap i true) (P.submatrix a b)
        (Q.submatrix a c)) + ε := by
    rw [← sub_lt_iff_lt_add', hh, sub_lt_iff_lt_add']
    exact hl
  obtain ⟨α, β, _, _, C, D, rfl⟩ := hy
  let d : ULift.{v} α ≃ α := Equiv.ulift
  let e : ULift.{v} β ≃ β := Equiv.ulift
  refine ⟨_, isPPOver_projectedKernel (C.submatrix d b.symm) (D.submatrix d e), ?_⟩
  have he := incidenceCost_reindex hi (P.submatrix a b) (Q.submatrix a c)
    (C.map (toComplexHom k H)) (D.map (toComplexHom k H)) a.symm b.symm c.symm d e
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at he
  have hs : stackedMatrix (doubleMap i false) (doubleMap i true)
      (P.submatrix a b) (Q.submatrix a c) =
      (stackedMatrix (doubleMap i false) (doubleMap i true) P Q).submatrix
        (Equiv.sumCongr a a) (Equiv.sumCongr b (Equiv.sumCongr c c)) := by
    ext (j | j) (l | (l | l)) <;> rfl
  rw [hs, vnRank_submatrix_equiv, ← he] at ht
  exact ht

theorem RelativelyMaximal.exists_dimDist_lt {X : InvariantSubspace κ G}
    (hx : PPClosureOver k X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, IsPPOver k Y ∧ dimDist dim X (induced hi Y) <
      intersectionDefect (doubleMap_injective i hi false)
        (doubleMap_injective i hi true) X + ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨P, hp, hp'⟩ := hx _ he
  obtain ⟨ι, μ, _, _, A, B, rfl⟩ := hp
  obtain ⟨Y, hy, hy'⟩ := hm.exists_incidenceCost_lt hi hj A B he
  let Z := projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))
  have ht := isDimension.dimDist_triangle X Z (induced hi Y)
  have hu := intersectionDefect_sub_le (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) Z X
  rw [dimDist_comm] at hu
  unfold Z at ht hu
  have hv := incidenceCost_sub_vnRank hi (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) (A.map (toComplexHom k G)) (B.map (toComplexHom k G)) Y
  exact ⟨Y, hy, by linarith⟩

theorem RelativelyMaximal.intersectionDefect_isGLB {X : InvariantSubspace κ G}
    (hx : PPClosureOver k X) :
    IsGLB {r | ∃ Y, IsPPOver k Y ∧ r = dimDist dim X (induced hi Y)}
      (intersectionDefect (doubleMap_injective i hi false) (doubleMap_injective i hi true) X) := by
  constructor
  · rintro _ ⟨Y, _, rfl⟩
    exact intersectionDefect_le hi (doubleMap_injective i hi false) (doubleMap_injective i hi true)
      (doubleMap_agree i) X Y
  · intro r hr
    by_contra! h
    obtain ⟨Y, hy, ht⟩ := hm.exists_dimDist_lt hi hj hx (sub_pos.mpr h)
    have hle : r ≤ dimDist dim X (induced hi Y) := hr ⟨Y, hy, rfl⟩
    linarith

theorem RelativelyMaximal.ppClosureOver_induced_iff (W : InvariantSubspace κ H) :
    PPClosureOver k (induced hi W) ↔ PPClosureOver k W := by
  refine ⟨fun hx ε hε => ?_, fun h => h.induce hi⟩
  obtain ⟨Y, hy, ht⟩ := hm.exists_dimDist_lt hi hj hx hε
  rw [intersectionDefect_induced hi (doubleMap_injective i hi false)
    (doubleMap_injective i hi true) (doubleMap_agree i), zero_add, dimDist_induced] at ht
  exact ⟨Y, hy, ht⟩

theorem RelativelyMaximal.isPPOver_induced_iff {d : ℕ} (hd : RankDenominator H d) (hp : 0 < d)
    (W : InvariantSubspace κ H) : IsPPOver k (induced hi W) ↔ IsPPOver k W :=
  ⟨fun hx => ((hm.ppClosureOver_induced_iff hi hj W).mp hx.closure).isPPOver hd hp,
    fun hx => hx.induce hi⟩

end B0194
