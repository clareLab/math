module

public import B0194.Rank.AmalgamatedRank

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace MonoidAlgebra Matrix

universe u v w

variable {H G : Type u} [Group H] [Group G] {i : H →* G} (hi : Function.Injective i)
  (hm : IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ (GroupDouble i)) m n) => vnRank A))

include hi hm in
theorem approximatesStackedRank_double_small (κ : Type) [Fintype κ] :
    ApproximatesStackedRank hi (doubleMap i false) (doubleMap i true) κ := by
  obtain ⟨r, _, hgreat, hr⟩ := exists_greatest_doubleRank (k := ℂ) i (vnRankSylvester H)
    (vnRankSylvester G) (fun _ _ A => vnRank_map_hom hi A)
  have he := hm r (hgreat (vnRankSylvester (GroupDouble i))
    (fun j _ _ X => vnRank_map_hom (doubleMap_injective i hi j) X))
  intro ι μ _ _ A B ε hε
  obtain ⟨Y, hy, ht⟩ := triangularSubring.exists_cost_lt hi A B ε hε
  refine ⟨Y, hy, ?_⟩
  let M := stackedMatrix (doubleMap i false) (doubleMap i true) A B
  have hh : r.rankOf M = (triangularSubring.groupSystem i).value
      (triangularSubring.groupIncidence A B i) := hr ι κ μ A B
  have hx : r.rankOf M = vnRank M := by
    rw [SylvesterRank.rankOf, he]
    exact vnRank_submatrix_equiv _ _ _
  rw [← hh, hx] at ht
  exact ht

variable {ι κ μ α β : Type v} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

theorem incidenceCost_projected (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix α κ (MonoidAlgebra ℂ H))
    (D : Matrix α β (MonoidAlgebra ℂ H)) :
    incidenceCost hi A B (projectedKernel C D) =
      2 * vnRank (fromCols (fromRows (C.map (mapDomain i)) A)
        (fromBlocks (D.map (mapDomain i)) 0 0 B)) - vnRank (fromCols C D) - vnRank D := by
  have ht := dim_inf_comapInv_add_dim_sup_mapInv (convolveCLM A) (convolveCLM_commutes A)
    (induced hi (projectedKernel C D)) (closedRange B)
  rw [← projectedKernel_eq_comap, dim_closedRange, dim_induced] at ht
  rw [incidenceCost, vnRank_stacked, vnRank_map_hom hi, ← induced_projectedKernel hi]
  have hl := dim_projectedKernel C D
  rw [SylvesterRank.ppLength, rankOf_vnRankSylvester, rankOf_vnRankSylvester] at hl
  linarith

variable {ι' κ' μ' α' β' : Type w} [Fintype ι'] [Fintype κ'] [Fintype μ']
  [Fintype α'] [Fintype β']

theorem incidenceCost_reindex (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix α κ (MonoidAlgebra ℂ H))
    (D : Matrix α β (MonoidAlgebra ℂ H)) (a : ι' ≃ ι) (b : κ' ≃ κ) (c : μ' ≃ μ)
    (d : α' ≃ α) (e : β' ≃ β) :
    incidenceCost hi (A.submatrix a b) (B.submatrix a c)
      (projectedKernel (C.submatrix d b) (D.submatrix d e)) =
      incidenceCost hi A B (projectedKernel C D) := by
  rw [incidenceCost_projected, incidenceCost_projected,
    ← vnRank_submatrix_equiv (fromCols (fromRows (C.map (mapDomain i)) A)
      (fromBlocks (D.map (mapDomain i)) 0 0 B)) (Equiv.sumCongr d a)
        (Equiv.sumCongr b (Equiv.sumCongr e c)),
    ← vnRank_submatrix_equiv (fromCols C D) d (Equiv.sumCongr b e), vnRank_submatrix_equiv D]
  congr 2
  · apply congrArg (fun M => 2 * vnRank M)
    ext (j | j) (k | (k | k)) <;> rfl
  · apply congrArg vnRank
    ext j (k | k) <;> rfl

include hi hm in
theorem approximatesStackedRank_double (κ : Type v) [Fintype κ] :
    ApproximatesStackedRank hi (doubleMap i false) (doubleMap i true) κ := by
  intro ι μ _ _ A B ε hε
  let a := (Fintype.equivFin ι).symm
  let b := (Fintype.equivFin κ).symm
  let c := (Fintype.equivFin μ).symm
  obtain ⟨Y, hy, ht⟩ := approximatesStackedRank_double_small hi hm _ _ _
    (A.submatrix a b) (B.submatrix a c) ε hε
  obtain ⟨α, β, _, _, C, D, rfl⟩ := hy
  let d : ULift.{v} α ≃ α := Equiv.ulift
  let e : ULift.{v} β ≃ β := Equiv.ulift
  refine ⟨_, isPP_projectedKernel (C.submatrix d b.symm) (D.submatrix d e), ?_⟩
  have he := incidenceCost_reindex hi (A.submatrix a b) (B.submatrix a c)
    C D a.symm b.symm c.symm d e
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at he
  rw [he]
  have hs : stackedMatrix (doubleMap i false) (doubleMap i true)
      (A.submatrix a b) (B.submatrix a c) =
      (stackedMatrix (doubleMap i false) (doubleMap i true) A B).submatrix
        (Equiv.sumCongr a a) (Equiv.sumCongr b (Equiv.sumCongr c c)) := by
    ext (j | j) (k | (k | k)) <;> rfl
  rwa [hs, vnRank_submatrix_equiv] at ht

include hi hm in
theorem ppClosure_of_maximal_double (W : InvariantSubspace κ H) :
    PPClosure (induced hi W) ↔ PPClosure W :=
  ppClosure_induced_iff hi (doubleMap_injective i hi false) (doubleMap_injective i hi true)
    (doubleMap_agree i) (approximatesStackedRank_double hi hm κ) W

end B0194
