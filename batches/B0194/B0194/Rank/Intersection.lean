module

public import B0194.Rank.DiscreteDimension
public import B0194.Rank.Schur
public import B0194.Lattice.TwistedSelection

@[expose] public noncomputable section

namespace B0194

open Matrix InvariantSubspace

variable {ι κ μ ν α G : Type*} [Group G]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]

def closedRange (A : Matrix ι κ (MonoidAlgebra ℂ G)) : InvariantSubspace ι G :=
  ⟨(convolveCLM A).range.topologicalClosure, Submodule.isClosed_topologicalClosure _,
    IsRightInvariant.closure (range_invariant (convolveCLM_commutes _))⟩

theorem dim_closedRange (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    dim (closedRange A) = vnRank A := by
  unfold dim closedRange
  rw [vnDim_closure, vnRank_eq_vnDim, opRange_eq_range]

theorem closedRange_fromCols (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    closedRange (fromCols A B) = closedRange A ⊔ closedRange B := by
  apply Subtype.ext
  rw [val_sup]
  change (convolveCLM (fromCols A B)).range.topologicalClosure =
    ((convolveCLM A).range.topologicalClosure ⊔
      (convolveCLM B).range.topologicalClosure).topologicalClosure
  rw [range_fromCols_eq_sup, topologicalClosure_sup_topologicalClosure,
    sup_comm (Submodule.topologicalClosure _) _, topologicalClosure_sup_topologicalClosure,
    sup_comm]

theorem projectedKernel_eq_comap (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    projectedKernel A B = comapInv (convolveCLM A) (convolveCLM_commutes A) (closedRange B) := by
  apply eq_of_le_of_dim_le
  · refine Submodule.topologicalClosure_minimal _ ?_
      ((closedRange B).2.1.preimage (convolveCLM A).continuous)
    rintro _ ⟨x, hx, rfl⟩
    change convolveCLM (fromCols A B) x = 0 at hx
    rw [convolveCLM_fromCols, add_eq_zero_iff_eq_neg] at hx
    change convolveCLM A (firstProjection κ μ G x) ∈ (convolveCLM B).range.topologicalClosure
    exact Submodule.le_topologicalClosure _ ⟨-(secondProjection κ μ G x), by
      rw [ContinuousLinearMap.coe_coe, map_neg, hx]⟩
  · have h := dim_inf_comapInv_add_dim_sup_mapInv (convolveCLM A) (convolveCLM_commutes A)
      ⊤ (closedRange B)
    have he : mapInv (convolveCLM A) (convolveCLM_commutes A) ⊤ = closedRange A := by
      apply Subtype.ext
      change ((⊤ : InvariantSubspace κ G).1.map (convolveCLM A).toLinearMap).topologicalClosure =
        (convolveCLM A).range.topologicalClosure
      rw [val_top, Submodule.map_top]
    have ht : dim (⊤ : InvariantSubspace κ G) = Fintype.card κ := by
      rw [dim, val_top, vnDim_top]
    rw [top_inf_eq, he, sup_comm, ← closedRange_fromCols, dim_closedRange, ht,
      dim_closedRange] at h
    rw [dim_projectedKernel, SylvesterRank.ppLength, rankOf_vnRankSylvester,
      rankOf_vnRankSylvester]
    linarith

theorem mem_projectedKernel_iff (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) :
    x ∈ (projectedKernel A B).1 ↔ convolveCLM A x ∈ (closedRange B).1 := by
  rw [projectedKernel_eq_comap]
  rfl

theorem firstProjection_fromRows (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (C : Matrix α κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) :
    firstProjection ι α G (convolveCLM (fromRows A C) x) = convolveCLM A x :=
  lp.ext (funext fun p => convolveCLM_fromRows_inl _ _ _ p.1 p.2)

theorem secondProjection_fromRows (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (C : Matrix α κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) :
    secondProjection ι α G (convolveCLM (fromRows A C) x) = convolveCLM C x :=
  lp.ext (funext fun p => convolveCLM_fromRows_inr _ _ _ p.1 p.2)

theorem closedRange_mem_of_projection {β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) (N : Matrix β γ (MonoidAlgebra ℂ G))
    (P : L2 (ι × G) →L[ℂ] L2 (β × G))
    (h : ∀ x, P (convolveCLM M x) ∈ (convolveCLM N).range)
    {z : L2 (ι × G)} (hz : z ∈ (closedRange M).1) : P z ∈ (closedRange N).1 := by
  have he : (closedRange M).1 ≤ (closedRange N).1.comap P.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ((closedRange N).2.1.preimage P.continuous)
    rintro _ ⟨x, rfl⟩
    exact Submodule.le_topologicalClosure _ (h x)
  exact he hz

omit [Fintype ι] [Fintype α] [Group G] in
theorem eq_of_projections {x y : L2 ((ι ⊕ α) × G)}
    (h : firstProjection ι α G x = firstProjection ι α G y)
    (h' : secondProjection ι α G x = secondProjection ι α G y) : x = y := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i | i, g⟩ := p
  · exact congrArg (fun z : L2 (ι × G) => (z : ι × G → ℂ) (i, g)) h
  · exact congrArg (fun z : L2 (α × G) => (z : α × G → ℂ) (i, g)) h'

theorem mem_closedRange_diagonal (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (D : Matrix α ν (MonoidAlgebra ℂ G)) (x : L2 ((ι ⊕ α) × G)) :
    x ∈ (closedRange (fromBlocks B 0 0 D)).1 ↔
      firstProjection ι α G x ∈ (closedRange B).1 ∧
        secondProjection ι α G x ∈ (closedRange D).1 := by
  let M := fromBlocks B 0 0 D
  have hm : M = fromRows (fromCols B 0) (fromCols 0 D) :=
    (fromRows_fromCols_eq_fromBlocks _ _ _ _).symm
  have h1 (z : L2 ((μ ⊕ ν) × G)) : firstProjection ι α G (convolveCLM M z) =
      convolveCLM B (firstProjection μ ν G z) := by
    rw [hm, firstProjection_fromRows, convolveCLM_fromCols, convolveCLM_zero, add_zero]
  have h2 (z : L2 ((μ ⊕ ν) × G)) : secondProjection ι α G (convolveCLM M z) =
      convolveCLM D (secondProjection μ ν G z) := by
    rw [hm, secondProjection_fromRows, convolveCLM_fromCols, convolveCLM_zero, zero_add]
  constructor
  · intro hx
    exact ⟨closedRange_mem_of_projection M B _ (fun z => ⟨_, (h1 z).symm⟩) hx,
      closedRange_mem_of_projection M D _ (fun z => ⟨_, (h2 z).symm⟩) hx⟩
  rintro ⟨hl, hr⟩
  let L := coordinateExtend (G := G) (Sum.inl : ι → ι ⊕ α) (fun _ _ h => Sum.inl.inj h)
  let R := secondInclusion ι α G
  have fl (y) : firstProjection ι α G (L y) = y := coordinateRestrict_coordinateExtend _ _ y
  have sr (y) : secondProjection ι α G (R y) = y := coordinateRestrict_coordinateExtend _ _ y
  have sl (y) : secondProjection ι α G (L y) = 0 :=
    coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inl_ne_inr) y
  have fr (y) : firstProjection ι α G (R y) = 0 :=
    coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inr_ne_inl) y
  have he : x = L (firstProjection ι α G x) + R (secondProjection ι α G x) := by
    apply eq_of_projections
    · rw [map_add, fl, fr, add_zero]
    · rw [map_add, sl, sr, zero_add]
  rw [he]
  refine (closedRange M).1.add_mem (closedRange_mem_of_projection B M L ?_ hl)
    (closedRange_mem_of_projection D M R ?_ hr)
  · intro z
    let l := coordinateExtend (Sum.inl : μ → μ ⊕ ν) (fun _ _ h => Sum.inl.inj h) z
    have hl' : firstProjection μ ν G l = z := coordinateRestrict_coordinateExtend _ _ z
    have hr' : secondProjection μ ν G l = 0 :=
      coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inl_ne_inr) z
    refine ⟨l, ?_⟩
    change convolveCLM M l = L (convolveCLM B z)
    apply eq_of_projections
    · rw [h1, hl', fl]
    · rw [h2, hr', map_zero, sl]
  · intro z
    let r := secondInclusion μ ν G z
    have hl' : firstProjection μ ν G r = 0 :=
      coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inr_ne_inl) z
    have hr' : secondProjection μ ν G r = z := coordinateRestrict_coordinateExtend _ _ z
    refine ⟨r, ?_⟩
    change convolveCLM M r = R (convolveCLM D z)
    apply eq_of_projections
    · rw [h1, hl', map_zero, fr]
    · rw [h2, hr', sr]

theorem projectedKernel_inf (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix α κ (MonoidAlgebra ℂ G))
    (D : Matrix α ν (MonoidAlgebra ℂ G)) :
    projectedKernel A B ⊓ projectedKernel C D =
      projectedKernel (fromRows A C) (fromBlocks B 0 0 D) := by
  apply Subtype.ext
  rw [val_inf]
  ext x
  rw [Submodule.mem_inf, mem_projectedKernel_iff, mem_projectedKernel_iff,
    mem_projectedKernel_iff, mem_closedRange_diagonal, firstProjection_fromRows,
    secondProjection_fromRows]

theorem vnRank_stacked (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix α κ (MonoidAlgebra ℂ G))
    (D : Matrix α ν (MonoidAlgebra ℂ G)) :
    vnRank (fromCols (fromRows A C) (fromBlocks B 0 0 D)) =
      Fintype.card κ + vnRank B + vnRank D - dim (projectedKernel A B ⊓ projectedKernel C D) := by
  rw [projectedKernel_inf, dim_projectedKernel, SylvesterRank.ppLength,
    rankOf_vnRankSylvester, rankOf_vnRankSylvester, vnRank_fromBlocks_zero]
  ring

theorem RankDenominator.projectedKernel_separation {d : ℕ} (hd : RankDenominator G d)
    (hp : 0 < d) (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (C : Matrix α κ (MonoidAlgebra ℂ G)) (D : Matrix α ν (MonoidAlgebra ℂ G))
    (hne : projectedKernel A B ≠ projectedKernel C D) :
    1 / (d : ℝ) ≤ dim (projectedKernel A B) + dim (projectedKernel C D) -
      2 * dim (projectedKernel A B ⊓ projectedKernel C D) := by
  let X := projectedKernel A B
  let Y := projectedKernel C D
  have hl := isDimension.mono (inf_le_left : X ⊓ Y ≤ X)
  have hr := isDimension.mono (inf_le_right : X ⊓ Y ≤ Y)
  have ht : 0 < dim X + dim Y - 2 * dim (X ⊓ Y) := by
    by_contra! h
    have hx : X ⊓ Y = X := eq_of_le_of_dim_le _ _ inf_le_left (by linarith)
    have hy : X ⊓ Y = Y := eq_of_le_of_dim_le _ _ inf_le_right (by linarith)
    exact hne (hx.symm.trans hy)
  obtain ⟨x, hx⟩ := hd.projected A B
  obtain ⟨y, hy⟩ := hd.projected C D
  obtain ⟨z, hz⟩ := hd.projected (fromRows A C) (fromBlocks B 0 0 D)
  rw [← projectedKernel_inf] at hz
  have hpos : (0 : ℝ) < d := by exact_mod_cast hp
  have he : (d : ℝ) * (dim X + dim Y - 2 * dim (X ⊓ Y)) = ((x + y - 2 * z : ℤ) : ℝ) := by
    unfold X Y
    push_cast
    rw [mul_sub, mul_add, mul_left_comm (d : ℝ) 2, hx, hy, hz]
  have h : (0 : ℤ) < x + y - 2 * z := by
    have ht' := mul_pos hpos ht
    rw [he] at ht'
    exact_mod_cast ht'
  rw [div_le_iff₀ hpos, mul_comm _ (d : ℝ), he]
  exact_mod_cast (show 1 ≤ x + y - 2 * z by omega)

end B0194
