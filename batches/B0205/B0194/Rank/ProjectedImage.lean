module

public import B0194.Rank.Intersection

@[expose] public noncomputable section

namespace B0194

open Matrix InvariantSubspace

variable {ι κ μ ν G : Type*} [Group G]

omit [Group G] in
theorem exists_pair (x : L2 (κ × G)) (y : L2 (μ × G)) :
    ∃ z, firstProjection κ μ G z = x ∧ secondProjection κ μ G z = y := by
  let l := coordinateExtend (Sum.inl : κ → κ ⊕ μ) (fun _ _ h => Sum.inl.inj h) x
  let r := secondInclusion κ μ G y
  have fl : firstProjection κ μ G l = x := coordinateRestrict_coordinateExtend _ _ x
  have sr : secondProjection κ μ G r = y := coordinateRestrict_coordinateExtend _ _ y
  have sl : secondProjection κ μ G l = 0 :=
    coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inl_ne_inr) x
  have fr : firstProjection κ μ G r = 0 :=
    coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inr_ne_inl) y
  exact ⟨l + r, by rw [map_add, fl, fr, add_zero], by rw [map_add, sl, sr, zero_add]⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem convolveCLM_one [DecidableEq ι] (x : L2 (ι × G)) :
    convolveCLM (1 : Matrix ι ι (MonoidAlgebra ℂ G)) x = x :=
  lp.ext ((convolveCLM_apply 1 x).trans (convolve_one _))

theorem projectedKernel_le_iff (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (Y : InvariantSubspace κ G) :
    projectedKernel A B ≤ Y ↔
      ∀ x y, convolveCLM A x = convolveCLM B y → x ∈ Y.1 := by
  constructor
  · intro h x y he
    apply h
    rw [mem_projectedKernel_iff, he]
    exact Submodule.le_topologicalClosure _ ⟨y, rfl⟩
  · intro h
    refine Submodule.topologicalClosure_minimal _ ?_ Y.2.1
    rintro _ ⟨z, hz, rfl⟩
    change convolveCLM (fromCols A B) z = 0 at hz
    rw [convolveCLM_fromCols, add_eq_zero_iff_eq_neg] at hz
    exact h _ (-(secondProjection κ μ G z)) (by rw [map_neg]; exact hz)

theorem comapInv_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (M : Matrix κ ν (MonoidAlgebra ℂ G)) :
    comapInv (convolveCLM M) (convolveCLM_commutes M) (projectedKernel A B) =
      projectedKernel (A * M) B := by
  apply Subtype.ext
  ext x
  change convolveCLM M x ∈ (projectedKernel A B).1 ↔ _
  rw [mem_projectedKernel_iff, mem_projectedKernel_iff, convolveCLM_mul]
  rfl

theorem mapInv_projectedKernel [DecidableEq ν] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (M : Matrix ν κ (MonoidAlgebra ℂ G)) :
    mapInv (convolveCLM M) (convolveCLM_commutes M) (projectedKernel A B) =
      projectedKernel (fromRows (1 : Matrix ν ν _) (0 : Matrix ι ν _))
        (fromBlocks M 0 A B) := by
  let C := fromRows (1 : Matrix ν ν (MonoidAlgebra ℂ G)) (0 : Matrix ι ν _)
  let D := fromBlocks M 0 A B
  have hD (x y) : convolveCLM C x = convolveCLM D y ↔
      x = convolveCLM M (firstProjection κ μ G y) ∧
        convolveCLM A (firstProjection κ μ G y) = -convolveCLM B (secondProjection κ μ G y) := by
    have e : D = fromRows (fromCols M 0) (fromCols A B) :=
      (fromRows_fromCols_eq_fromBlocks _ _ _ _).symm
    rw [e]
    unfold C
    rw [show ∀ x y : L2 ((ν ⊕ ι) × G), x = y ↔
        firstProjection ν ι G x = firstProjection ν ι G y ∧
        secondProjection ν ι G x = secondProjection ν ι G y from
      fun _ _ => ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => eq_of_projections h.1 h.2⟩,
      firstProjection_fromRows, firstProjection_fromRows, secondProjection_fromRows,
      secondProjection_fromRows, convolveCLM_one, convolveCLM_zero, convolveCLM_fromCols,
      convolveCLM_fromCols, convolveCLM_zero, add_zero, eq_comm (a := (0 : L2 (ι × G))),
      add_eq_zero_iff_eq_neg]
  apply le_antisymm
  · rw [mapInv_le_iff]
    refine (projectedKernel_le_iff A B
      (comapInv (convolveCLM M) (convolveCLM_commutes M) (projectedKernel C D))).mpr ?_
    intro x y he
    obtain ⟨z, hz, hz'⟩ := exists_pair x (-y)
    change convolveCLM M x ∈ (projectedKernel C D).1
    rw [mem_projectedKernel_iff]
    refine Submodule.le_topologicalClosure _ ⟨z, Eq.symm ((hD _ _).mpr ?_)⟩
    rw [hz, hz', map_neg, neg_neg, he]
    exact ⟨rfl, rfl⟩
  · rw [projectedKernel_le_iff]
    intro x y he
    obtain ⟨rfl, hy⟩ := (hD x y).mp he
    apply map_mem_mapInv
    rw [mem_projectedKernel_iff, hy]
    exact Submodule.le_topologicalClosure _ ⟨-(secondProjection κ μ G y), by
      rw [ContinuousLinearMap.coe_coe, map_neg]⟩

end B0194
