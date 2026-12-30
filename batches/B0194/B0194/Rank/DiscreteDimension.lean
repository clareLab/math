module

public import B0194.Rank.FiniteSupport

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {ι κ μ G H : Type*} [Group G] [Group H] [Fintype ι] [Fintype κ] [Fintype μ] {d : ℕ}

theorem RankDenominator.comap (hd : RankDenominator G d) (f : H →* G)
    (hf : Function.Injective f) : RankDenominator H d := by
  intro m n A
  rw [← vnRank_map_injective f hf A]
  exact hd _ _ _

theorem RankDenominator.matrix (hd : RankDenominator G d)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) : ∃ z : ℤ, (d : ℝ) * vnRank A = z := by
  rw [← vnRank_submatrix_equiv A (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm]
  exact hd _ _ _

theorem RankDenominator.projected (hd : RankDenominator G d)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    ∃ z : ℤ, (d : ℝ) * InvariantSubspace.dim (projectedKernel A B) = z := by
  obtain ⟨a, ha⟩ := hd.matrix (fromCols A B)
  obtain ⟨b, hb⟩ := hd.matrix B
  refine ⟨(d : ℤ) * Fintype.card κ - a + b, ?_⟩
  rw [dim_projectedKernel, SylvesterRank.ppLength, rankOf_vnRankSylvester,
    rankOf_vnRankSylvester, mul_add, mul_sub, ha, hb]
  push_cast
  rfl

theorem range_fromCols_eq_sup (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    (convolveCLM (fromCols A B)).range = (convolveCLM A).range ⊔ (convolveCLM B).range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, convolveCLM_fromCols]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · rintro y hy
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    let l := coordinateExtend (Sum.inl : κ → κ ⊕ μ) (fun _ _ h => Sum.inl.inj h) x
    let r := secondInclusion κ μ G z
    have hl : firstProjection κ μ G l = x := coordinateRestrict_coordinateExtend _ _ x
    have hr : secondProjection κ μ G r = z := coordinateRestrict_coordinateExtend _ _ z
    have hl' : secondProjection κ μ G l = 0 :=
      coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inl_ne_inr) x
    have hr' : firstProjection κ μ G r = 0 :=
      coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inr_ne_inl) z
    refine ⟨l + r, ?_⟩
    rw [ContinuousLinearMap.coe_coe, convolveCLM_fromCols, map_add (firstProjection κ μ G),
      map_add (secondProjection κ μ G), hl, hr, hl', hr', zero_add, add_zero]
    rfl

theorem RankDenominator.exists_max_rank (hd : RankDenominator G d)
    (X : InvariantSubspace ι G) :
    ∃ (J : Type) (_ : Fintype J) (A : Matrix ι J (MonoidAlgebra ℂ G)),
      (convolveCLM A).range ≤ X.1 ∧ ∀ (K : Type) [Fintype K]
        (B : Matrix ι K (MonoidAlgebra ℂ G)), (convolveCLM B).range ≤ X.1 →
        (d : ℝ) * vnRank B ≤ d * vnRank A := by
  let P (z : ℤ) := ∃ (J : Type) (_ : Fintype J) (A : Matrix ι J (MonoidAlgebra ℂ G)),
    (convolveCLM A).range ≤ X.1 ∧ (d : ℝ) * vnRank A = z
  let s := (Finset.Icc 0 ((d : ℤ) * Fintype.card ι)).filter P
  have hs (z : ℤ) (hz : P z) : z ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hz⟩
    obtain ⟨J, _, A, _, he⟩ := hz
    rw [vnRank_eq_vnDim, opRange_eq_range] at he
    have hu := vnDim_mono (show (convolveCLM A).range ≤ ⊤ from le_top)
    rw [vnDim_top] at hu
    have hl := vnDim_nonneg (convolveCLM A).range
    have ht : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ d * (Fintype.card ι : ℝ) := by
      rw [← he]
      exact ⟨mul_nonneg (by positivity) hl, mul_le_mul_of_nonneg_left hu (by positivity)⟩
    exact_mod_cast ht
  have hn : s.Nonempty := by
    let A : Matrix ι Unit (MonoidAlgebra ℂ G) := 0
    obtain ⟨z, hz⟩ := hd.matrix A
    refine ⟨z, hs z ⟨Unit, inferInstance, A, ?_, hz⟩⟩
    rintro _ ⟨x, rfl⟩
    change convolveCLM 0 x ∈ X.1
    rw [convolveCLM_zero]
    exact X.1.zero_mem
  obtain ⟨J, _, A, ha, he⟩ := (Finset.mem_filter.mp (s.max'_mem hn)).2
  refine ⟨J, inferInstance, A, ha, fun K _ B hb => ?_⟩
  obtain ⟨z, hz⟩ := hd.matrix B
  rw [he, hz]
  exact_mod_cast Finset.le_max' s z (hs z ⟨K, inferInstance, B, hb, hz⟩)

theorem RankDenominator.exists_dense_range (hd : RankDenominator G d) (hp : 0 < d)
    (X : InvariantSubspace ι G) (hx : HasDenseFiniteSupport X.1) :
    ∃ (J : Type) (_ : Fintype J) (A : Matrix ι J (MonoidAlgebra ℂ G)),
      (convolveCLM A).range.topologicalClosure = X.1 := by
  obtain ⟨J, _, A, ha, hmax⟩ := hd.exists_max_rank X
  refine ⟨J, inferInstance, A, le_antisymm (Submodule.topologicalClosure_minimal _ ha X.2.1)
    (hx _ (Submodule.isClosed_topologicalClosure _) ?_)⟩
  intro x hx' hf
  obtain ⟨c, hc⟩ := exists_column x hf
  let B : Matrix ι Unit (MonoidAlgebra ℂ G) := fun i _ => c i
  have hb (j : Unit) : convolveCLM B (lp.single 2 (j, 1) 1) = x := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    exact (convolveCLM_single_one B j i g).trans (hc i g)
  have hr := range_le_of_columns (inst := inferInstance) B X fun j => by rw [hb]; exact hx'
  let M := fromCols A B
  have hm : (convolveCLM M).range = (convolveCLM A).range ⊔ (convolveCLM B).range :=
    range_fromCols_eq_sup A B
  have hle := hmax _ M (hm.le.trans (sup_le ha hr))
  have hrk := le_of_mul_le_mul_left hle (by exact_mod_cast hp : (0 : ℝ) < d)
  let Y : InvariantSubspace ι G := ⟨(convolveCLM A).range.topologicalClosure,
    Submodule.isClosed_topologicalClosure _, IsRightInvariant.closure
      (range_invariant (convolveCLM_commutes _))⟩
  let Z : InvariantSubspace ι G := ⟨(convolveCLM M).range.topologicalClosure,
    Submodule.isClosed_topologicalClosure _, IsRightInvariant.closure
      (range_invariant (convolveCLM_commutes _))⟩
  have he : Y = Z := by
    refine InvariantSubspace.eq_of_le_of_dim_le _ _
      (Submodule.topologicalClosure_mono (le_sup_left.trans hm.ge)) ?_
    unfold InvariantSubspace.dim Y Z
    rw [vnDim_closure, vnDim_closure]
    rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range] at hrk
    exact hrk
  change x ∈ Y.1
  rw [he]
  apply Submodule.le_topologicalClosure
  rw [hm]
  exact Submodule.mem_sup_right ⟨_, hb ()⟩

theorem RankDenominator.dimension (hd : RankDenominator G d) (hp : 0 < d)
    (X : InvariantSubspace ι G) (hx : HasDenseFiniteSupport X.1) :
    ∃ z : ℤ, (d : ℝ) * InvariantSubspace.dim X = z := by
  obtain ⟨J, _, A, ha⟩ := hd.exists_dense_range hp X hx
  rw [InvariantSubspace.dim, ← ha, vnDim_closure, ← opRange_eq_range, ← vnRank_eq_vnDim]
  exact hd.matrix A

end B0194
