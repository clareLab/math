module

public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix

universe u

variable {H G D : Type*} [Group H] [Group G] [Group D]
  {i : H →* G} {f g : G →* D} (hi : Function.Injective i)
  (hf : Function.Injective f) (hg : Function.Injective g)
  {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ]

def intersectionDefect (X : InvariantSubspace κ G) : ℝ :=
  dim X - dim (induced hf X ⊓ induced hg X)

theorem twice_intersectionDefect (X : InvariantSubspace κ G) :
    2 * intersectionDefect hf hg X = dimDist dim (induced hf X) (induced hg X) := by
  rw [intersectionDefect, dimDist, dim_induced, dim_induced]
  ring

theorem intersectionDefect_nonneg (X : InvariantSubspace κ G) :
    0 ≤ intersectionDefect hf hg X := by
  have h := isDimension.dimDist_nonneg (induced hf X) (induced hg X)
  rw [← twice_intersectionDefect] at h
  linarith

theorem intersectionDefect_sub_le (X Y : InvariantSubspace κ G) :
    intersectionDefect hf hg X - intersectionDefect hf hg Y ≤ dimDist dim X Y := by
  have h1 := isDimension.dimDist_triangle (induced hf X) (induced hf Y) (induced hg X)
  have h2 := isDimension.dimDist_triangle (induced hf Y) (induced hg Y) (induced hg X)
  rw [dimDist_induced, ← twice_intersectionDefect] at h1
  rw [dimDist_induced, dimDist_comm dim Y X, ← twice_intersectionDefect] at h2
  linarith

theorem intersectionDefect_induced (he : f.comp i = g.comp i) (Y : InvariantSubspace κ H) :
    intersectionDefect hf hg (induced hi Y) = 0 := by
  rw [intersectionDefect, induced_induced, induced_induced,
    induced_congr (φ := f.comp i) (ψ := g.comp i) (hf.comp hi) (hg.comp hi) he,
    inf_idem, dim_induced,
    dim_induced, sub_self]

theorem intersectionDefect_le (he : f.comp i = g.comp i)
    (X : InvariantSubspace κ G) (Y : InvariantSubspace κ H) :
    intersectionDefect hf hg X ≤ dimDist dim X (induced hi Y) := by
  have h := intersectionDefect_sub_le hf hg X (induced hi Y)
  rwa [intersectionDefect_induced hi hf hg he, sub_zero] at h

def stackedMatrix (f g : G →* D) (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :=
  fromCols (fromRows (A.map (MonoidAlgebra.mapDomain f)) (A.map (MonoidAlgebra.mapDomain g)))
    (fromBlocks (B.map (MonoidAlgebra.mapDomain f)) 0 0 (B.map (MonoidAlgebra.mapDomain g)))

def incidenceCost (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (Y : InvariantSubspace κ H) : ℝ :=
  Fintype.card κ - dim Y + 2 * dim (closedRange B ⊔
    mapInv (convolveCLM A) (convolveCLM_commutes A) (induced hi Y))

include hf hg in
theorem incidenceCost_sub_vnRank (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (Y : InvariantSubspace κ H) :
    incidenceCost hi A B Y - vnRank (stackedMatrix f g A B) =
      dimDist dim (projectedKernel A B) (induced hi Y) -
        intersectionDefect hf hg (projectedKernel A B) := by
  have h := dim_inf_comapInv_add_dim_sup_mapInv (convolveCLM A) (convolveCLM_commutes A)
    (induced hi Y) (closedRange B)
  rw [← projectedKernel_eq_comap, inf_comm, dim_induced, dim_closedRange] at h
  rw [incidenceCost, stackedMatrix, vnRank_stacked, vnRank_map_hom hf, vnRank_map_hom hg,
    ← induced_projectedKernel hf, ← induced_projectedKernel hg, dimDist, dim_induced,
    intersectionDefect]
  linarith

include hf hg in
theorem vnRank_stackedMatrix_le (he : f.comp i = g.comp i)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (Y : InvariantSubspace κ H) :
    vnRank (stackedMatrix f g A B) ≤ incidenceCost hi A B Y := by
  rw [← sub_nonneg, incidenceCost_sub_vnRank hi hf hg]
  exact sub_nonneg.mpr (intersectionDefect_le hi hf hg he _ _)

def ApproximatesStackedRank (f g : G →* D) (κ : Type u) [Fintype κ] : Prop :=
  ∀ (ι μ : Type u) [Fintype ι] [Fintype μ] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (ε : ℝ), 0 < ε →
    ∃ Y, IsPP Y ∧ incidenceCost hi A B Y < vnRank (stackedMatrix f g A B) + ε

theorem exists_dimDist_lt (ha : ApproximatesStackedRank hi f g κ)
    {X : InvariantSubspace κ G} (hx : PPClosure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, IsPP Y ∧ dimDist dim X (induced hi Y) < intersectionDefect hf hg X + ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨P, hp, hp'⟩ := hx _ he
  obtain ⟨ι, μ, _, _, A, B, rfl⟩ := hp
  obtain ⟨Y, hy, hy'⟩ := ha ι μ A B _ he
  have ht := isDimension.dimDist_triangle X (projectedKernel A B) (induced hi Y)
  have hu := intersectionDefect_sub_le hf hg (projectedKernel A B) X
  rw [dimDist_comm] at hu
  exact ⟨Y, hy, by linarith [incidenceCost_sub_vnRank hi hf hg A B Y]⟩

theorem intersectionDefect_isGLB (he : f.comp i = g.comp i)
    (ha : ApproximatesStackedRank hi f g κ) {X : InvariantSubspace κ G} (hx : PPClosure X) :
    IsGLB {r | ∃ Y, IsPP Y ∧ r = dimDist dim X (induced hi Y)} (intersectionDefect hf hg X) := by
  constructor
  · rintro _ ⟨Y, _, rfl⟩
    exact intersectionDefect_le hi hf hg he X Y
  · intro r hr
    by_contra! h
    obtain ⟨Y, hy, ht⟩ := exists_dimDist_lt hi hf hg ha hx (sub_pos.mpr h)
    have hle : r ≤ dimDist dim X (induced hi Y) := hr ⟨Y, hy, rfl⟩
    linarith

include hf hg in
theorem ppClosure_induced_iff (he : f.comp i = g.comp i)
    (ha : ApproximatesStackedRank hi f g κ) (W : InvariantSubspace κ H) :
    PPClosure (induced hi W) ↔ PPClosure W := by
  refine ⟨fun hx ε hε => ?_, fun h => h.induce hi⟩
  obtain ⟨Y, hy, ht⟩ := exists_dimDist_lt hi hf hg ha hx hε
  rw [intersectionDefect_induced hi hf hg he, zero_add, dimDist_induced] at ht
  exact ⟨Y, hy, ht⟩

end B0194
