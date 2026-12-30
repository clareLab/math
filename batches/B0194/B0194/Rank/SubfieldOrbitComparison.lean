module

public import B0194.Rank.SubfieldTranslation
public import B0194.Rank.SubfieldLinearization
public import B0194.Rank.SubfieldOrbits
public import B0194.Rank.OrbitComparison

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Matrix MonoidAlgebra InvariantSubspace
open scoped Classical

universe u

variable {G : Type u} [Group G] {k : Subfield ℂ} {V V' : Type*}
  {ι ρ : Type u} [MulAction G V] [MulAction G V'] {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra k G))
  (p : SylvesterRank (MonoidAlgebra k G))

def orbitMatrixOver : Matrix (Σ b, R.J b) (Σ a, C.J a) (MonoidAlgebra k G) :=
  diagonal (fun q : Σ b, R.J b => MonoidAlgebra.single (R.t q.1 q.2)⁻¹ (1 : k)) *
    M.submatrix R.e C.e *
    diagonal (fun q : Σ a, C.J a => MonoidAlgebra.single (C.t q.1 q.2) (1 : k))

theorem rankOf_orbitMatrixOver : p.rankOf (C.orbitMatrixOver R M) = p.rankOf M := by
  let L : Matrix (Σ b, R.J b) (Σ b, R.J b) (MonoidAlgebra k G) :=
    diagonal (fun q => single (R.t q.1 q.2) 1)
  let U : Matrix (Σ a, C.J a) (Σ a, C.J a) (MonoidAlgebra k G) :=
    diagonal (fun q => single (C.t q.1 q.2)⁻¹ 1)
  unfold orbitMatrixOver
  rw [p.rankOf_mul_cancel _ L _ _ U, p.rankOf_submatrix_equiv]
  · simp [L, diagonal_mul_diagonal, single_mul_single, ← MonoidAlgebra.one_def]
  · simp [U, diagonal_mul_diagonal, single_mul_single, ← MonoidAlgebra.one_def]

omit [Fintype ι] [Fintype ρ] in
theorem orbitMatrixOver_map :
    (C.orbitMatrixOver R M).map (toComplexHom k G) =
      C.orbitMatrix R (M.map (toComplexHom k G)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, orbitMatrixOver, mul_diagonal, diagonal_mul, orbitMatrix,
    mul_diagonal, diagonal_mul, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.map_apply,
    map_mul, map_mul, toComplexHom, mapRingHom_single, mapRingHom_single, map_one]

omit [Fintype ι] [Fintype ρ] in
theorem coefficients_over (i j g) : (M.map (toComplexHom k G) i j).coeff g ∈ k := by
  change (toComplex k (M i j)).coeff g ∈ k
  rw [coeff_toComplex]
  exact Subtype.property _

theorem coset_expansion_over (a : C.A) (b : R.A)
    (N : G → Matrix (R.J b) (C.J a) (MonoidAlgebra k (R.H b)))
    (hn : ∀ u, C.block R (convolveCLM (M.map (toComplexHom k G))) a b u =
      convolveCLM ((N u).map (toComplexHom k (R.H b)))) :
    ∃ S : Finset G, (C.orbitMatrixOver R M).submatrix (Sigma.mk b) (Sigma.mk a) =
      ∑ u ∈ S, (N u).map (mapDomainRingHom k (R.H b).subtype) *
        groupDiagonalOver k (C.J a) u⁻¹ := by
  let X := M.map (toComplexHom k G)
  let Z := (C.orbitMatrix R X).submatrix (Sigma.mk b) (Sigma.mk a)
  obtain ⟨S, hs⟩ := exists_coset_expansion (R.H b) Z
    (fun u => (N u).map (toComplexHom k (R.H b)))
    (fun u i j t => C.coeff_orbitMatrix R X a b u _ (hn u) i j t)
  refine ⟨S, map_toComplexHom_injective k G ?_⟩
  have ht (u : G) : (groupDiagonalOver k (C.J a) u).map (toComplexHom k G) =
      groupDiagonal (C.J a) u := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, groupDiagonalOver, groupDiagonal, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    split
    · rw [toComplexHom, mapRingHom_single, map_one]
    exact map_zero _
  dsimp only
  rw [← Matrix.submatrix_map, orbitMatrixOver_map]
  refine hs.trans ?_
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : ((N u).map (mapDomainRingHom k (R.H b).subtype) *
      groupDiagonalOver k (C.J a) u⁻¹).map (toComplexHom k G) =
      ((N u).map (toComplexHom k (R.H b))).map (mapDomain (R.H b).subtype) *
        groupDiagonal (C.J a) u⁻¹ := by
    rw [Matrix.map_mul, ht, toComplexHom_mapDomain]
  exact congrArg (fun B : Matrix (R.J b) (C.J a) (MonoidAlgebra ℂ G) => B i j) hu.symm

theorem relativeRank_orbitMatrixOver (a : C.A) (b : R.A)
    (hp : AgreesOver p (R.H b))
    (hm : RespectsStabilizers label row (convolveCLM (M.map (toComplexHom k G))))
    (W : InvariantSubspace (C.J a) (C.H a)) (Y : InvariantSubspace (R.J b) (R.H b))
    (h : ∀ u (hu : ∀ t : C.H a, u⁻¹ * (t : G) * u ∈ R.H b),
      ∀ x ∈ (induced (C.inclusion_injective a u hu) W).1,
        C.block R (convolveCLM (M.map (toComplexHom k G))) a b u x ∈ Y.1) :
    ∃ c : ℕ, ∀ {α β γ δ : Type u} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (A : Matrix α (C.J a) (MonoidAlgebra k (C.H a))) (B : Matrix α β (MonoidAlgebra k (C.H a)))
      (E : Matrix γ (R.J b) (MonoidAlgebra k (R.H b))) (D : Matrix γ δ (MonoidAlgebra k (R.H b))),
    let f := mapDomainRingHom k (C.H a).subtype
    let l := mapDomainRingHom k (R.H b).subtype
    let r := toComplexHom k (C.H a)
    let s := toComplexHom k (R.H b)
    p.relativeRank (fromCols (A.map f) (B.map f)) (D.map l) (fromCols
      (E.map l * (C.orbitMatrixOver R M).submatrix (Sigma.mk b) (Sigma.mk a)) 0) ≤
      c * (dimDist dim (projectedKernel (A.map r) (B.map r)) W +
        dimDist dim (projectedKernel (E.map s) (D.map s)) Y) := by
  choose N hn using C.exists_block_matrix_over R (coefficients_over M) a b
  let Z := (C.orbitMatrixOver R M).submatrix (Sigma.mk b) (Sigma.mk a)
  obtain ⟨S, hs⟩ := C.coset_expansion_over R M a b N hn
  refine ⟨S.card, ?_⟩
  intro α β γ δ _ _ _ _ A B E D f l r s
  let T (u : G) := fromCols (E.map l * ((N u).map l * groupDiagonalOver k (C.J a) u⁻¹))
    (0 : Matrix γ β (MonoidAlgebra k G))
  have he : fromCols (E.map l * Z) (0 : Matrix γ β (MonoidAlgebra k G)) = ∑ u ∈ S, T u := by
    unfold Z
    rw [hs, Matrix.mul_sum]
    refine Matrix.ext fun i j => ?_
    cases j <;> simp [Matrix.sum_apply, T, l]
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (p.relativeRank_sum_le _ _ _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  by_cases hu : C.block R (convolveCLM (M.map (toComplexHom k G))) a b u = 0
  · have hz : N u = 0 := by
      apply map_toComplexHom_injective k (R.H b)
      dsimp only
      rw [Matrix.map_zero _ (map_zero _)]
      ext i j g
      rw [← convolveCLM_single_one (inst := inferInstance), ← hn, hu]
      rfl
    have ht : T u = 0 := by
      unfold T
      rw [hz, Matrix.map_zero _ (map_zero l), Matrix.zero_mul, Matrix.mul_zero]
      exact Matrix.ext fun i j => by cases j <;> rfl
    rw [ht, p.relativeRank_zero]
    exact add_nonneg (isDimension.dimDist_nonneg _ _) (isDimension.dimDist_nonneg _ _)
  have hk := C.inclusion_of_block_ne_zero R _ hm a b u hu
  have hh := h u hk
  rw [hn] at hh
  refine hp.relativeRank_translated (C.inclusion_injective a u hk) u⁻¹ ?_ A B E D (N u) hh
  intro t
  change u⁻¹ * (t : G) * u * u⁻¹ = _
  rw [mul_inv_cancel_right]

end B0194.OrbitCoordinates
