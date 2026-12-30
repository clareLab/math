module

public import B0194.Rank.OrbitCoefficients
public import B0194.Rank.BlockStabilizer
public import B0194.Rank.CosetExpansion
public import B0194.Rank.BlockDecomposition

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Matrix MonoidAlgebra InvariantSubspace
open scoped Classical

universe u

variable {G V V' : Type*} {ι ρ : Type u} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  (p : SylvesterRank (MonoidAlgebra ℂ G))

theorem relativeRank_orbitMatrix (a : C.A) (b : R.A)
    (hp : AgreesOnSubgroup p (R.H b))
    (hm : RespectsStabilizers label row (convolveCLM M))
    (W : InvariantSubspace (C.J a) (C.H a)) (Y : InvariantSubspace (R.J b) (R.H b))
    (h : ∀ u (hu : ∀ t : C.H a, u⁻¹ * (t : G) * u ∈ R.H b),
      ∀ x ∈ (induced (C.inclusion_injective a u hu) W).1,
        C.block R (convolveCLM M) a b u x ∈ Y.1) :
    ∃ c : ℕ, ∀ {α β γ δ : Type u} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (A : Matrix α (C.J a) (MonoidAlgebra ℂ (C.H a))) (B : Matrix α β (MonoidAlgebra ℂ (C.H a)))
      (E : Matrix γ (R.J b) (MonoidAlgebra ℂ (R.H b))) (D : Matrix γ δ (MonoidAlgebra ℂ (R.H b))),
    let f := mapDomainRingHom ℂ (C.H a).subtype
    let l := mapDomainRingHom ℂ (R.H b).subtype
    p.relativeRank (fromCols (A.map f) (B.map f)) (D.map l) (fromCols
      (E.map l * (C.orbitMatrix R M).submatrix (Sigma.mk b) (Sigma.mk a)) 0) ≤
      c * (dimDist dim (projectedKernel A B) W + dimDist dim (projectedKernel E D) Y) := by
  choose N hn using C.exists_block_matrix R M a b
  let Z := (C.orbitMatrix R M).submatrix (Sigma.mk b) (Sigma.mk a)
  obtain ⟨S, hs⟩ := exists_coset_expansion (R.H b) Z N
    (fun u i j k => C.coeff_orbitMatrix R M a b u (N u) (hn u) i j k)
  refine ⟨S.card, ?_⟩
  intro α β γ δ _ _ _ _ A B E D f l
  let T (u : G) := fromCols (E.map l * ((N u).map l * groupDiagonal (C.J a) u⁻¹))
    (0 : Matrix γ β (MonoidAlgebra ℂ G))
  have he : fromCols (E.map l * Z) (0 : Matrix γ β (MonoidAlgebra ℂ G)) = ∑ u ∈ S, T u := by
    rw [hs, Matrix.mul_sum]
    ext i (j | j) g <;> simp [Matrix.sum_apply, T, l]
    rfl
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (p.relativeRank_sum_le _ _ _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  by_cases hu : C.block R (convolveCLM M) a b u = 0
  · have hz : N u = 0 := by
      ext i j g
      rw [← convolveCLM_single_one (inst := inferInstance), ← hn, hu]
      rfl
    have ht : T u = 0 := by
      unfold T
      rw [hz, Matrix.map_zero _ (map_zero l), Matrix.zero_mul, Matrix.mul_zero]
      ext i (j | j) <;> rfl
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
