module

public import B0192.Hughes.SimultaneousTwist
public import B0192.Sylvester.BlockRestriction

public section

namespace B0192

open SkewLaurentSeries MulAction Matrix
open LinearMap (range ker)

variable {G U D V : Type*} [Group G] [Group U] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {ε : U} {H : Subgroup G}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*} [∀ i, Fintype (ι i)]
  {μ : Type*} [Fintype μ]

private theorem rank_le_of_restriction {a b k n p q : ℕ} (h : a + k = n + p)
    (h' : b + k ≤ n + q) (hl : q ≤ p) :
    b ≤ a ∧ (b = a → b + k = n + q) := by omega

theorem columnRank_le_of_block_restriction {F : Type*} [DivisionRing F] (f : D →+* F)
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {X : Matrix (Σ i, ι i) (Σ i, ι i) D} {A : Matrix μ (Σ i, ι i) D}
    (hx : A * X = 0) (hk : range (mulVecRight X) = ker (mulVecRight A))
    (Y : ∀ i, Matrix (ι i) (κ i) D) (Z : ∀ i, Matrix (κ i) (Σ i, ι i) D)
    (B : ∀ i, Matrix (ι i) (κ i) F) (r : ∀ i, κ i → ι i)
    (hw : ∀ i, X.submatrix (Sigma.mk i) id = Y i * Z i)
    (hpy : ∀ i, (Y i).submatrix (r i) id = 1) (hb : ∀ i, (B i).submatrix (r i) id = 1)
    (A' : Matrix μ (Σ i, ι i) F)
    (hr : columnRank (A' * blockDiagonal' B) ≤ columnRank (A * blockDiagonal' Y)) :
    columnRank A' ≤ columnRank A ∧ (A' = A.map f →
      ∀ i, range (mulVecRight ((X.submatrix (Sigma.mk i) id).map f)) ≤
        range (mulVecRight (B i))) := by
  have hy : ker (mulVecRight A) ≤ range (mulVecRight (blockDiagonal' Y)) := by
    rw [← hk, range_blockDiagonal'_iff]
    exact fun i => (range_mulVecRight_le_iff _ _).mpr ⟨Z i, hw i⟩
  have heq := (columnRank_restriction A (blockDiagonal' Y)).2.mpr hy
  rw [columnRank_blockDiagonal'_of_pivot Y r hpy] at heq
  obtain ⟨hl, he'⟩ := columnRank_restriction A' (blockDiagonal' B)
  rw [columnRank_blockDiagonal'_of_pivot B r hb] at hl he'
  obtain ⟨hb', ht'⟩ := rank_le_of_restriction heq hl hr
  refine ⟨hb', fun h₀ => ?_⟩
  have hm := he'.mp (ht' (by rw [h₀, columnRank_map]))
  have hz' : A' * X.map f = 0 := by
    rw [h₀, ← Matrix.map_mul, hx, Matrix.map_zero _ (map_zero _)]
  have hu : range (mulVecRight (X.map f)) ≤ range (mulVecRight (blockDiagonal' B)) := by
    refine le_trans ?_ hm
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecRight_apply, mulVecRight_apply, mulVec_mulVec, hz', zero_mulVec]
  exact (range_blockDiagonal'_iff (X.map f) B).mp hu

theorem exists_kernel_twist (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg) (hi : IsLocallyIndicable G) (hn : H ≠ ⊥) (hf : H.FG)
    (hv : ∀ (v : V) (P : Subgroup G), P ≤ stabilizer G v →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (E : I → Subgroup G) (he : ∀ i, ∃ v : V, E i ≤ stabilizer G v)
    (s : ∀ i, ι i → U) (A : Matrix μ (Σ i, ι i) D) :
    ∃ (X : Matrix (Σ i, ι i) (Σ i, ι i) D) (n : I → ℕ)
      (W : ∀ i, Matrix (ι i) (Fin (n i)) (unitClosure deg φ (E i)))
      (Z : ∀ i, Matrix (Fin (n i)) (Σ i, ι i) D) (r : ∀ i, Fin (n i) → ι i)
      (J : Subgroup G) (ψ : J →* Multiplicative ℤ)
      (B : ∀ i, Matrix (ι i) (Fin (n i)) (CentralLaurentSeries D)),
      J.FG ∧ H ≤ J ∧ Function.Surjective ψ ∧
      A * X = 0 ∧ range (mulVecRight X) = ker (mulVecRight A) ∧
      (∀ i, X.submatrix (Sigma.mk i) id = (W i).map (unitClosure deg φ (E i)).subtype * Z i) ∧
      (∀ i, IndependentRowsOver (unitClosure deg φ (E i)).subtype (Z i)) ∧
      (∀ i, (W i).submatrix (r i) id = 1) ∧ (∀ i, (B i).submatrix (r i) id = 1) ∧
      (∀ i a b, IsEdgeTwist V deg φ (E i) ψ (s i a) (s i (r i b)) (W i a b) (B i a b)) ∧
      ∀ A' : Matrix μ (Σ i, ι i) (CentralLaurentSeries D),
        ((∀ x ∈ H, characterExponent ψ x = 0) → A' = A.map (C 1)) →
        columnRank (A' * blockDiagonal' B) ≤ columnRank
          (A * blockDiagonal' (fun i => (W i).map (unitClosure deg φ (E i)).subtype)) →
        (∃ x ∈ H, characterExponent ψ x ≠ 0) ∧ columnRank A' ≤ columnRank A := by
  obtain ⟨X, hx, hk⟩ := exists_kernel_matrix A
  obtain ⟨n, W, Z, r, J, ψ, B, hj, hj', hs, hw, hz, hp, hb, ht, hd'⟩ :=
    exists_simultaneous_twist hε hφε hd hi hn hf hv E he s
      (fun i => X.submatrix (Sigma.mk i) id)
  refine ⟨X, n, W, Z, r, J, ψ, B, hj, hj', hs, hx, hk, hw, hz, hp, hb, ht,
    fun A' ha hr => ?_⟩
  let F := fun i => (unitClosure deg φ (E i)).subtype
  let Y := fun i => (W i).map (F i)
  have hpy (i : I) : (Y i).submatrix (r i) id = 1 := by
    unfold Y
    rw [submatrix_map, hp, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨hle, heq⟩ := columnRank_le_of_block_restriction (C 1) hx hk Y Z B r hw hpy hb A' hr
  refine ⟨?_, hle⟩
  by_contra! h
  obtain ⟨x, hmem, hne⟩ := hd' (heq (ha h))
  exact hne (h x hmem)

end B0192
