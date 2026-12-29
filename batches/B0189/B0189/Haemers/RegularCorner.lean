module

public import B0189.Haemers.RankMinimum
public import B0177.Realization.Field

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0177

variable {G : Graph} {R : Type} [Ring R]

def sylvesterRank (ρ : SylvesterMatrixRank R) : SylvesterRank R where
  rank := ρ.rank
  rank_nonneg := rank_nonneg ρ
  rank_zero := ρ.zero
  rank_one := ρ.one
  rank_mul_le_left := ρ.left
  rank_mul_le_right := ρ.right
  rank_directSum := ρ.add
  le_rank_upperTriangular A C B := ρ.triangular A B C

def matrixRank (ρ : SylvesterRank R) : SylvesterMatrixRank R where
  rank := ρ.rank
  zero := ρ.rank_zero
  one := ρ.rank_one
  left := ρ.rank_mul_le_left
  right := ρ.rank_mul_le_right
  add := ρ.rank_directSum
  triangular A B C := ρ.le_rank_upperTriangular A C B

theorem regular_corner (hR : IsVonNeumannRegular R) {e : R} (he : IsIdempotentElem e) :
    IsVonNeumannRegular he.Corner := by
  intro x
  obtain ⟨y, hy⟩ := hR x.val
  have hx := (Subsemigroup.mem_corner_iff he).mp x.property
  refine ⟨⟨e * y * e, mem_corner he ?_ ?_⟩, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, he.eq]
  · rw [mul_assoc, he.eq]
  · apply Subtype.ext
    change x.val * (e * y * e) * x.val = x.val
    rw [← mul_assoc, ← mul_assoc, hx.2, mul_assoc (x.val * y), hx.1, hy]

def compress {e : R} (he : IsIdempotentElem e) (b x : R) : he.Corner :=
  ⟨e * x * b * e, mem_corner he (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he.eq])
    (by rw [mul_assoc, he.eq])⟩

theorem compress_rank {e : R} (he : IsIdempotentElem e) (b : R)
    (ρ : SylvesterRank R) {n : ℕ} (M : RM R n n) :
    ρ.rank ((M.map (compress he b)).map (cornerVal he)) ≤ ρ.rank M := by
  have h : (M.map (compress he b)).map (cornerVal he) =
      Matrix.diagonal (fun _ => e) * M * Matrix.diagonal (fun _ => b * e) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_assoc (e * M i j) b e
  rw [h]
  exact (ρ.rank_mul_le_left _ _).trans (ρ.rank_mul_le_right _ _)

theorem regular_fit [Algebra ℂ R] (ρ : SylvesterRank R)
    (hr : IsVonNeumannRegular R) (hf : ρ.IsFaithful)
    {M : RM R G.n G.n} {a : R} (hd : ∀ i, M i i = a)
    (hz : ∀ i j, ¬ G.rel i j → M i j = 0) (hp : 0 < ρ.rankOf a) :
    ∃ x ∈ regularFittingRanks G, x ≤ ρ.rank M / ρ.rankOf a := by
  obtain ⟨b, hb⟩ := hr a
  let e := a * b
  have he : IsIdempotentElem e := by
    change a * b * (a * b) = a * b
    rw [← mul_assoc, hb]
  have hρ : ρ.rankOf (cornerVal he 1) = ρ.rankOf a := by
    refine le_antisymm (ρ.rankOf_mul_le a b) ?_
    have h := ρ.rankOf_mul_le (a * b) a
    rwa [hb] at h
  have hpos := hp.trans_eq hρ.symm
  let σ := ρ.comapScaled (cornerVal he) hpos
  let N := M.map (compress he b)
  refine ⟨σ.rank N, ⟨he.Corner, inferInstance, cornerAlgebra he ℂ, matrixRank σ,
    N, regular_corner hr he, ρ.comapScaled_isFaithful _ hpos hf (cornerVal_injective he),
    ?_, ?_, rfl⟩, ?_⟩
  · intro i
    apply Subtype.ext
    change e * M i i * b * e = e
    rw [hd, mul_assoc e a b, show a * b = e from rfl, he.eq, he.eq]
  · intro i j h
    apply Subtype.ext
    change e * M i j * b * e = 0
    rw [hz i j h, mul_zero, zero_mul, zero_mul]
  · unfold σ
    rw [SylvesterRank.comapScaled_rank, hρ]
    exact div_le_div_of_nonneg_right (compress_rank he b ρ M) hp.le

end B0189.FittingPencil

end
