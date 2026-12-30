module

public import B0194.Rank.RepresentationRank
public import B0194.Rank.RankLimit

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {E ι κ : Type*} [DivisionRing E] [Fintype ι] [Fintype κ]

theorem exists_innerInverse (A : Matrix ι κ E) : ∃ B : Matrix κ ι E, A * B * A = A := by
  classical
  let f := A.toLinearMapRight'
  let V := LinearMap.range f
  obtain ⟨p, hp⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrixRight' (g.comp p), ?_⟩
  apply Matrix.toLinearMapRight'.injective
  rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul]
  have he : (LinearMap.toMatrixRight' (g.comp p)).toLinearMapRight' = g.comp p :=
    LinearMap.toMatrixRight'.symm_apply_apply _
  rw [he]
  apply LinearMap.ext
  intro x
  have hpx : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  change f (g (p (f x))) = f x
  rw [hpx]
  exact congrArg V.subtype (LinearMap.congr_fun hg (f.rangeRestrict x))

variable {I R : Type*} [Ring R] {Q : I → Type*} [∀ i, Fintype (Q i)]
  [∀ i, DecidableEq (Q i)]

def matrixEvaluation (E : Type*) [DivisionRing E] (Q : I → Type*)
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] (i : I) :
    (∀ j, Matrix (Q j) (Q j) E) →+* Matrix (Q i) (Q i) E :=
  Pi.evalRingHom _ i

theorem exists_innerInverse_pi {m n : ℕ} (A : Mat (∀ i, Matrix (Q i) (Q i) E) m n) :
    ∃ B : Mat (∀ i, Matrix (Q i) (Q i) E) n m, A * B * A = A := by
  choose b hb using fun i => exists_innerInverse (representationMatrix (matrixEvaluation E Q i) A)
  let B : Mat (∀ i, Matrix (Q i) (Q i) E) n m :=
    fun a c i x y => b i (a, x) (c, y)
  refine ⟨B, ?_⟩
  have h (i : I) : representationMatrix (matrixEvaluation E Q i) (A * B * A) =
      representationMatrix (matrixEvaluation E Q i) A := by
    rw [representationMatrix_mul, representationMatrix_mul]
    exact hb i
  ext a c i x y
  exact congrArg (fun M => M (a, x) (c, y)) (h i)

theorem exists_innerInverse_of_surjective {S : Type*} [Ring S] (φ : R →+* S)
    (hφ : Function.Surjective φ) {m n : ℕ}
    (h : ∀ A : Mat R m n, ∃ B : Mat R n m, A * B * A = A) (X : Mat S m n) :
    ∃ Y : Mat S n m, X * Y * X = X := by
  obtain ⟨A, rfl⟩ := SylvesterRank.lift_matrix φ hφ X
  obtain ⟨B, hb⟩ := h A
  exact ⟨B.map φ, by rw [← Matrix.map_mul, ← Matrix.map_mul, hb]⟩

namespace SylvesterRank

variable (ρ : SylvesterRank R) {m n k : ℕ}

theorem rank_add_le_of_mul_zero (A : Mat R m n) (B : Mat R n k) (h : A * B = 0) :
    ρ.rank A + ρ.rank B ≤ n := by
  let X := fromRows (1 : Mat R n n) A
  let Y := fromCols B (1 : Mat R n n)
  have he : X * Y = fromBlocks B 1 0 A := by
    unfold X Y
    rw [fromRows_mul, Matrix.one_mul, Matrix.mul_fromCols, h, Matrix.mul_one]
    ext (i | i) (j | j) <;> rfl
  have hl := ρ.rankOf_le_fromBlocks B 1 A
  rw [← he, ρ.rankOf_fin, ρ.rankOf_fin] at hl
  have ht := ρ.rankOf_mul_le_left (1 : Mat R n n) Y
  rw [Matrix.one_mul, ρ.rankOf_one, Fintype.card_fin] at ht
  rw [add_comm]
  exact (hl.trans (ρ.rankOf_mul_le_right _ _)).trans ht

theorem isUnit_of_full_rank (hf : ∀ X : Mat R n n, ρ.rank X = 0 → X = 0)
    (A B : Mat R n n) (h : A * B * A = A) (ha : ρ.rank A = n) : IsUnit A := by
  have hl := ρ.rank_add_le_of_mul_zero (1 - A * B) A (by rw [sub_mul, one_mul, h, sub_self])
  have hr := ρ.rank_add_le_of_mul_zero A (1 - B * A)
    (by rw [mul_sub, mul_one, ← mul_assoc, h, sub_self])
  have h1 := hf (1 - A * B) (le_antisymm (by linarith) (ρ.rank_nonneg _))
  have h2 := hf (1 - B * A) (le_antisymm (by linarith) (ρ.rank_nonneg _))
  exact ⟨⟨A, B, (sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm⟩, rfl⟩

end SylvesterRank

end B0194
