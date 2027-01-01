module

public import B0194.Rank.RowRank
public import B0194.Rank.WindowMultiplicity

@[expose] public noncomputable section

namespace B0194

open Module
open scoped Classical

variable {ι κ S U C K : Type*} [DivisionRing K] [Group C] [Fintype C]

def diagonalCopies (C : Type*) (A : Matrix ι κ K) : Matrix (ι × C) (κ × C) K :=
  fun p q => if q.2 = p.2 then A p.1 q.1 else 0

def prodUnitEquiv (α C : Type*) : α × (Unit × C) ≃ α × C :=
  (Equiv.prodAssoc α Unit C).symm.trans
    ((Equiv.prodUnique α Unit).prodCongr (Equiv.refl C))

theorem rowRank_diagonalCopies [Fintype κ] (A : Matrix ι κ K) :
    rowRank (diagonalCopies C A) = Fintype.card C * rowRank A := by
  let M := A.submatrix (Equiv.prodUnique ι Unit) (Equiv.prodUnique κ Unit)
  let N := (diagonalCopies C A).submatrix (prodUnitEquiv ι C) (prodUnitEquiv κ C)
  have he (i : ι) (x : Unit) (_ : x ∈ Finset.univ) (c : C) :
      N (i, x, c) = singleRow (fun _ : Unit => (1 : C)) ((1 : C)⁻¹ * c) (M (i, x)) := by
    funext ⟨j, y, d⟩
    change (if d = c then A i j else 0) =
      if (1 : C)⁻¹ * d = (1 : C)⁻¹ * c then A i j else 0
    simp
  have h := finrank_rowsOn_product M N Finset.univ (fun _ => 1) he
  rw [Finset.univ_product_univ, rowsOn_univ, rowsOn_univ] at h
  change rowRank N = Fintype.card C * rowRank M at h
  unfold N M at h
  rwa [rowRank_submatrix_equiv, rowRank_submatrix_equiv] at h

def permuteLayers (ι : Type*) (b : S → C) : (ι × C) × S ≃ (ι × S) × C where
  toFun p := ((p.1.1, p.2), b p.2 * p.1.2)
  invFun q := ((q.1.1, (b q.1.2)⁻¹ * q.2), q.1.2)
  left_inv p := by simp
  right_inv q := by simp

def permutedCopies (b : S → C) (c : U → C) (A : Matrix (ι × S) (κ × U) K) :
    Matrix ((ι × C) × S) ((κ × C) × U) K :=
  (diagonalCopies C A).submatrix (permuteLayers ι b) (permuteLayers κ c)

omit [Fintype C] in
theorem permutedCopies_apply (b : S → C) (c : U → C) (A : Matrix (ι × S) (κ × U) K)
    (i j x y r s) : permutedCopies b c A ((i, r), x) ((j, s), y) =
      if c y * s = b x * r then A (i, x) (j, y) else 0 := rfl

theorem rowRank_permutedCopies [Fintype κ] [Fintype U]
    (b : S → C) (c : U → C) (A : Matrix (ι × S) (κ × U) K) :
    rowRank (permutedCopies b c A) = Fintype.card C * rowRank A := by
  rw [permutedCopies, rowRank_submatrix_equiv, rowRank_diagonalCopies]

end B0194
