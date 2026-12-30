module

public import B0194.Rank.RankCongruence
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {R : Type*} [Ring R] {e : R} (h : e * e = e)

def cornerSubring (e : R) : NonUnitalSubring R where
  carrier := {x | e * x = x ∧ x * e = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp [mul_add, add_mul, hx.1, hx.2, hy.1, hy.2]
  neg_mem' := by
    intro x hx
    simp [hx.1, hx.2]
  mul_mem' := by
    intro x y hx hy
    exact ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

def Corner {e : R} (_ : e * e = e) := ↥(cornerSubring e)

namespace Corner

instance : Ring (Corner h) := show Ring (cornerSubring e) from {
  __ := (inferInstance : NonUnitalRing (cornerSubring e))
  one := (⟨e, h, h⟩ : ↥(cornerSubring e))
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2 }

def val : Corner h →ₙ+* R where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem val_one : val h 1 = e := rfl

theorem left (x : Corner h) : e * val h x = val h x := x.property.1

theorem right (x : Corner h) : val h x * e = val h x := x.property.2

theorem injective : Function.Injective (val h) := fun _ _ he => Subtype.ext he

theorem map_product {l m n : ℕ} (A : Mat (Corner h) l m) (B : Mat (Corner h) m n) :
    (A * B).map (val h) = A.map (val h) * B.map (val h) := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

variable (p : SylvesterRank R)

def rank (hp : 0 < p.scalarRank e) : SylvesterRank (Corner h) where
  rank A := p.rank (A.map (val h)) / p.scalarRank e
  rank_nonneg _ := div_nonneg (p.rank_nonneg _) hp.le
  rank_zero := by
    intros
    rw [Matrix.map_zero _ (map_zero _), p.rank_zero, zero_div]
  rank_one := by
    have he : (1 : Mat (Corner h) 1 1).map (val h) = Matrix.of fun (_ _ : Fin 1) => e := by
      ext i j
      simp [Subsingleton.elim i j, val_one]
    rw [he]
    exact div_self hp.ne'
  rank_mul_le_left := by
    intros
    rw [map_product]
    exact div_le_div_of_nonneg_right (p.rank_mul_le_left _ _) hp.le
  rank_mul_le_right := by
    intros
    rw [map_product]
    exact div_le_div_of_nonneg_right (p.rank_mul_le_right _ _) hp.le
  rank_directSum := by
    intro m n s t A B
    have he : (directSum A B).map (val h) = directSum (A.map (val h)) (B.map (val h)) := by
      have hh : (fromBlocks A 0 0 B).map (val h) =
          fromBlocks (A.map (val h)) 0 0 (B.map (val h)) := by
        ext (i | i) (j | j) <;> rfl
      exact congrArg (fun X => X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hh
    rw [he, p.rank_directSum, add_div]
  le_rank_upperTriangular := by
    intro m n s t A C B
    have he : (upperTriangular A C B).map (val h) =
        upperTriangular (A.map (val h)) (C.map (val h)) (B.map (val h)) := by
      have hh : (fromBlocks A C 0 B).map (val h) =
          fromBlocks (A.map (val h)) (C.map (val h)) 0 (B.map (val h)) := by
        ext (i | i) (j | j) <;> rfl
      exact congrArg (fun X => X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hh
    rw [he, ← add_div]
    exact div_le_div_of_nonneg_right (p.le_rank_upperTriangular _ _ _) hp.le

end Corner

end B0194
