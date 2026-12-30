module

public import B0194.Rank.Amplification
public import B0194.Rank.DivisionGraph
public import B0194.Rank.DivisionRank

@[expose] public noncomputable section

namespace B0194

open Matrix SylvesterRank

variable {R S D I J : Type*} [Ring R] [Ring S] [DivisionRing D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (α : R →+* Matrix I I S) (β : R →+* Matrix J J S) (δ : R →+ Matrix I J S)
  (hd : ∀ x y, δ (x * y) = α x * δ y + δ x * β y)

def triangularRepresentation : R →+* Matrix (I ⊕ J) (I ⊕ J) S where
  toFun x := fromBlocks (α x) (δ x) 0 (β x)
  map_zero' := by simp
  map_one' := by
    have hh := hd 1 1
    rw [one_mul, map_one α, map_one β, Matrix.one_mul, Matrix.mul_one] at hh
    have he : δ 1 = 0 := (add_left_cancel ((add_zero (δ 1)).trans hh)).symm
    rw [he, map_one, map_one, fromBlocks_one]
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply, hd]

variable [Nonempty I] [Nonempty J] (p : SylvesterRank S)

omit [Nonempty I] [Nonempty J] in
theorem rank_triangularRepresentation {m n : ℕ} (A : Mat R m n) :
    p.rankOf (flatten (A.map α)) + p.rankOf (flatten (A.map β)) ≤
      p.rankOf (flatten (A.map (triangularRepresentation α β δ hd))) := by
  let e (k : ℕ) := (Equiv.prodSumDistrib (Fin k) I J).symm
  let X : Matrix (Fin m × I) (Fin n × J) S :=
    fun i j => δ (A i.1 j.1) i.2 j.2
  have he : (flatten (A.map (triangularRepresentation α β δ hd))).submatrix (e m) (e n) =
      fromBlocks (flatten (A.map α)) X 0 (flatten (A.map β)) := by
    ext (i | i) (j | j) <;> rfl
  rw [← p.rankOf_submatrix_equiv _ (e m) (e n), he]
  exact p.rankOf_le_fromBlocks _ _ _

theorem rankOf_division_matrix (f : D →+* Matrix I I S) {m n : ℕ} (A : Mat D m n) :
    p.rankOf (flatten (A.map f)) = Fintype.card I * (rowRank A : ℝ) := by
  have hh := ((p.amplification I).comap f).rank_eq_rowRank A
  change p.rankOf (flatten (A.map f)) / Fintype.card I = _ at hh
  rw [mul_comm]
  exact (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)).mp hh

theorem le_triangular_rank (φ : R →+* D) (f : D →+* Matrix I I S)
    (g : D →+* Matrix J J S) (d : R →+ Matrix I J S)
    (h : ∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y))
    {m n : ℕ} (A : Mat R m n) :
    (rowRank (A.map φ) : ℝ) ≤
      (p.amplification (I ⊕ J)).rank
        (A.map (triangularRepresentation (f.comp φ) (g.comp φ) d h)) := by
  let M := A.map (triangularRepresentation (f.comp φ) (g.comp φ) d h)
  change _ ≤ p.rankOf (flatten M) / Fintype.card (I ⊕ J)
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos), Fintype.card_sum, Nat.cast_add,
    mul_comm, add_mul,
    ← rankOf_division_matrix p f, ← rankOf_division_matrix p g]
  exact rank_triangularRepresentation (f.comp φ) (g.comp φ) d h p A

end B0194
