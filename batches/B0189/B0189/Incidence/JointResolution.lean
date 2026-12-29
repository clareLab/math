module

public import B0189.Incidence.JointSigns

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open Matrix
open scoped ComplexOrder

variable {m n : ℕ} {p : Resolution m} {q : Resolution n} {P Q : Effect}

def Commutes (p : Resolution m) (Q : Effect) := ∀ i, p.effect i * Q = Q * p.effect i

theorem dichotomy_commutes (hp : P.PosSemidef) (hi : P * P = P) (h : P * Q = Q * P) :
    (dichotomy P hp hi).Commutes Q := by
  intro i
  fin_cases i
  · exact h
  · change (1 - P) * Q = Q * (1 - P)
    rw [sub_mul, one_mul, mul_sub, mul_one, h]

theorem dichotomy_diagonalizes (hp : P.PosSemidef) (hi : P * P = P) :
    (dichotomy P hp hi).Diagonalizes P := by
  intro i
  fin_cases i
  · exact Or.inl hi
  · right
    change (1 - P) * P = 0
    rw [sub_mul, one_mul, hi, sub_self]

def index (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm

variable (p q) (h : ∀ i, q.Commutes (p.effect i))

include h in
theorem product_square (i : Fin m) (j : Fin n) :
    p.effect i * q.effect j * (p.effect i * q.effect j) = p.effect i * q.effect j := by
  rw [← mul_assoc, mul_assoc (p.effect i), h i j, ← mul_assoc, p.square, mul_assoc, q.square]

def product : Resolution (m * n) where
  effect k := p.effect (index m n k).1 * q.effect (index m n k).2
  positive k := posSemidef_of_isSelfAdjoint_of_idempotent (by
    change (_ * _)ᴴ = _
    rw [conjTranspose_mul, (q.positive _).isHermitian.eq, (p.positive _).isHermitian.eq, h _ _])
    (product_square p q h _ _)
  total := by
    rw [(index m n).sum_comp (fun ij => p.effect ij.1 * q.effect ij.2),
      Fintype.sum_prod_type]
    simp [← Finset.mul_sum, q.total, p.total]
  square k := product_square p q h _ _
  orthogonal := by
    intro k l hkl
    let i := index m n k
    let j := index m n l
    change p.effect i.1 * q.effect i.2 * (p.effect j.1 * q.effect j.2) = 0
    rw [← mul_assoc, mul_assoc (p.effect i.1), h _ _, ← mul_assoc, mul_assoc]
    by_cases ha : i.1 = j.1
    · have hb : i.2 ≠ j.2 := fun e => hkl ((index m n).injective (Prod.ext ha e))
      rw [q.orthogonal _ _ hb, mul_zero]
    · rw [p.orthogonal _ _ ha, zero_mul]

theorem product_commutes (hp : p.Commutes P) (hq : q.Commutes P) :
    (p.product q h).Commutes P := by
  intro k
  change p.effect _ * q.effect _ * P = P * (p.effect _ * q.effect _)
  rw [mul_assoc, hq _, ← mul_assoc, hp _, mul_assoc]

theorem product_right (hq : q.Diagonalizes Q) : (p.product q h).Diagonalizes Q := by
  intro k
  let i := index m n k
  change p.effect i.1 * q.effect i.2 * Q = _ ∨ p.effect i.1 * q.effect i.2 * Q = 0
  rw [mul_assoc]
  rcases hq i.2 with he | he
  · exact Or.inl (by rw [he]; rfl)
  · exact Or.inr (by rw [he, mul_zero])

theorem product_left (hp : p.Diagonalizes P) : (p.product q h).Diagonalizes P := by
  intro k
  let i := index m n k
  have he : (p.product q h).effect k = q.effect i.2 * p.effect i.1 := (h i.1 i.2).symm
  rw [he, mul_assoc]
  rcases hp i.1 with hx | hx <;> simp [hx]

end B0189.Incidence.MeasurementRow.Resolution

end
