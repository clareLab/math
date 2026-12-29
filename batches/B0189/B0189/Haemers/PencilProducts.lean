module

public import B0189.Haemers.FittingPencil

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.LinearPencil Polynomial

variable {G : Graph} {n m : ℕ}

abbrev Output (m : ℕ) := Fin 1 × Fin m

abbrev LeftFactor (G : Graph) (n m : ℕ) :=
  Matrix (Output m) (Fin G.n × Fin n) ℂ[X]

abbrev RightFactor (G : Graph) (n m : ℕ) :=
  Matrix (Fin G.n × Fin n) (Output m) ℂ[X]

theorem diagonal_product (U : LeftFactor G n m) (V : RightFactor G n m) (i j : Output m) :
    (U * (copies n (source G) ((index G).symm none)).map C * V) i j =
      ∑ v, (fun k => U i (v, k)) ⬝ᵥ (fun k => V (v, k) j) := by
  have he : (copies n (source G) ((index G).symm none)).map C = 1 := by
    ext ⟨v, k⟩ ⟨w, l⟩
    by_cases h : k = l <;>
      simp [copies, source, coefficient, Matrix.blockDiagonal_apply, h, Matrix.one_apply,
        apply_ite]
  rw [he, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem arc_product (U : LeftFactor G n m) (V : RightFactor G n m) (i j : Output m)
    (e : Arc G) :
    (U * (copies n (source G) ((index G).symm (some e))).map C * V) i j =
      (fun k => U i (e.val.1, k)) ⬝ᵥ (fun k => V (e.val.2, k) j) := by
  have he (v w : Fin G.n) (k l : Fin n) :
      (copies n (source G) ((index G).symm (some e))).map C (v, k) (w, l) =
        if k = l then (if v = e.val.1 then (if w = e.val.2 then 1 else 0) else 0) else 0 := by
    simp only [copies, source, Equiv.apply_symm_apply, coefficient, Matrix.map_apply,
      Matrix.blockDiagonal_apply, Matrix.of_apply]
    split_ifs <;> simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, he, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, dotProduct]

theorem scalar_diagonal (i j : Output m) :
    (copies m (target G) ((index G).symm none)).map C i j =
      if i.2 = j.2 then 1 else 0 := by
  simp [copies, target, scalar, Matrix.blockDiagonal_apply, Matrix.one_apply, apply_ite,
    Subsingleton.elim i.1 j.1]

theorem scalar_arc (i j : Output m) (e : Arc G) :
    (copies m (target G) ((index G).symm (some e))).map C i j = 0 := by
  simp [copies, target, scalar, Matrix.blockDiagonal_apply]

end B0189.FittingPencil

end
