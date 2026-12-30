module

public import B0192.Sylvester.BlockDiagonal

public section

namespace B0192

open Matrix

variable {ι κ D E : Type*} [Fintype ι] [Fintype κ] [DivisionRing D] [DivisionRing E]

theorem columnRank_scale (A : Matrix ι κ D) (r : ι → D) (c : κ → D)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    columnRank (Matrix.of fun i j => r i * A i j * c j) = columnRank A := by
  classical
  have hl (B : Matrix ι κ D) (x : ι → D) (y : κ → D) :
      columnRank (Matrix.of fun i j => x i * B i j * y j) ≤ columnRank B := by
    have he : Matrix.of (fun i j => x i * B i j * y j) = diagonal x * B * diagonal y := by
      ext i j
      rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [he]
    exact (columnRank_mul_le_left _ _).trans (columnRank_mul_le_right _ _)
  refine le_antisymm (hl A r c) ?_
  have h := hl (Matrix.of fun i j => r i * A i j * c j) (fun i => (r i)⁻¹)
    (fun j => (c j)⁻¹)
  have he : Matrix.of (fun i j => (r i)⁻¹ * (r i * A i j * c j) * (c j)⁻¹) = A := by
    ext i j
    rw [Matrix.of_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hr i),
      one_mul, mul_inv_cancel_right₀ (hc j)]
  exact (congrArg columnRank he).symm.trans_le h

theorem columnRank_partition (A : Matrix ι κ D) (p : ι → Prop) (q : κ → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ i j, ¬ (p i ↔ q j) → A i j = 0) :
    columnRank A =
      columnRank (A.submatrix (Subtype.val : Subtype p → ι) (Subtype.val : Subtype q → κ)) +
      columnRank (A.submatrix (Subtype.val : {i // ¬ p i} → ι)
        (Subtype.val : {j // ¬ q j} → κ)) := by
  rw [← columnRank_fromBlocks_diagonal,
    ← columnRank_submatrix A (Equiv.sumCompl p) (Equiv.sumCompl q)]
  congr 1
  ext (i | i) (j | j)
  · rfl
  · exact h i j fun e => j.2 (e.mp i.2)
  · exact h i j fun e => i.2 (e.mpr j.2)
  · rfl

universe u v

theorem columnRank_eq_of_partition {α : Type*} {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ] (R : α → α → Prop) (hr : ∀ x, R x x)
    (b : ι → α) (c : κ → α) (A : Matrix ι κ D) (B : Matrix ι κ E)
    (hz : ∀ x i j, ¬ (R x (b i) ↔ R x (c j)) → A i j = 0 ∧ B i j = 0)
    (he : ∀ x (μ : Type u) (ν : Type v) [Fintype μ] [Fintype ν]
      (f : μ → ι) (g : ν → κ), (∀ i, R x (b (f i))) → (∀ j, R x (c (g j))) →
        columnRank (A.submatrix f g) = columnRank (B.submatrix f g)) :
    columnRank A = columnRank B := by
  classical
  suffices ∀ s : Finset α, (∀ i, b i ∈ s) → columnRank A = columnRank B from
    this (Finset.univ.image b) fun i => Finset.mem_image_of_mem b (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on generalizing ι κ with
  | empty =>
    intro h
    have : IsEmpty ι := ⟨fun i => Finset.notMem_empty _ (h i)⟩
    rw [Subsingleton.elim A 0, Subsingleton.elim B 0, columnRank_eq_innerRank,
      columnRank_eq_innerRank, innerRank_zero, innerRank_zero]
  | @insert x s _ ih =>
    intro h
    let p (i : ι) := R x (b i)
    let q (j : κ) := R x (c j)
    rw [columnRank_partition A p q (fun i j h' => (hz x i j h').1),
      columnRank_partition B p q (fun i j h' => (hz x i j h').2)]
    congr 1
    · exact he x _ _ _ _ (fun i => i.2) (fun j => j.2)
    · apply ih (fun i => b i.val) (fun j => c j.val)
      · exact fun y i j => hz y i.val j.val
      · exact fun y μ ν _ _ f g => he y μ ν (fun i => (f i).val) (fun j => (g j).val)
      · intro i
        exact (Finset.mem_insert.mp (h i)).resolve_left fun e => i.2 (by
          change R x (b i)
          rw [e]
          exact hr x)

end B0192
