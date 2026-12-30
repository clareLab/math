module

public import B0190.Pictures.MatrixDeletion
public import B0190.Pictures.RelationEstimates

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {M N D : ℕ} {E : Finset (Diagram P G a a)} {L : Diagram P G a a}
  {ε : ℝ} {z : L.Edge → ℕ} {B : L.MatrixBlocks k z (labelsOf E) ε}
  {A : RuleModel P B.Carrier N M} {p : ((x : α) × G x) → Equiv.Perm B.Carrier}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

def matrixBound (E : Finset (Diagram P G a a)) : ℝ :=
  3 * bound E * (2 * bound E + 1 : ℝ) + 2 + bound E

omit [∀ x, Group (G x)] in
theorem matrixBound_pos (E : Finset (Diagram P G a a)) : 0 < matrixBound E := by
  unfold matrixBound
  positivity

theorem respectsLinearRelations [Nonempty B.Carrier] [NeZero N]
    (R : FiniteReadings E A p hn D) (hε : 0 < ε) :
    RespectsLinearRelations E (R.matrix B.representation)
      (matrixBound E * (ε + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  let c := (bound E : ℝ)
  let d := (ε + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D
  let t := c * (c * d + (d + c * d))
  have hc : 0 < c := bound_pos E
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hk : 1 / (M + 1 : ℝ) * D ≤ d := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg D)
    have hu : 0 ≤ 1 / (N : ℝ) := by positivity
    have hh : 0 ≤ 1 / (M + 1 : ℝ) := by positivity
    rw [show 2 / (M + 1 : ℝ) = 2 * (1 / (M + 1 : ℝ)) by ring]
    linarith
  have hm : ε * D ≤ d := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg D)
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hs : (1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D ≤ d := by
    unfold d
    rw [add_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hε.le) (Nat.cast_nonneg _)
  have he : matrixBound E * (ε + 1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D =
      3 * t + 2 * d + c * d := by
    unfold matrixBound t c d
    ring
  rw [he]
  have hw (X : Diagram P G a a) (hx : X ∈ E) :
      (X.cells : ℝ) ≤ c ∧ (Fintype.card X.Edge : ℝ) ≤ c ∧
        ((X.cells * (X.cells - 1) / 2 : ℕ) : ℝ) ≤ c := by
    have hh : X.cells + Fintype.card X.Edge + X.cells * (X.cells - 1) / 2 ≤ E.sup complexity :=
      Finset.le_sup (f := complexity) hx
    unfold c bound
    exact_mod_cast (show X.cells ≤ 1 + a.length + E.sup complexity ∧
      Fintype.card X.Edge ≤ 1 + a.length + E.sup complexity ∧
      X.cells * (X.cells - 1) / 2 ≤ 1 + a.length + E.sup complexity by omega)
  have hx (X : Diagram P G a a) (hi : X ∈ E) :
      Fintype.card X.Edge * (ε * D) ≤ c * d :=
    mul_le_mul (hw X hi).2.1 hm (by positivity) hc.le
  have hu (X : Diagram P G a a) (hi : X ∈ E) :
      Fintype.card X.Edge * (1 / (M + 1 : ℝ) * D) ≤ c * d :=
    mul_le_mul (hw X hi).2.1 hk (by positivity) hc.le
  have ho (X : Diagram P G a a) (hi : X ∈ E) : orderError X N M D ≤ t := by
    have hb : interchangeError X M D ≤ c * d := by
      rw [interchangeError, mul_assoc]
      exact hu X hi
    exact mul_le_mul (hw X hi).2.2 (add_le_add hb (add_le_add hs hb))
      (by unfold interchangeError; positivity) hc.le
  have hb (X Y : Diagram P G a a) (hi : X ∈ E) (hj : Y ∈ E) :
      X.cells * stepBound Y M D ε ≤ t :=
    mul_le_mul (hw X hi).1 (add_le_add (hu Y hj) (add_le_add hk (hx Y hj)))
      (by unfold stepBound; positivity) hc.le
  have hρ (x) : B.representation ⟨x, 1⟩ = 1 := (B.approximation x).1
  constructor
  · intro X hi Y hj h
    apply (R.matrix_isomorphic B.representation hi hj h hε.le).trans
    linarith only [ht, hd, hb X X hi hi, hx X hi, ho Y hj]
  · intro X hi Y hj h
    apply (R.matrix_deletion hi hj h hε.le (B.labelProducts hi hi) hρ).trans
    linarith only [ho X hi, ho Y hj, hb Y Y hj hj, hk, hx Y hj]
  · intro X hi Y hj Z hz h
    apply (R.matrix_composite hi hj hz h hε.le (B.labelProducts hi hj)).trans
    linarith only [ho Z hz, hb X Z hi hz, hb Y Z hj hz, hx Z hz, hd]

end

end B0190.Statements.Diagram.FiniteReadings
