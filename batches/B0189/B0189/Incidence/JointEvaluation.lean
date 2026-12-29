module

public import B0189.Incidence.InvolutionRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix PlaneConfiguration Resolution
open scoped ComplexOrder

namespace Resolution

variable {n : ℕ} (p : Resolution n)

def Diagonalizes (P : Effect) : Prop :=
  ∀ i, p.effect i * P = p.effect i ∨ p.effect i * P = 0

def realPair (x : Fin n → ℝ) : Scalar n := (fun i => x i, fun i => x i)

theorem realPair_nonnegative (x : Fin n → ℝ) : Nonnegative (realPair x) := by
  intro i
  change 0 ≤ (x i : ℂ) * x i
  rw [← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_self_nonneg _)

variable {p} {J : Type} {v : J → MeasurementRow} {e f : Expression J} {A B : Effect}

def JointEvaluation (p : Resolution n) (v : J → MeasurementRow) (e : Expression J) (A : Effect) :=
  ∃ x : Fin n → ℝ, p.Evaluation v e (realPair x) ∧
    ∀ i, p.effect i * A = (x i : ℂ) • p.effect i

theorem JointEvaluation.add (h : p.JointEvaluation v e A) (k : p.JointEvaluation v f B) :
    p.JointEvaluation v (.add e f) (A + B) := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := k
  have he : realPair (x + y) = realPair x + realPair y := by
    apply Prod.ext <;> funext i <;> simp [realPair]
  refine ⟨x + y, ?_, ?_⟩
  · rw [he]
    exact hx.add hy (he ▸ realPair_nonnegative _)
  · intro i
    rw [mul_add, ex, ey, Pi.add_apply, Complex.ofReal_add, add_smul]

theorem JointEvaluation.mul (h : p.JointEvaluation v e A) (k : p.JointEvaluation v f B) :
    p.JointEvaluation v (.mul e f) (A * B) := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := k
  have he : realPair (x * y) = realPair x * realPair y := by
    apply Prod.ext <;> funext i <;> simp [realPair]
  refine ⟨x * y, ?_, ?_⟩
  · rw [he]
    exact hx.mul hy (hx.nonnegative.mul hy.nonnegative)
  · intro i
    rw [← mul_assoc, ex, Matrix.smul_mul, ey, smul_smul, Pi.mul_apply, Complex.ofReal_mul]

theorem JointEvaluation.equation (h : p.JointEvaluation v e A) (k : p.JointEvaluation v f B)
    (hn : 0 < n) (he : A = B) :
    Equation v e f (length e + length f + 1) ((length e + length f + 1) * (n - 1)) := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := k
  apply hx.equation hy hn
  intro i hi
  have hxy : (x i : ℂ) = y i := by
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp (show ((x i : ℂ) - y i) • p.effect i = 0 by
      rw [sub_smul, ← ex, ← ey, he, sub_self])).resolve_right hi
  exact ⟨hxy, hxy⟩

end Resolution

end B0189.Incidence.MeasurementRow

end
