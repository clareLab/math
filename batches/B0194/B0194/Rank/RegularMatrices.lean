module

public import B0194.Rank.InnerInverse

@[expose] public noncomputable section

namespace B0194

open Matrix

namespace InnerInverse

variable {R : Type*} [Ring R]
variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def Exists (A : Matrix ι κ R) : Prop := ∃ X : Matrix κ ι R, A * X * A = A

theorem reindex {A : Matrix ι κ R} (e : μ ≃ ι) (f : ν ≃ κ) (h : Exists A) :
    Exists (A.submatrix e f) := by
  obtain ⟨X, hx⟩ := h
  refine ⟨X.submatrix f e, ?_⟩
  rw [← Matrix.submatrix_mul _ _ _ _ _ f.bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hx]

omit [Fintype ν] in
theorem rows (A : Matrix ι κ R) (B : Matrix μ κ R) (ha : Exists A)
    (hb : ∀ D : Matrix μ κ R, Exists D) : Exists (fromRows A B) := by
  classical
  obtain ⟨X, hx⟩ := ha
  let P := 1 - X * A
  have hp : A * P = 0 := by
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hx, sub_self]
  obtain ⟨Y, hy⟩ := hb (B * P)
  have he : (X - P * Y * B * X) * A + P * Y * B = X * A + P * Y * (B * P) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (P * Y * B), sub_add_eq_add_sub,
      add_sub_assoc, ← Matrix.mul_assoc (P * Y)]
    congr 1
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one]
  refine ⟨fromCols (X - P * Y * B * X) (P * Y), ?_⟩
  rw [Matrix.mul_assoc, fromCols_mul_fromRows, he, fromRows_mul]
  congr 1
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc A P, hp, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc B (P * Y), ← Matrix.mul_assoc B P, hy,
      show B * P = B - B * (X * A) by
        unfold P
        rw [Matrix.mul_sub, Matrix.mul_one], add_sub_cancel]

omit [Fintype ν] in
theorem cols (A : Matrix ι κ R) (B : Matrix ι μ R) (ha : Exists A)
    (hb : ∀ D : Matrix ι μ R, Exists D) : Exists (fromCols A B) := by
  classical
  obtain ⟨X, hx⟩ := ha
  let P := 1 - A * X
  have hp : P * A = 0 := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, hx, sub_self]
  obtain ⟨Y, hy⟩ := hb (P * B)
  have he : A * (X - X * B * (Y * P)) + B * (Y * P) = A * X + P * B * (Y * P) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc A (X * B), ← Matrix.mul_assoc A X,
      sub_add_eq_add_sub, add_sub_assoc, ← Matrix.sub_mul]
    congr 1
    unfold P
    rw [Matrix.sub_mul (1 : Matrix ι ι R), Matrix.one_mul]
  refine ⟨fromRows (X - X * B * (Y * P)) (Y * P), ?_⟩
  rw [fromCols_mul_fromRows, he, Matrix.mul_fromCols]
  congr 1
  · rw [Matrix.add_mul, hx, Matrix.mul_assoc, Matrix.mul_assoc Y P, hp, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]
  · rw [Matrix.add_mul, ← Matrix.mul_assoc (P * B) Y, Matrix.mul_assoc _ P B, hy,
      show P * B = B - A * X * B by
        unfold P
        rw [Matrix.sub_mul, Matrix.one_mul], add_sub_cancel]

variable (h : ∀ a : R, ∃ b : R, a * b * a = a)

include h

theorem row {n : ℕ} (A : Mat R 1 n) : Exists A := by
  induction n with
  | zero => exact ⟨0, Matrix.ext fun _ j => j.elim0⟩
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let B := A.submatrix (Equiv.refl _) e
    have hb : Exists B := by
      rw [← Matrix.fromCols_toCols B]
      apply cols _ _ (ih _)
      intro D
      obtain ⟨b, hb⟩ := h (D 0 0)
      refine ⟨Matrix.of fun _ _ => b, Matrix.ext fun i j => ?_⟩
      simp [Matrix.mul_apply, Subsingleton.elim i (0 : Fin 1),
        Subsingleton.elim j (0 : Fin 1), hb]
    have ht := reindex (Equiv.refl _) e.symm hb
    simpa only [B, Matrix.submatrix_submatrix, Equiv.coe_refl, Equiv.self_comp_symm,
      Function.id_comp, Matrix.submatrix_id_id] using ht

theorem matrix {m n : ℕ} (A : Mat R m n) : Exists A := by
  induction m with
  | zero => exact ⟨0, Matrix.ext fun i _ => i.elim0⟩
  | succ m ih =>
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let B := A.submatrix e (Equiv.refl _)
    have hb : Exists B := by
      rw [← Matrix.fromRows_toRows B]
      exact rows _ _ (ih _) (row h)
    have ht := reindex e.symm (Equiv.refl _) hb
    simpa only [B, Matrix.submatrix_submatrix, Equiv.coe_refl, Equiv.self_comp_symm,
      Function.id_comp, Matrix.submatrix_id_id] using ht

end InnerInverse

end B0194
