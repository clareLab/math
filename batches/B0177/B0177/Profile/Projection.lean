module

public import B0177.Envelope.LinearSystem

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R] {m n : ℕ}

theorem IsVonNeumannRegular.column_inverse (h : IsVonNeumannRegular R) (X : RM R m 1) :
    ∃ Y : RM R 1 m, X * Y * X = X := by
  obtain ⟨c, hc⟩ := h.exists_coefficients Finset.univ fun i => X i 0
  refine ⟨Matrix.of fun _ i => c i, ?_⟩
  rw [Matrix.mul_assoc]
  ext i j
  rw [Subsingleton.elim j 0]
  simpa only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply,
    Fin.default_eq_zero] using hc i (Finset.mem_univ _)

theorem IsVonNeumannRegular.matrix_inverse (h : IsVonNeumannRegular R) (A : RM R m n) :
    ∃ B : RM R n m, A * B * A = A := by
  let e (i : Fin n) : RM R n 1 := Matrix.of fun j _ => (1 : RM R n n) j i
  have he (X : RM R m n) (i : Fin n) (j : Fin m) : (X * e i) j 0 = X j i := by
    change (X * (1 : RM R n n)) j i = _
    rw [Matrix.mul_one]
  have hs : ∀ s : Finset (Fin n), ∃ B : RM R n m,
      ∀ i ∈ s, A * B * (A * e i) = A * e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨B, hB⟩ := ih
      let D := 1 - A * B
      let X := D * (A * e i)
      obtain ⟨Y, hY⟩ := h.column_inverse X
      let C := B + (e i - B * (A * e i)) * Y * D
      have hc : A * C = A * B + X * Y * D := by
        have hx : A * (e i - B * (A * e i)) = X := by
          unfold X D
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        unfold C
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hx]
      refine ⟨C, fun j hj => ?_⟩
      rw [hc, Matrix.add_mul, Matrix.mul_assoc (X * Y)]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change A * B * (A * e j) + X * Y * X = _
        rw [hY]
        unfold X D
        rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
      · have hz : D * (A * e j) = 0 := by
          rw [show D = 1 - A * B from rfl, Matrix.sub_mul, Matrix.one_mul, hB j hj, sub_self]
        rw [hz, Matrix.mul_zero, add_zero, hB j hj]
  obtain ⟨B, hB⟩ := hs Finset.univ
  refine ⟨B, Matrix.ext fun j i => ?_⟩
  rw [← he (A * B * A) i j, Matrix.mul_assoc (A * B), hB i (Finset.mem_univ _), he]

theorem IsVonNeumannRegular.projection (h : IsVonNeumannRegular R) (A : RM R m n) :
    ∃ (E : RM R m m) (B : RM R n m), E * E = E ∧ E * A = A ∧ A * B = E := by
  obtain ⟨B, hB⟩ := h.matrix_inverse A
  exact ⟨A * B, B, by rw [← Matrix.mul_assoc, hB], hB, rfl⟩

end B0177
