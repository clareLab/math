module

public import B0191.Hyperlinear.ProjectionSequence

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ}

theorem normalizedTrace_mul_comm (x y : ComplexMatrix d) :
    normalizedTrace (x * y) = normalizedTrace (y * x) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem normalizedTrace_mul_le (x y : ComplexMatrix d) :
    normalizedTrace (star x * y) ≤ ‖matrixVector x‖ ^ 2 + ‖matrixVector y‖ ^ 2 / 4 := by
  have he : normalizedTrace (star x * y) =
      RCLike.re (inner ℂ (matrixVector x) (matrixVector y)) := by
    rw [matrixVector_inner, normalizedTrace, RCLike.re_to_complex]
    simp
  rw [he]
  have hi := RCLike.re_le_norm (inner ℂ (matrixVector x) (matrixVector y))
  exact hi.trans ((norm_inner_le_norm _ _).trans (by
    linarith only [sq_nonneg (‖matrixVector x‖ - ‖matrixVector y‖ / 2)]))

def IsProjectionList (L : List (ComplexMatrix d)) : Prop :=
  ∀ p ∈ L, star p = p ∧ p * p = p

namespace IsProjectionList

variable {L : List (ComplexMatrix d)} (h : IsProjectionList L)

include h

theorem posSemidef : L.sum.PosSemidef := by
  induction L with
  | nil => exact Matrix.PosSemidef.zero
  | cons p l ih =>
    obtain ⟨hp, hp'⟩ := h p (List.mem_cons_self ..)
    rw [List.sum_cons]
    exact (projection_posSemidef hp hp').add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem sum_bound (X : ComplexMatrix d) (Y : ComplexMatrix d → ComplexMatrix d) :
    normalizedTrace (star X * (L.map fun p => p * Y p).sum) ≤
      normalizedTrace (star X * (L.sum * X)) +
        (L.map fun p => ‖matrixVector (Y p)‖ ^ 2).sum / 4 := by
  induction L with
  | nil => simp [normalizedTrace]
  | cons p l ih =>
    obtain ⟨hp, hp'⟩ := h p (List.mem_cons_self ..)
    have ht := normalizedTrace_mul_le (p * X) (Y p)
    have he : star (p * X) * (p * X) = star X * (p * X) := by
      rw [star_mul, hp, mul_assoc, ← mul_assoc p p, hp']
    rw [← normalizedTrace_star_mul (p * X), he, star_mul, hp, mul_assoc] at ht
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      add_mul, mul_add, mul_add, normalizedTrace_add, normalizedTrace_add]
    linarith only [ht, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem resolvent_sum_bound (Y : ComplexMatrix d → ComplexMatrix d) :
    ‖matrixVector (resolvent L.sum * (L.map fun p => p * Y p).sum)‖ ^ 2 ≤
      (L.map fun p => ‖matrixVector (Y p)‖ ^ 2).sum / 4 := by
  let B := (L.map fun p => p * Y p).sum
  let X := resolvent L.sum * B
  have he : B = X + L.sum * X := by
    conv_rhs => lhs; rw [← one_mul X]
    rw [← add_mul]
    unfold X
    rw [← mul_assoc, mul_resolvent h.posSemidef, one_mul]
  have ht := h.sum_bound X Y
  change normalizedTrace (star X * B) ≤ _ at ht
  rw [he, mul_add, normalizedTrace_add, normalizedTrace_star_mul] at ht
  exact le_of_add_le_add_left (by rw [add_comm]; exact ht)

end IsProjectionList

end

end B0191
