module

public import B0191.Hyperlinear.ResolventEstimate

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ}

theorem matrixVector_add_sq_le (A B : ComplexMatrix d) :
    ‖matrixVector (A + B)‖ ^ 2 ≤ 2 * ‖matrixVector A‖ ^ 2 + 2 * ‖matrixVector B‖ ^ 2 := by
  rw [matrixVector_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖matrixVector A‖ - ‖matrixVector B‖)]

namespace IsProjectionList

variable {L : List (ComplexMatrix d)} (h : IsProjectionList L)

include h

theorem resolvent_sum_mul (Y : ComplexMatrix d → ComplexMatrix d) :
    ‖matrixVector (resolvent L.sum * (L.map fun p => p * Y p).sum * resolvent L.sum)‖ ^ 2 ≤
      (L.map fun p => ‖matrixVector (Y p)‖ ^ 2).sum / 4 := by
  rw [← matrixVector_star_norm, star_mul, show star (resolvent L.sum) = resolvent L.sum from
    (resolvent_posDef h.posSemidef).isHermitian]
  refine (matrixVector_contraction (resolvent_contraction h.posSemidef) _).trans ?_
  rw [matrixVector_star_norm]
  exact h.resolvent_sum_bound Y

theorem resolvent_commutator (u : ComplexMatrix d) :
    ‖matrixVector (u * resolvent L.sum - resolvent L.sum * u)‖ ^ 2 ≤
      (L.map fun p => ‖matrixVector (u * p - p * u)‖ ^ 2).sum := by
  let R := resolvent L.sum
  let Y (p : ComplexMatrix d) := u * p - p * u
  let Z (p : ComplexMatrix d) := star (Y p)
  let A := (L.map fun p => p * Y p).sum
  let B := (L.map fun p => p * Z p).sum
  have he : u * L.sum - L.sum * u = A + star B := by
    unfold A B
    induction L with
    | nil => simp
    | cons p l ih =>
      have ⟨hp, hp'⟩ := h p (List.mem_cons_self ..)
      have hh : u * p - p * u = p * Y p + star (p * Z p) := by
        rw [star_mul, hp, show star (Z p) = Y p from star_star _]
        unfold Y
        rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc p p, mul_assoc u p p, hp', mul_assoc p u p]
        abel
      rw [List.sum_cons, mul_add, add_mul, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, star_add, add_sub_add_comm, hh,
        ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      abel
  have hr : star R = R := (resolvent_posDef h.posSemidef).isHermitian
  have hx : u * R - R * u = -(R * A * R + star (R * B * R)) := by
    rw [star_mul, star_mul, hr, ← mul_assoc R (star B) R, ← add_mul, ← mul_add, ← he]
    have h₁ : R * L.sum = 1 - R := by
      have hh := resolvent_mul h.posSemidef
      rw [mul_add, mul_one] at hh
      exact eq_sub_of_add_eq' hh
    have h₂ : L.sum * R = 1 - R := by
      have hh := mul_resolvent h.posSemidef
      rw [add_mul, one_mul] at hh
      exact eq_sub_of_add_eq' hh
    rw [mul_sub, sub_mul, ← mul_assoc R L.sum u, h₁, mul_assoc R (u * L.sum),
      mul_assoc u L.sum R, h₂, mul_sub, mul_one, mul_sub, sub_mul, one_mul, sub_mul,
      mul_assoc]
    abel
  have hb := h.resolvent_sum_mul Z
  simp only [Z, matrixVector_star_norm] at hb
  rw [hx, show ∀ x : ComplexMatrix d, matrixVector (-x) = -matrixVector x from
    fun x => by rw [matrixVector, matrixVector, ← smul_neg]; rfl, norm_neg]
  refine (matrixVector_add_sq_le _ _).trans ?_
  rw [matrixVector_star_norm]
  change 2 * ‖matrixVector (R * A * R)‖ ^ 2 + 2 * ‖matrixVector (R * B * R)‖ ^ 2 ≤
    (L.map fun p => ‖matrixVector (Y p)‖ ^ 2).sum
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.resolvent_sum_mul Y) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)

theorem energy_resolvent {G : Type} (S : Finset G) (U : G → UnitaryMatrix d) :
    commutatorEnergy S U (resolvent L.sum) ≤ (L.map (commutatorEnergy S U)).sum := by
  let D (g : G) (p : ComplexMatrix d) :=
    ‖matrixVector ((U g).val * p - p * (U g).val)‖ ^ 2
  have he (l : List (ComplexMatrix d)) :
      (∑ g ∈ S, (l.map (D g)).sum) / (4 * S.card) = (l.map (commutatorEnergy S U)).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
      rfl
  rw [← he, commutatorEnergy]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ =>
    h.resolvent_commutator (U g).val) (by positivity)

end IsProjectionList

end

end B0191
