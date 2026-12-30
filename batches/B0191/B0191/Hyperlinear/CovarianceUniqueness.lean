module

public import B0191.Hyperlinear.CovarianceVariation

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {m : ℕ} {A B : ComplexMatrix m}

theorem resolventFunctional_strict (hm : 0 < m) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : resolventDifferential A (B - A) ≤ 0) (hne : B ≠ A) :
    resolventFunctional B < resolventFunctional A := by
  let X := resolvent A - resolvent B
  have hx : X ≠ 0 := by
    intro he
    have hr := sub_eq_zero.mp he
    have h₁ := mul_resolvent hb
    rw [← hr] at h₁
    have hu := congrArg (fun M => M * (1 + A)) h₁
    change (1 + B) * resolvent A * (1 + A) = 1 * (1 + A) at hu
    rw [mul_assoc, resolvent_mul ha, mul_one, one_mul] at hu
    exact hne (add_left_cancel hu)
  have hpos : 0 < normalizedTrace (X * (1 + B) * star X) := by
    have hh := normalizedTrace_nonneg (hb.mul_mul_conjTranspose_same X)
    rw [← Matrix.star_eq_conjTranspose] at hh
    rw [mul_add, mul_one, add_mul, normalizedTrace_add, normalizedTrace_mul_comm X,
      normalizedTrace_star_mul]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (norm_pos_iff.mpr (matrixVector_ne_zero hm hx))) hh
  have ht := congrArg normalizedTrace (resolvent_variation ha hb)
  rw [normalizedTrace_add, normalizedTrace_add] at ht
  rw [resolventDifferential, normalizedTrace_sub] at h
  unfold X at hpos
  unfold resolventFunctional
  linarith only [ht, hpos, h]

theorem IsMaximizingCovariance.unique {d : ℕ} {G : Type} {S : Finset G}
    {U : G → UnitaryMatrix d} {c ε : ℝ} {D E : ComplexMatrix (d * d)}
    (h : IsMaximizingCovariance S U ε c D) (hc : 0 < c) (hd : 0 < d)
    (he : covarianceBounds S U ε E) (hv : covarianceObjective c D ≤ covarianceObjective c E) :
    E = D := by
  have hm : 0 < d * d := Nat.mul_pos hd hd
  have hle : resolventFunctional (c • D) ≤ resolventFunctional (c • E) := by
    rw [covarianceObjective_normalized hc.le h.1.1, covarianceObjective_normalized hc.le he.1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc.le) (Nat.cast_nonneg _)
  have hh : c • E = c • D := by
    by_contra hn
    exact hle.not_gt (resolventFunctional_strict hm (h.1.1.smul hc.le) (he.1.smul hc.le)
      (h.differential hc he) hn)
  exact smul_right_injective _ hc.ne' hh

end

end B0191
