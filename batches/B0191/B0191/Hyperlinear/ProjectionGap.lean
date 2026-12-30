module

public import B0191.Hyperlinear.ProjectionCompression

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {r A p Q y : ComplexMatrix d} {κ t : ℝ}

theorem resolvent_deficit (A p : ComplexMatrix d)
    (h : ¬7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (resolvent A * p)‖ ^ 2) :
    ‖matrixVector p‖ ^ 2 ≤ 256 * ‖matrixVector ((1 - resolvent A) * p)‖ ^ 2 := by
  let a := ‖matrixVector p‖
  let b := ‖matrixVector (resolvent A * p)‖
  let c := ‖matrixVector ((1 - resolvent A) * p)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ht : a ≤ b + c := by
    refine le_trans (le_of_eq ?_) (norm_add_le (matrixVector (resolvent A * p))
      (matrixVector ((1 - resolvent A) * p)))
    rw [← matrixVector_add, ← add_mul, add_sub_cancel, one_mul]
  have hu : b ≤ 15 / 16 * a := by
    apply (sq_le_sq₀ hb (by positivity)).mp
    change ¬7 / 8 * a ^ 2 ≤ b ^ 2 at h
    linarith only [h, sq_nonneg a]
  have hv : a ≤ 16 * c := by linarith only [hu, ht]
  change a ^ 2 ≤ 256 * c ^ 2
  linarith only [pow_le_pow_left₀ ha hv 2]

theorem resolvent_projection_distance (ha : A.PosSemidef) (p y : ComplexMatrix d) :
    ‖matrixVector ((1 - resolvent A) * p)‖ ^ 2 ≤
      2 * ‖matrixVector (p - y)‖ ^ 2 + 2 * ‖matrixVector (A * y)‖ ^ 2 := by
  have ht := resolvent_mul ha
  rw [mul_add, mul_one] at ht
  have he : (1 - resolvent A) * p =
      (1 - resolvent A) * (p - y) + resolvent A * (A * y) := by
    rw [mul_sub, ← mul_assoc, eq_sub_of_add_eq' ht, sub_add_cancel]
  rw [he]
  refine (matrixVector_add_sq_le _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (matrixVector_contraction
    (one_sub_resolvent_contraction ha) _) (by norm_num)) (mul_le_mul_of_nonneg_left
      (matrixVector_contraction (resolvent_contraction ha) _) (by norm_num))

theorem HasProjectionGap.lower_bound {S : Finset G} {U : G → UnitaryMatrix d}
    (h : HasProjectionGap (commutatorEnergy S U) r A κ t) (ha : A.PosSemidef)
    (hk : 0 < κ) (hr : star r = r) (hr' : r * r = r)
    (hy : star y = y) (hy' : y * y = y) (ht : ‖matrixVector y‖ ^ 2 < t) :
    κ / 128 * ‖matrixVector y‖ ^ 2 ≤ commutatorEnergy S U y +
      4 * κ * ‖matrixVector (A * y)‖ ^ 2 +
      36 * (1 + 5 * κ) * ‖matrixVector ((1 - r) * y)‖ ^ 2 := by
  obtain ⟨p, hp, hp', hrp, hl, hd⟩ := exists_projection_compression hr hr' hy hy'
  have he := projection_sq_sub_le hy hy' hp hp'
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub] at he
  have h₁ := mul_le_mul_of_nonneg_left he hk.le
  have h₂ := mul_le_mul_of_nonneg_left hd hk.le
  have h₃ := mul_nonneg hk.le (sq_nonneg ‖matrixVector (A * y)‖)
  have h₄ := mul_nonneg hk.le (sq_nonneg ‖matrixVector ((1 - r) * y)‖)
  by_cases hu : 7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (resolvent A * p)‖ ^ 2
  · have hb := h p hp hp' hrp hu (hl.trans_lt ht)
    linarith only [h₁, h₂, h₃, h₄, hb, hd, energy_sub_le S U y p]
  · have hb := mul_le_mul_of_nonneg_left (resolvent_deficit A p hu) hk.le
    have hc := mul_le_mul_of_nonneg_left (resolvent_projection_distance ha p y) hk.le
    linarith only [h₁, h₂, h₄, hb, hc, commutatorEnergy_nonneg S U y,
      sq_nonneg ‖matrixVector ((1 - r) * y)‖]

end

end B0191
