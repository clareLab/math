module

public import B0191.Hyperlinear.MaximalProjections
public import B0191.Hyperlinear.ProjectionEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace

variable {d : ℕ}

theorem projection_sum_sq {p q : ComplexMatrix d} (hp : star p = p) (h : p * q = 0) :
    ‖matrixVector (p + q)‖ ^ 2 = ‖matrixVector p‖ ^ 2 + ‖matrixVector q‖ ^ 2 := by
  have he : ⟪matrixVector p, matrixVector q⟫_ℂ = 0 := by
    rw [matrixVector_inner, hp, h, Matrix.trace_zero, zero_div]
  rw [matrixVector_add, norm_add_sq (𝕜 := ℂ), he, map_zero, mul_zero, add_zero]

theorem exists_projection_bound (F : ComplexMatrix d → ℝ) (q : ComplexMatrix d)
    {α b : ℝ} (hα : 0 < α) (h₀ : F 0 = 0)
    (h : ∀ (ι : Type) [Fintype ι] (p : ι → ComplexMatrix d), IsOrthogonalFamily p →
      ∑ i, F (p i) ≤ b) :
    ∃ r : ComplexMatrix d, star r = r ∧ r * r = r ∧ q * r = 0 ∧
      ‖matrixVector r‖ ^ 2 ≤ b / α ∧
      ∀ p : ComplexMatrix d, star p = p → p * p = p → q * p = 0 → r * p = 0 →
        F p ≤ α * ‖matrixVector p‖ ^ 2 := by
  obtain ⟨ι, _, p, hp, hb, hm⟩ := exists_maximal_projections
    (fun p => q * p = 0 ∧ α * ‖matrixVector p‖ ^ 2 < F p)
  refine ⟨∑ i, p i, hp.sum_star, hp.sum_idempotent, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => (hb i).2.1
  · rw [hp.sum_sq, le_div_iff₀ hα, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => (hb i).2.2.le).trans (h ι p hp)
  · intro x hx hx' hq hr
    by_cases hn : x = 0
    · rw [hn, h₀]
      positivity
    exact le_of_not_gt fun ht => hm x hx hx' hn hr ⟨hq, ht⟩

theorem exists_joint_projection_bound (F T : ComplexMatrix d → ℝ)
    {α β b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (h₀ : F 0 = 0) (ht : T 0 = 0)
    (h : ∀ (ι : Type) [Fintype ι] (p : ι → ComplexMatrix d), IsOrthogonalFamily p →
      (∑ i, F (p i)) ≤ b ∧ (∑ i, T (p i)) ≤ c) :
    ∃ r : ComplexMatrix d, star r = r ∧ r * r = r ∧
      ‖matrixVector (1 - r)‖ ^ 2 ≤ b / α + c / β ∧
      ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
        F p ≤ α * ‖matrixVector p‖ ^ 2 ∧ T p ≤ β * ‖matrixVector p‖ ^ 2 := by
  obtain ⟨q, hq, hq', _, h₁, hf⟩ := exists_projection_bound F 0 hα h₀
    (fun i _ p hp => (h i p hp).1)
  obtain ⟨s, hs, hs', hqs, h₂, hg⟩ := exists_projection_bound T q hβ ht
    (fun i _ p hp => (h i p hp).2)
  have hsq : s * q = 0 := by simpa only [star_mul, hq, hs, star_zero] using congrArg star hqs
  have he : (q + s) * (q + s) = q + s := by
    rw [add_mul, mul_add, mul_add, hq', hs', hqs, hsq, add_zero, zero_add]
  refine ⟨1 - (q + s), by rw [star_sub, star_one, star_add, hq, hs], ?_, ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  · rw [sub_sub_cancel, projection_sum_sq hq hqs]
    exact add_le_add h₁ h₂
  · intro p hp hp' hr
    have hqp : q * p = 0 := by
      rw [← hr, ← mul_assoc, mul_sub, mul_one, mul_add, hq', hqs, add_zero, sub_self, zero_mul]
    have hsp : s * p = 0 := by
      rw [← hr, ← mul_assoc, mul_sub, mul_one, mul_add, hs', hsq, zero_add, sub_self, zero_mul]
    exact ⟨hf p hp hp' (zero_mul _) hqp, hg p hp hp' hqp hsp⟩

end

end B0191
