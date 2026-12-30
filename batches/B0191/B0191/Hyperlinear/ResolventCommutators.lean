module

public import B0191.Hyperlinear.CommutatorIncrement
public import B0191.Statements.Estimates

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ}

theorem sum_resolventCommutator (u : ComplexMatrix d) (m : ℕ)
    (p : ℕ → ComplexMatrix d) (c : ℕ → ℝ)
    (h : ∀ i < m, star (p i) = p i ∧ p i * p i = p i ∧ 1 ≤ c i) :
    let A := fun i => ∑ j ∈ Finset.range i, c j • p j
    (∑ i ∈ Finset.range m, ‖matrixVector (resolventCommutator (A i) u * p i)‖ ^ 2) ≤
      97 * ∑ i ∈ Finset.range m, c i * ‖matrixVector (u * p i - p i * u)‖ ^ 2 := by
  let A := fun i => ∑ j ∈ Finset.range i, c j • p j
  have ha (i : ℕ) (hi : i ≤ m) : (A i).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun j hj => ?_
    obtain ⟨hp, hp', hc⟩ := h j ((Finset.mem_range.mp hj).trans_le hi)
    exact (projection_posSemidef hp hp').smul (zero_le_one.trans hc)
  let D (i : ℕ) := ‖matrixVector (resolventCommutator (A i) u * p i)‖ ^ 2
  let E (i : ℕ) := c i * ‖matrixVector (u * p i - p i * u)‖ ^ 2
  have ht (i : ℕ) (hi : i ≤ m) :
      24 * commutatorForm (A i) u + (∑ j ∈ Finset.range i, D j) ≤
        97 * ∑ j ∈ Finset.range i, E j := by
    induction i with
    | zero => simp [A, commutatorForm, traceForm, normalizedTrace]
    | succ i ih =>
      have hi' : i < m := hi
      obtain ⟨hp, hp', hc⟩ := h i hi'
      have hs : A (i + 1) = A i + c i • p i := Finset.sum_range_succ _ i
      rw [hs, Finset.sum_range_succ, Finset.sum_range_succ]
      have hh : 24 * commutatorForm (A i + c i • p i) u + D i ≤
          24 * commutatorForm (A i) u + 97 * E i := by
        unfold E
        rw [← mul_assoc]
        exact commutatorForm_increment (ha i hi'.le) hp hp' hc u
      linarith only [hh, ih hi'.le]
  exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24)
    (commutatorForm_nonneg (ha m le_rfl) u))).trans (ht m le_rfl)

theorem resolventCommutators : Statements.ResolventCommutators := by
  intro d hd u m p c h
  have hh := sum_resolventCommutator u m p c h
  dsimp only [resolventCommutator, resolvent] at hh
  simp only [matrixVector_norm_sq, ← mul_div_assoc, ← Finset.sum_div] at hh
  exact (div_le_div_iff_of_pos_right (show (0 : ℝ) < d by exact_mod_cast hd)).mp hh

end

end B0191
