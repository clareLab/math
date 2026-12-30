module

public import B0191.Hyperlinear.ResolventTrace

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ}

def IsCandidate (E : ComplexMatrix d → ℝ) (r A : ComplexMatrix d) (κ : ℝ)
    (p : ComplexMatrix d) : Prop :=
  p ≠ 0 ∧ r * p = p ∧ 7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (resolvent A * p)‖ ^ 2 ∧
    E p < κ / 64 * ‖matrixVector p‖ ^ 2

def HasProjectionGap (E : ComplexMatrix d → ℝ) (r A : ComplexMatrix d) (κ t : ℝ) : Prop :=
  ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
    7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (resolvent A * p)‖ ^ 2 →
    ‖matrixVector p‖ ^ 2 < t → κ / 64 * ‖matrixVector p‖ ^ 2 ≤ E p

def IsProjectionStep (E : ComplexMatrix d → ℝ) (r A : ComplexMatrix d) (κ α : ℝ)
    (f : ComplexMatrix d) : Prop :=
  star f = f ∧ f * f = f ∧ f ≠ 0 ∧ E f ≤ 2 * α * ‖matrixVector f‖ ^ 2 ∧
    HasProjectionGap E r A κ (3 / 5 * ‖matrixVector f‖ ^ 2)

theorem projection_gap_of_minimal {E : ComplexMatrix d → ℝ} (h₀ : E 0 = 0)
    {r A : ComplexMatrix d} {κ t : ℝ}
    (h : ∀ p, star p = p → p * p = p → IsCandidate E r A κ p → t ≤ ‖matrixVector p‖ ^ 2) :
    HasProjectionGap E r A κ t := by
  intro p hp hp' hr hu ht
  by_cases hn : p = 0
  · simp [hn, h₀, matrixVector_norm_sq]
  exact le_of_not_gt fun he => ht.not_ge (h p hp hp' ⟨hn, hr, hu, he⟩)

theorem exists_projection_step {E : ComplexMatrix d → ℝ} (h₀ : E 0 = 0)
    {r A : ComplexMatrix d} {κ α : ℝ} (hd : 0 < d) (ha : A.PosSemidef)
    (hk : 0 < κ) (hα : 0 < α)
    (h : ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
      E p ≤ κ / 64 * ‖matrixVector p‖ ^ 2 →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤ 18 * E p ∧
        23 / 32 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector f‖ ^ 2 ∧
        ‖matrixVector f‖ ^ 2 ≤ 41 / 32 * ‖matrixVector p‖ ^ 2 ∧
        E f ≤ α * ‖matrixVector p‖ ^ 2)
    (hc : ∃ p, star p = p ∧ p * p = p ∧ IsCandidate E r A κ p) :
    ∃ f, IsProjectionStep E r A κ α f ∧
      ‖matrixVector f‖ ^ 2 ≤ 17 * (normalizedTrace (resolvent A) -
        normalizedTrace (resolvent (A + f))) := by
  obtain ⟨p, hp, hp', ⟨hn, hr, hu, he⟩, hmin⟩ := exists_least_projection _ hc
  obtain ⟨f, hf, hf', hdist, hlo, hhi, henergy⟩ := h p hp hp' hr he.le
  have ht := sq_pos_of_pos (norm_pos_iff.mpr (matrixVector_ne_zero hd hn))
  have hfn : f ≠ 0 := by
    intro hz
    have hz' : matrixVector (0 : ComplexMatrix d) = 0 := by
      simpa only [sub_self] using matrixVector_sub (0 : ComplexMatrix d) 0
    rw [hz, hz', norm_zero] at hlo
    linarith
  have hh : ‖matrixVector (f - p)‖ ^ 2 ≤ 9 / 32 * ‖matrixVector p‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hdist, he]
  have hw := projection_overlap_lower (resolvent_contraction ha) hu hh
  have hv := resolvent_trace_decrease ha hf hf'
  refine ⟨f, ⟨hf, hf', hfn, ?_, projection_gap_of_minimal h₀ ?_⟩, ?_⟩
  · linarith only [henergy, mul_le_mul_of_nonneg_left hlo hα.le,
      mul_nonneg hα.le ht.le]
  · intro q hq hq' hq''
    exact le_trans (by linarith only [ht, hhi]) (hmin q hq hq' hq'')
  · linarith only [hv, hw, hhi, ht]

end

end B0191
