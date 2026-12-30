module

public import B0191.Hyperlinear.ProjectionSelection

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ}

def IsProjectionSequence (E : ComplexMatrix d → ℝ) (r A : ComplexMatrix d)
    (κ α : ℝ) (L : List (ComplexMatrix d)) : Prop :=
  (∀ l f t, L = l ++ f :: t → IsProjectionStep E r (A + l.sum) κ α f) ∧
  (∀ u : ℝ, HasProjectionGap E r (A + L.sum) κ u) ∧
  (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 17 * normalizedTrace (resolvent A) ∧
  (L.map E).sum ≤ 2 * α * (L.map fun p => ‖matrixVector p‖ ^ 2).sum

theorem exists_projection_sequence_aux {E : ComplexMatrix d → ℝ} {r : ComplexMatrix d}
    {κ α : ℝ} (hd : 0 < d)
    (step : ∀ A : ComplexMatrix d, A.PosSemidef →
      (∀ u : ℝ, HasProjectionGap E r A κ u) ∨
      ∃ f, IsProjectionStep E r A κ α f ∧
        ‖matrixVector f‖ ^ 2 ≤ 17 * (normalizedTrace (resolvent A) -
          normalizedTrace (resolvent (A + f))))
    (n : ℕ) {A : ComplexMatrix d} (ha : A.PosSemidef)
    (hn : 17 * normalizedTrace (resolvent A) * d < n) :
    ∃ L, IsProjectionSequence E r A κ α L := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  induction n generalizing A with
  | zero =>
    rw [Nat.cast_zero] at hn
    have := normalizedTrace_nonneg (resolvent_posDef ha).posSemidef
    exact (hn.not_ge (by positivity)).elim
  | succ n ih =>
    rcases step A ha with h | ⟨f, hf, he⟩
    · have h₀ := normalizedTrace_nonneg (resolvent_posDef ha).posSemidef
      exact ⟨[], by simp [IsProjectionSequence, h, h₀]⟩
    have hb := projection_posSemidef hf.1 hf.2.1
    have ht := projection_sq_ge hd hf.1 hf.2.1 hf.2.2.1
    have hm : 17 * normalizedTrace (resolvent (A + f)) * d < n := by
      rw [Nat.cast_succ] at hn
      linarith only [hn, (div_le_iff₀ hd').mp (ht.trans he)]
    obtain ⟨L, hs, hg, hl, hu⟩ := ih (ha.add hb) hm
    refine ⟨f :: L, ?_, ?_, ?_, ?_⟩
    · intro l g t h
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        rw [List.sum_nil, add_zero, ← h.1]
        exact hf
      | cons x l =>
        simp only [List.cons_append, List.cons.injEq] at h
        rw [List.sum_cons, ← add_assoc, ← h.1]
        exact hs l g t h.2
    · rw [List.sum_cons, ← add_assoc]
      exact hg
    · rw [List.map_cons, List.sum_cons]
      linarith
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
      exact add_le_add hf.2.2.2.1 hu

theorem HasProjectionImprovement.exists_sequence {G : Type} {S : Finset G}
    {U : G → UnitaryMatrix d} {κ α ε : ℝ} (h : HasProjectionImprovement S U κ α ε)
    (hd : 0 < d) (hk : 0 < κ) (hα : 0 < α) :
    ∃ (r : ComplexMatrix d) (L : List (ComplexMatrix d)), star r = r ∧ r * r = r ∧
      ‖matrixVector (1 - r)‖ ^ 2 ≤ ε ∧
      IsProjectionSequence (commutatorEnergy S U) r 0 κ α L ∧
      (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 17 ∧
      (L.map (commutatorEnergy S U)).sum ≤ 34 * α := by
  classical
  obtain ⟨r, hr, hr', hb, hh⟩ := h
  let E := commutatorEnergy S U
  have h₀ : E 0 = 0 := by simp [E, commutatorEnergy, matrixVector_norm_sq]
  have hi : normalizedTrace (resolvent (0 : ComplexMatrix d)) = 1 := by
    simpa [resolvent] using normalizedTrace_one hd
  have hn : 17 * normalizedTrace (resolvent (0 : ComplexMatrix d)) * d < ↑(17 * d + 1 : ℕ) := by
    rw [hi]
    push_cast
    linarith
  have hex : ∃ L, IsProjectionSequence E r 0 κ α L := by
    refine exists_projection_sequence_aux hd ?_ _ Matrix.PosSemidef.zero hn
    intro A ha
    by_cases ht : ∃ p, star p = p ∧ p * p = p ∧ IsCandidate E r A κ p
    · exact Or.inr (exists_projection_step h₀ hd ha hk hα hh ht)
    exact Or.inl fun _ => projection_gap_of_minimal h₀ fun p hp hp' h =>
      (ht ⟨p, hp, hp', h⟩).elim
  obtain ⟨L, hl⟩ := hex
  have ht := hl.2.2.1
  rw [hi, mul_one] at ht
  refine ⟨r, L, hr, hr', hb, hl, ht, hl.2.2.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left ht hα.le]

end

end B0191
