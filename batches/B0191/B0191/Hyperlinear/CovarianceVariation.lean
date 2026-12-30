module

public import B0191.Hyperlinear.CovarianceMaximum

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {G : Type} {d : ℕ} {S : Finset G} {U : G → UnitaryMatrix d} {c ε : ℝ}
  {D B : ComplexMatrix (d * d)}

def IsMaximizingCovariance (S : Finset G) (U : G → UnitaryMatrix d) (ε c : ℝ)
    (D : ComplexMatrix (d * d)) : Prop :=
  covarianceBounds S U ε D ∧
  ∀ B, covarianceBounds S U ε B → covarianceObjective c B ≤ covarianceObjective c D

theorem IsMaximizingCovariance.differential (h : IsMaximizingCovariance S U ε c D)
    (hc : 0 < c) (hb : covarianceBounds S U ε B) :
    resolventDifferential (c • D) (c • B - c • D) ≤ 0 := by
  apply resolventDifferential_nonpos (h.1.1.smul hc.le)
  intro s hs hs'
  let A := (1 - s) • D + s • B
  have ha : covarianceBounds S U ε A :=
    convex_covarianceBounds S U ε h.1 hb (sub_nonneg.mpr hs') hs.le (sub_add_cancel _ _)
  have he : c • D + s • (c • B - c • D) = c • A := by
    unfold A
    rw [smul_sub, smul_add, sub_smul, one_smul, smul_sub, smul_comm c s, smul_comm c s]
    abel
  rw [he]
  refine ⟨ha.1.smul hc.le, ?_⟩
  rw [covarianceObjective_normalized hc.le ha.1, covarianceObjective_normalized hc.le h.1.1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.2 A ha) hc.le)
    (Nat.cast_nonneg _)

theorem IsMaximizingCovariance.trace_bound (h : IsMaximizingCovariance S U ε c D)
    (hc : 0 < c) (hb : covarianceBounds S U ε B) (hd : 0 < d) :
    let R := resolvent (c • D)
    B.trace.re + (R * B * star R).trace.re ≤
      D.trace.re + (R * D * star R).trace.re := by
  let R := resolvent (c • D)
  have hh := h.differential hc hb
  rw [resolventDifferential, mul_sub, sub_mul, normalizedTrace_sub, normalizedTrace_sub,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    normalizedTrace_smul, normalizedTrace_smul, normalizedTrace_smul, normalizedTrace_smul] at hh
  have h₀ : 0 < ((d * d : ℕ) : ℝ) := by positivity
  have ht : c * (normalizedTrace B + normalizedTrace (R * B * star R)) ≤
      c * (normalizedTrace D + normalizedTrace (R * D * star R)) := by
    unfold R
    linarith only [hh]
  have hu := le_of_mul_le_mul_left ht hc
  unfold normalizedTrace at hu
  rw [← add_div, ← add_div] at hu
  exact (div_le_div_iff_of_pos_right h₀).mp hu

theorem exists_maximizing_family (hd : 0 < d) (S : Finset G) (U : G → UnitaryMatrix d)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (4 * d), ∃ X : Fin (d * d) → ComplexMatrix d,
      (IsContractiveFamily X ∧ ∀ g ∈ S, familyDisplacement X (U g) ≤ ε) ∧
      covarianceObjective c (familyCovariance X) = 3 * d / 2 ∧
      IsMaximizingCovariance S U ε c (familyCovariance X) := by
  obtain ⟨t, ht, A, ha, he, hm⟩ := exists_covariance_maximum hd S U hε
  obtain ⟨X, rfl, hx⟩ := exists_family_of_covarianceBounds hε ha
  exact ⟨t, ht, X, hx, he, ha, fun Y hy => (hm Y hy).trans_eq he.symm⟩

end

end B0191
