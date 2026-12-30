module

public import B0191.Hyperlinear.CornerEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {S : Finset G} {U : G → UnitaryMatrix d}
  {A r P f : ComplexMatrix d} {κ α : ℝ}

def projectionError (S : Finset G) (U : G → UnitaryMatrix d) (κ : ℝ)
    (r A P : ComplexMatrix d) : ℝ :=
  4 * commutatorEnergy S U P + 2 * κ * ‖matrixVector (A * P)‖ ^ 2 +
    18 * (1 + 5 * κ) * ‖matrixVector ((1 - r) * P)‖ ^ 2

def HasCornerExpansion (S : Finset G) (U : G → UnitaryMatrix d)
    (P : ComplexMatrix d) (b : ℝ) : Prop :=
  ∀ q : ComplexMatrix d, star q = q → q * q = q → P * q = q →
    2 * q.trace.re ≤ P.trace.re → b * normalizedTrace q ≤ cornerEnergy S U P q

theorem IsProjectionStep.corner_bound
    (h : IsProjectionStep (commutatorEnergy S U) r A κ α f)
    (ha : A.PosSemidef) (hk : 0 < κ) (hr : star r = r) (hr' : r * r = r)
    (hp : star P = P) (hp' : P * P = P) (hle : P.rank ≤ f.rank)
    (hd : 0 < d) {q : ComplexMatrix d} (hq : star q = q) (hq' : q * q = q)
    (hpq : P * q = q) (ht : 2 * q.trace.re ≤ P.trace.re) :
    κ / 256 * normalizedTrace q - projectionError S U κ r A P ≤ cornerEnergy S U P q := by
  have hh : ‖matrixVector q‖ ^ 2 < 3 / 5 * ‖matrixVector f‖ ^ 2 := by
    have hu := matrixVector_projection_mono hp hp' h.1 h.2.1 hle
    have hf := sq_pos_of_pos (norm_pos_iff.mpr (matrixVector_ne_zero hd h.2.2.1))
    have ht' : 2 * ‖matrixVector q‖ ^ 2 ≤ ‖matrixVector P‖ ^ 2 := by
      rw [matrixVector_projection_sq hq hq', matrixVector_projection_sq hp hp', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)
    linarith only [hf, ht', hu]
  have hb := h.2.2.2.2.lower_bound ha hk hr hr' hq hq' hh
  have hu := commutatorEnergy_corner_bound S U hp hq hq' hpq
  have he : normalizedTrace q = ‖matrixVector q‖ ^ 2 :=
    (matrixVector_projection_sq hq hq').symm
  rw [he, projectionError]
  linarith only [hb, hu, mul_le_mul_of_nonneg_left (projection_mul_sq_le hq hq' hpq A) hk.le,
    mul_le_mul_of_nonneg_left (projection_mul_sq_le hq hq' hpq (1 - r))
      (show 0 ≤ 1 + 5 * κ by positivity)]

theorem IsProjectionStep.exists_corner
    (h : IsProjectionStep (commutatorEnergy S U) r A κ α f)
    (ha : A.PosSemidef) (hk : 0 < κ) (hr : star r = r) (hr' : r * r = r)
    (hp : star P = P) (hp' : P * P = P) (hle : P.rank ≤ f.rank)
    (hd : 0 < d) :
    ∃ e : ComplexMatrix d, star e = e ∧ e * e = e ∧ P * e = e ∧
      κ * (normalizedTrace P - normalizedTrace e) ≤ 4096 * projectionError S U κ r A P ∧
      HasCornerExpansion S U e (κ / 4096) := by
  let ξ := projectionError S U κ r A P
  let w (a : S) := P * (U a).val * P
  by_cases hb : 16 * ξ ≤ κ / 256 * normalizedTrace P
  · have hw (a : S) : w a * P = P * w a := by
      unfold w
      rw [mul_assoc _ P P, hp', ← mul_assoc P, ← mul_assoc P P, hp']
    have ht : 16 * ξ ≤ κ / 256 * (P.trace.re / Fintype.card (Fin d)) := by
      rw [Fintype.card_fin]
      exact hb
    obtain ⟨e, he, he', hpe, hl, _, hg⟩ :=
      Spectral.exists_subprojection_of_energy hp hp' hw (by positivity) ht
        (fun q hq hq' hpq hs => by
          rw [Fintype.card_fin]
          exact h.corner_bound ha hk hr hr' hp hp' hle hd hq hq' hpq hs)
    refine ⟨e, he, he', hpe, ?_, ?_⟩
    · have hξ : 0 ≤ ξ := by
        have := commutatorEnergy_nonneg S U P
        unfold ξ projectionError
        positivity
      rw [Fintype.card_fin] at hl
      rw [← normalizedTrace_sub]
      change 15 * (κ / 256) * normalizedTrace (P - e) ≤ 16 * ξ at hl
      change _ ≤ 4096 * ξ
      linarith only [hl, hξ]
    · intro q hq hq' heq hqle
      have hh := hg q hq hq' heq hqle
      have hep : e * P = e := Spectral.mul_eq_self_of_mul_eq_self hp he hpe
      have hew (a : S) : e * w a * e = e * (U a).val * e := by
        unfold w
        rw [← mul_assoc e, ← mul_assoc e, hep, mul_assoc _ P e, hpe]
      simp only [hew, Fintype.card_fin] at hh
      unfold normalizedTrace cornerEnergy
      linarith only [hh]
  · refine ⟨0, star_zero _, zero_mul _, mul_zero _, ?_, ?_⟩
    · have h₀ : normalizedTrace (0 : ComplexMatrix d) = 0 := by simp [normalizedTrace]
      rw [h₀]
      change _ ≤ 4096 * ξ
      linarith only [hb]
    · intro q _ _ hq _
      rw [zero_mul] at hq
      rw [← hq, cornerEnergy, Spectral.commutatorEnergy_zero]
      simp [normalizedTrace]

end

end B0191
