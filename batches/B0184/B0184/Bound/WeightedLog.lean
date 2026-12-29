module

public import B0184.Bound.Weighted

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A] {δ : ℝ}

theorem weighted_log_bound (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (hδ : 0 < δ)
    (hD : ∀ i, ∑ e ∈ incidentCells P i, P e ≤ δ) :
    ∑ e ∈ offDiagonal P, P e * log (edgeOverlap r e / P e) ≤
      (∑ e ∈ offDiagonal P, P e * log (δ / P e)) +
      (∑ i, incidentMass P i + ∑ e ∈ offDiagonal P, P e -
        ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d) -
      ∑ e ∈ offDiagonal P, P e := by
  have hs := (div_le_iff₀' hδ).mpr (sum_weighted_overlap_le r hP hdiag hδ hD)
  refine le_trans ?_ (sub_le_sub_right (add_le_add_right hs _) _)
  rw [sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  have hp := (mem_offDiagonal.mp he).2
  have hl := edgeOverlap_pos r hP hdiag he
  have h := Real.log_le_sub_one_of_pos (div_pos hl hδ)
  rw [Real.log_div hl.ne' hδ.ne'] at h
  rw [Real.log_div hl.ne' hp.ne', Real.log_div hδ.ne' hp.ne', mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem weighted_incident_bound (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (hδ : 0 < δ)
    (hD : ∀ i, ∑ e ∈ incidentCells P i, P e ≤ δ)
    (a : A × A → ℝ) (ha : ∀ e ∈ offDiagonal P,
      max (incidentMass P e.1) (incidentMass P e.2) ≤ a e * P e) :
    r.ingletonDeficit ≤ (∑ e ∈ offDiagonal P, P e) * 9 +
      (∑ e ∈ offDiagonal P, P e * log (δ / P e)) +
      ∑ e ∈ offDiagonal P, P e * min (r.condInfoAt e) (4 + log (1 + log (a e))) := by
  have hid := deficit_eq_parts r
  have hAC := ambiguity_le r r.C hP
  have hAD := ambiguity_le r r.D hP
  have hA0 := base_ambiguity_ge r hP hdiag
  have hF0 := divergence_ge r hP hdiag
  have hlog := weighted_log_bound r hP hdiag hδ hD
  have hedge : ∀ e ∈ offDiagonal P,
      ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * (log (recIncident r r.C e.1 (r.C ω)) +
          log (recIncident r r.C e.2 (r.C ω)) - 2 * log (recMass r r.C e (r.C ω))) else 0) +
        ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * (log (recIncident r r.D e.1 (r.D ω)) +
          log (recIncident r r.D e.2 (r.D ω)) - 2 * log (recMass r r.D e (r.D ω))) else 0) -
        P e * (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e)) -
        ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
          (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r e (r.C ω) (r.D ω))) else 0) ≤
      P e * (min (r.condInfoAt e) (4 + log (1 + log (a e))) +
        log (edgeOverlap r e / P e)) := by
    intro e he
    refine le_trans ?_ (edge_bound r hP hdiag he (ha e he))
    have hPe : P e * (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e)) =
        ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
          (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e)) else 0) := by
      have h := law_cell_sum r e
      calc P e * (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e))
          = (∑ ω, if (r.X ω, r.Y ω) = e then r.μ ω else 0) *
            (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e)) := by
            rw [← h]
        _ = _ := by
            rw [sum_mul]
            exact sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hPe, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with hZ
    · rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have := cell_pointwise r hP hdiag he h0 hZ
        have := mul_le_mul_of_nonneg_left this h0.le
        linarith
    · simp
  have hsum := sum_le_sum hedge
  simp only [sum_add_distrib, sum_sub_distrib, mul_add] at hsum
  have hsplit : ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) +
      log (incidentMass P e.2) - 2 * log (P e)) =
      ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) + log (incidentMass P e.2) -
        2 * log (P e)) := rfl
  rw [hid]
  linarith [hsum, hAC, hAD, hA0, hF0, hlog]

end B0184
