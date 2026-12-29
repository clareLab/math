module

public import B0184.Bound.Main

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P)

theorem cell_pointwise (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) [Nonempty A] {e : A × A}
    (he : e ∈ offDiagonal P) {ω : r.Ω} (hω : 0 < r.μ ω) (hZ : (r.X ω, r.Y ω) = e) :
    (log (recIncident r r.C e.1 (r.C ω)) + log (recIncident r r.C e.2 (r.C ω)) -
        2 * log (recMass r r.C e (r.C ω))) +
      (log (recIncident r r.D e.1 (r.D ω)) + log (recIncident r r.D e.2 (r.D ω)) -
        2 * log (recMass r r.D e (r.D ω))) -
      (log (incidentMass P e.1) + log (incidentMass P e.2) - 2 * log (P e)) -
      (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r e (r.C ω) (r.D ω))) ≤
      log (edgeRatio r e (r.C ω) (r.D ω)) := by
  have hw := (mem_offDiagonal.1 he).2
  have hc : 0 < recMass r r.C e (r.C ω) := by
    rw [← hZ]; exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.C ω)) hω
  have hd : 0 < recMass r r.D e (r.D ω) := by
    rw [← hZ]; exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.D ω)) hω
  have hc1 := hc.trans_le (recMass_le_incident_left r r.C he (r.C ω))
  have hc2 := hc.trans_le (recMass_le_incident_right r r.C he (r.C ω))
  have hd1 := hd.trans_le (recMass_le_incident_left r r.D he (r.D ω))
  have hd2 := hd.trans_le (recMass_le_incident_right r r.D he (r.D ω))
  have hb1 : 0 < incidentMass P e.1 :=
    lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  have hb2 : 0 < incidentMass P e.2 :=
    lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  have hV1 : log (vertexRef r e.1 (r.C ω) (r.D ω)) = log (recIncident r r.C e.1 (r.C ω)) +
      log (recIncident r r.D e.1 (r.D ω)) - log (incidentMass P e.1) := by
    unfold vertexRef
    rw [Real.log_div (by positivity) hb1.ne', Real.log_mul hc1.ne' hd1.ne']
  have hV2 : log (vertexRef r e.2 (r.C ω) (r.D ω)) = log (recIncident r r.C e.2 (r.C ω)) +
      log (recIncident r r.D e.2 (r.D ω)) - log (incidentMass P e.2) := by
    unfold vertexRef
    rw [Real.log_div (by positivity) hb2.ne', Real.log_mul hc2.ne' hd2.ne']
  have hG : log (cellRef r e (r.C ω) (r.D ω)) = log (recMass r r.C e (r.C ω)) +
      log (recMass r r.D e (r.D ω)) - log (P e) := by
    unfold cellRef
    rw [Real.log_div (by positivity) hw.ne', Real.log_mul hc.ne' hd.ne']
  have hV1p : 0 < vertexRef r e.1 (r.C ω) (r.D ω) := by unfold vertexRef; positivity
  have hV2p : 0 < vertexRef r e.2 (r.C ω) (r.D ω) := by unfold vertexRef; positivity
  have hGp : 0 < cellRef r e (r.C ω) (r.D ω) := by unfold cellRef; positivity
  have hK1 := vertexRef_le_refMax r e.1 (r.C ω) (r.D ω)
  have hK2 := vertexRef_le_refMax r e.2 (r.C ω) (r.D ω)
  have hl1 := Real.log_le_log hV1p hK1
  have hl2 := Real.log_le_log hV2p hK2
  have hW : log (edgeRatio r e (r.C ω) (r.D ω)) =
      log (min (vertexRef r e.1 (r.C ω) (r.D ω)) (vertexRef r e.2 (r.C ω) (r.D ω))) -
        log (cellRef r e (r.C ω) (r.D ω)) := by
    unfold edgeRatio
    rw [Real.log_div (lt_min hV1p hV2p).ne' hGp.ne']
  rw [hW]
  rcases le_total (vertexRef r e.1 (r.C ω) (r.D ω)) (vertexRef r e.2 (r.C ω) (r.D ω)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem incident_degree_bound : Statements.IncidentDegreeBound := by
  intro A _ P hP hdiag D hD1 hD r a ha
  have : Nonempty A := ⟨(Classical.choose (exists_pos_of_isLaw hP)).1⟩
  have hid := deficit_eq_parts r
  have hAC := ambiguity_le r r.C hP
  have hAD := ambiguity_le r r.D hP
  have hA0 := base_ambiguity_ge r hP hdiag
  have hF0 := divergence_ge r hP hdiag
  have hlog := overlap_log_bound r hP hdiag D hD1 hD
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
