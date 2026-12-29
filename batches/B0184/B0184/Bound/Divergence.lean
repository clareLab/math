module

public import B0184.Bound.Reference

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A]

omit [Fintype A] [Nonempty A] in
theorem cellRef_pos {ω : r.Ω} (h : 0 < r.μ ω) :
    0 < cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω) := by
  unfold cellRef
  have h1 : 0 < recMass r r.C (r.X ω, r.Y ω) (r.C ω) :=
    law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.C ω)) h
  have h2 : 0 < recMass r r.D (r.X ω, r.Y ω) (r.D ω) :=
    law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.D ω)) h
  have h3 := P_pos_of_mu r h
  positivity

omit [Nonempty A] in
theorem diag_vertexRef_ge (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (i : A) (c d : ℕ) :
    P (i, i) / incidentMass P i * cellRef r (i, i) c d ≤ vertexRef r i c d := by
  unfold vertexRef cellRef
  have hb : 0 < incidentMass P i :=
    lt_of_lt_of_le (hdiag i) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  have h1 : recMass r r.C (i, i) c ≤ recIncident r r.C i c :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => recMass_nonneg r r.C _ _)
  have h2 : recMass r r.D (i, i) d ≤ recIncident r r.D i d :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => recMass_nonneg r r.D _ _)
  rw [div_mul_div_comm, mul_comm (P (i, i)), mul_div_mul_right _ _ (hdiag i).ne']
  exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (recMass_nonneg r r.D _ _)
    (recIncident_nonneg r r.C i c)) hb.le

theorem refMax_pos (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) {ω : r.Ω} (h : 0 < r.μ ω) :
    0 < refMax r (r.C ω) (r.D ω) := by
  by_cases hxy : r.X ω = r.Y ω
  · have hb : 0 < incidentMass P (r.X ω) :=
      lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
    have hc := cellRef_pos r h
    rw [← hxy] at hc
    have := diag_vertexRef_ge r hP hdiag (r.X ω) (r.C ω) (r.D ω)
    have := vertexRef_le_refMax r (r.X ω) (r.C ω) (r.D ω)
    have : 0 < P (r.X ω, r.X ω) / incidentMass P (r.X ω) *
        cellRef r (r.X ω, r.X ω) (r.C ω) (r.D ω) := by
      have := hdiag (r.X ω)
      positivity
    linarith
  · have hmem : (r.X ω, r.Y ω) ∈ offDiagonal P := mem_offDiagonal.2 ⟨hxy, P_pos_of_mu r h⟩
    exact (cellRef_pos r h).trans_le (cellRef_le_refMax r hmem _ _)

omit [Nonempty A] in
theorem sum_diag_P (hP : IsLaw P) : ∑ i, P (i, i) = 1 - ∑ e ∈ offDiagonal P, P e := by
  have := sum_diag_offDiagonal hP.1 P fun _ h => h
  rw [hP.2] at this
  linarith

theorem divergence_ge (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) :
    (∑ i, incidentMass P i + ∑ e ∈ offDiagonal P, P e -
        ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d) -
      4 * ∑ e ∈ offDiagonal P, P e +
      ∑ e ∈ offDiagonal P, ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
        (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r e (r.C ω) (r.D ω))) else 0) ≤
      ∑ ω, r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
        log (recMass r r.C (r.X ω, r.Y ω) (r.C ω)) - log (recMass r r.D (r.X ω, r.Y ω) (r.D ω)) +
        log (P (r.X ω, r.Y ω))) := by
  set α := ∑ e ∈ offDiagonal P, P e
  have hpt : ∀ ω, r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
      log (recMass r r.C (r.X ω, r.Y ω) (r.C ω)) - log (recMass r r.D (r.X ω, r.Y ω) (r.D ω)) +
      log (P (r.X ω, r.Y ω))) =
      r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
        log (refMax r (r.C ω) (r.D ω))) +
      r.μ ω * (log (refMax r (r.C ω) (r.D ω)) -
        log (cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω))) := by
    intro ω
    rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have h1 : 0 < recMass r r.C (r.X ω, r.Y ω) (r.C ω) :=
        law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.C ω)) h0
      have h2 : 0 < recMass r r.D (r.X ω, r.Y ω) (r.D ω) :=
        law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.D ω)) h0
      have h3 := P_pos_of_mu r h0
      unfold cellRef
      rw [Real.log_div (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  rw [sum_congr rfl fun ω _ => hpt ω, sum_add_distrib]
  have ha : 1 - ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d ≤
      ∑ ω, r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
        log (refMax r (r.C ω) (r.D ω))) := by
    have hpt2 : ∀ ω, r.μ ω * (1 - refMax r (r.C ω) (r.D ω) /
        law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) ≤
        r.μ ω * (log (law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) -
          log (refMax r (r.C ω) (r.D ω))) := by
      intro ω
      rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        ring_nf
        exact le_refl 0
      · have hK := refMax_pos r hP hdiag h0
        have hpi := law_pos r.isLaw.1 (fun ω => (r.C ω, r.D ω)) h0
        have hl := Real.log_le_sub_one_of_pos (div_pos hK hpi)
        rw [Real.log_div hK.ne' hpi.ne'] at hl
        exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    have hs := sum_mul_div_law r.isLaw.1 (fun ω => (r.C ω, r.D ω)) (fun p => refMax r p.1 p.2)
    simp only at hs
    have e : ∑ ω, r.μ ω * (1 - refMax r (r.C ω) (r.D ω) /
        law r.μ (fun ω => (r.C ω, r.D ω)) (r.C ω, r.D ω)) =
        1 - ∑ p ∈ supportImage r.μ (fun ω => (r.C ω, r.D ω)), refMax r p.1 p.2 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, r.isLaw.2]
      rw [hs]
    have hsub : ∑ p ∈ supportImage r.μ (fun ω => (r.C ω, r.D ω)), refMax r p.1 p.2 ≤
        ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d := by
      rw [← sum_product']
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => refMax_nonneg r hP _ _
      obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
      exact mem_product.2 ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
    have := sum_le_sum fun ω (_ : ω ∈ univ) => hpt2 ω
    linarith
  have hb : ∑ ω, r.μ ω * (log (refMax r (r.C ω) (r.D ω)) -
      log (cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω))) ≥
      -2 * α + ∑ e ∈ offDiagonal P, ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
        (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r e (r.C ω) (r.D ω))) else 0) := by
    rw [sum_split_cells r]
    have hoff : ∀ e ∈ offDiagonal P, ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
        (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω)))
          else 0) =
        ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
          (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r e (r.C ω) (r.D ω))) else 0) :=
      fun e _ => sum_congr rfl fun ω _ => by split_ifs with h <;> simp [h]
    rw [sum_congr rfl hoff]
    have hdg : -2 * α ≤ ∑ ω, (if r.X ω = r.Y ω then r.μ ω *
        (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω)))
          else 0) := by
      set φ : A × A → ℝ := fun z => if z.1 = z.2 then log (P z / incidentMass P z.1) else 0
      have h1 : ∑ ω, r.μ ω * φ (r.X ω, r.Y ω) ≤ ∑ ω, (if r.X ω = r.Y ω then r.μ ω *
          (log (refMax r (r.C ω) (r.D ω)) - log (cellRef r (r.X ω, r.Y ω) (r.C ω) (r.D ω)))
            else 0) := by
        refine sum_le_sum fun ω _ => ?_
        simp only [φ]
        split_ifs with hxy
        · rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
          · rw [← h0]
            simp
          · refine mul_le_mul_of_nonneg_left ?_ h0.le
            have hc := cellRef_pos r h0
            have hb : 0 < incidentMass P (r.X ω) :=
              lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
            rw [← hxy] at hc ⊢
            have hv := diag_vertexRef_ge r hP hdiag (r.X ω) (r.C ω) (r.D ω)
            have hK := vertexRef_le_refMax r (r.X ω) (r.C ω) (r.D ω)
            have hq : 0 < P (r.X ω, r.X ω) / incidentMass P (r.X ω) := div_pos (hdiag _) hb
            have := Real.log_le_log (mul_pos hq hc) (hv.trans hK)
            rw [Real.log_mul hq.ne' hc.ne'] at this
            linarith
        · simp
      rw [sum_mul_comp r.isLaw.1 (fun ω => (r.X ω, r.Y ω)) φ, r.marginal] at h1
      have h2 : ∑ z ∈ supportImage r.μ (fun ω => (r.X ω, r.Y ω)), P z * φ z = ∑ z, P z * φ z := by
        apply sum_subset (subset_univ _)
        intro z _ hz
        have : P z = 0 := by
          rw [← congrFun r.marginal z]
          exact law_eq_zero_of_notMem r.isLaw.1 hz
        rw [this, zero_mul]
      rw [h2, sum_diag_offDiagonal hP.1 (fun z => P z * φ z) fun z h => by rw [h, zero_mul]] at h1
      have h3 : ∑ e ∈ offDiagonal P, P e * φ e = 0 :=
        sum_eq_zero fun e he => by simp [φ, (mem_offDiagonal.1 he).1]
      have h4 : ∑ i, (P (i, i) - incidentMass P i) ≤ ∑ i, P (i, i) * φ (i, i) := by
        refine sum_le_sum fun i _ => ?_
        simp only [φ, ite_true]
        have hb : 0 < incidentMass P i :=
          lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
        have hl := Real.log_le_sub_one_of_pos (div_pos hb (hdiag i))
        rw [Real.log_div hb.ne' (hdiag i).ne'] at hl
        rw [Real.log_div (hdiag i).ne' hb.ne']
        have : P (i, i) * (incidentMass P i / P (i, i) - 1) = incidentMass P i - P (i, i) := by
          rw [mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ (hdiag i).ne']
        nlinarith [mul_le_mul_of_nonneg_left hl (hdiag i).le]
      rw [sum_sub_distrib, sum_diag_P hP, sum_incidentMass hP] at h4
      linarith
    linarith
  have hsb := sum_incidentMass hP
  linarith

end B0184
