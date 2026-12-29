module

public import B0184.Bound.Cells

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) (R : r.Ω → ℕ)

def rowLaw (i : A) (c : ℕ) : ℝ := law r.μ (fun ω => (r.X ω, R ω)) (i, c)

def colLaw (j : A) (c : ℕ) : ℝ := law r.μ (fun ω => (r.Y ω, R ω)) (j, c)

theorem law_X_eq (i : A) : law r.μ r.X i = ∑ j, P (i, j) := by
  rw [law_eq_sum_pair r.μ r.X r.Y i]
  exact sum_congr rfl fun j _ => congrFun r.marginal (i, j)

theorem law_Y_eq (j : A) : law r.μ r.Y j = ∑ i, P (i, j) := by
  rw [law_eq_sum_pair' r.μ r.X r.Y j]
  exact sum_congr rfl fun i _ => congrFun r.marginal (i, j)

theorem rowMass_le_incident (hP : ∀ z, 0 ≤ P z) (i : A) (c : ℕ) :
    law r.μ (fun ω => (r.X ω, R ω)) (i, c) ≤ recIncident r R i c := by
  rw [rowMass, sum_row_split hP i (fun z => recMass r R z c) fun z h => recMass_eq_zero r R h c]
  unfold recIncident
  refine add_le_add_right ?_ _
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => recMass_nonneg r R _ _
  simp only [mem_filter] at hz
  simp [incidentCells, hz.1, hz.2]

theorem colMass_le_incident (hP : ∀ z, 0 ≤ P z) (j : A) (c : ℕ) :
    law r.μ (fun ω => (r.Y ω, R ω)) (j, c) ≤ recIncident r R j c := by
  rw [colMass, sum_col_split hP j (fun z => recMass r R z c) fun z h => recMass_eq_zero r R h c]
  unfold recIncident
  refine add_le_add_right ?_ _
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => recMass_nonneg r R _ _
  simp only [mem_filter] at hz
  simp [incidentCells, hz.1, hz.2]

omit [Fintype A] in
theorem P_pos_of_mu (r : Extension P) {ω : r.Ω} (h : 0 < r.μ ω) : 0 < P (r.X ω, r.Y ω) := by
  rw [← congrFun r.marginal]
  exact law_pos r.isLaw.1 (fun ω => (r.X ω, r.Y ω)) h

theorem sum_split_cells (F : r.Ω → ℝ) :
    ∑ ω, r.μ ω * F ω =
      ∑ ω, (if r.X ω = r.Y ω then r.μ ω * F ω else 0) +
        ∑ e ∈ offDiagonal P, ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * F ω else 0) := by
  have h1 : ∀ ω, r.μ ω * F ω = (if r.X ω = r.Y ω then r.μ ω * F ω else 0) +
      (if r.X ω = r.Y ω then 0 else r.μ ω * F ω) := fun ω => by split_ifs <;> ring
  rw [sum_congr rfl fun ω _ => h1 ω, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq]
  by_cases hxy : r.X ω = r.Y ω
  · have : (r.Y ω, r.Y ω) ∉ offDiagonal P := fun h => (mem_offDiagonal.1 h).1 rfl
    simp [hxy, this]
  · rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hmem : (r.X ω, r.Y ω) ∈ offDiagonal P := mem_offDiagonal.2 ⟨hxy, P_pos_of_mu r h0⟩
      simp [hxy, hmem]

theorem sum_row_off (hP : IsLaw P) :
    ∑ i, (law r.μ r.X i - P (i, i)) = ∑ e ∈ offDiagonal P, P e := by
  simp_rw [law_X_eq, sum_row_split hP.1 _ P fun _ h => h, add_sub_cancel_left]
  exact sum_fiberwise_of_maps_to (fun z _ => mem_univ z.1) P

theorem sum_col_off (hP : IsLaw P) :
    ∑ j, (law r.μ r.Y j - P (j, j)) = ∑ e ∈ offDiagonal P, P e := by
  simp_rw [law_Y_eq, sum_col_split hP.1 _ P fun _ h => h, add_sub_cancel_left]
  exact sum_fiberwise_of_maps_to (fun z _ => mem_univ z.2) P

theorem ambiguity_le (hP : IsLaw P) :
    ∑ ω, r.μ ω * (log (rowLaw r R (r.X ω) (R ω)) -
        log (recMass r R (r.X ω, r.Y ω) (R ω)) +
        log (colLaw r R (r.Y ω) (R ω)) -
        log (recMass r R (r.X ω, r.Y ω) (R ω))) ≤
      2 * ∑ e ∈ offDiagonal P, P e + ∑ e ∈ offDiagonal P, ∑ ω,
        (if (r.X ω, r.Y ω) = e then r.μ ω * (log (recIncident r R e.1 (R ω)) +
          log (recIncident r R e.2 (R ω)) - 2 * log (recMass r R e (R ω))) else 0) := by
  rw [sum_split_cells r]
  have hdiag : ∑ ω, (if r.X ω = r.Y ω then r.μ ω *
      (log (rowLaw r R (r.X ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω)) +
        log (colLaw r R (r.Y ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω))) else 0) ≤
      2 * ∑ e ∈ offDiagonal P, P e := by
    set φ : (A × A) × ℕ → ℝ := fun p => if p.1.1 = p.1.2 then
      (rowLaw r R p.1.1 p.2 - recMass r R p.1 p.2) +
        (colLaw r R p.1.2 p.2 - recMass r R p.1 p.2) else 0
    have hφ0 : ∀ p, 0 ≤ φ p := by
      intro p
      simp only [φ]
      split_ifs
      · have h1 : recMass r R p.1 p.2 ≤ rowLaw r R p.1.1 p.2 :=
          law_le_law r.isLaw.1 fun ω h => by
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨congrArg Prod.fst h.1, h.2⟩
        have h2 : recMass r R p.1 p.2 ≤ colLaw r R p.1.2 p.2 :=
          law_le_law r.isLaw.1 fun ω h => by
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨congrArg Prod.snd h.1, h.2⟩
        linarith
      · exact le_refl 0
    have step1 : ∑ ω, (if r.X ω = r.Y ω then r.μ ω *
        (log (rowLaw r R (r.X ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω)) +
          log (colLaw r R (r.Y ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω))) else 0) ≤
        ∑ ω, r.μ ω * (φ ((r.X ω, r.Y ω), R ω) /
          law r.μ (fun ω => ((r.X ω, r.Y ω), R ω)) ((r.X ω, r.Y ω), R ω)) := by
      refine sum_le_sum fun ω _ => ?_
      rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have hm : 0 < recMass r R (r.X ω, r.Y ω) (R ω) :=
          law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), R ω)) h0
        have hrow : recMass r R (r.X ω, r.Y ω) (R ω) ≤ rowLaw r R (r.X ω) (R ω) :=
          law_le_law r.isLaw.1 fun ω' h => by
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1.1, h.2⟩
        have hcol : recMass r R (r.X ω, r.Y ω) (R ω) ≤ colLaw r R (r.Y ω) (R ω) :=
          law_le_law r.isLaw.1 fun ω' h => by
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1.2, h.2⟩
        have l1 := Real.log_le_sub_one_of_pos (div_pos (hm.trans_le hrow) hm)
        have l2 := Real.log_le_sub_one_of_pos (div_pos (hm.trans_le hcol) hm)
        rw [Real.log_div (hm.trans_le hrow).ne' hm.ne'] at l1
        rw [Real.log_div (hm.trans_le hcol).ne' hm.ne'] at l2
        have e1 : rowLaw r R (r.X ω) (R ω) / recMass r R (r.X ω, r.Y ω) (R ω) - 1 =
            (rowLaw r R (r.X ω) (R ω) - recMass r R (r.X ω, r.Y ω) (R ω)) /
              recMass r R (r.X ω, r.Y ω) (R ω) := by field_simp
        have e2 : colLaw r R (r.Y ω) (R ω) / recMass r R (r.X ω, r.Y ω) (R ω) - 1 =
            (colLaw r R (r.Y ω) (R ω) - recMass r R (r.X ω, r.Y ω) (R ω)) /
              recMass r R (r.X ω, r.Y ω) (R ω) := by field_simp
        split_ifs with hxy
        · simp only [φ, hxy, ite_true]
          show r.μ ω * _ ≤ r.μ ω * (((rowLaw r R (r.Y ω) (R ω) - recMass r R (r.Y ω, r.Y ω) (R ω)) +
            (colLaw r R (r.Y ω) (R ω) - recMass r R (r.Y ω, r.Y ω) (R ω))) /
              recMass r R (r.Y ω, r.Y ω) (R ω))
          rw [hxy] at l1 l2 e1 e2
          rw [add_div, ← e1, ← e2]
          exact mul_le_mul_of_nonneg_left (by linarith) h0.le
        · simp [φ, hxy]
    rw [sum_mul_div_law r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), R ω)) φ] at step1
    have step2 : ∑ p ∈ supportImage r.μ (fun ω => ((r.X ω, r.Y ω), R ω)), φ p ≤
        ∑ z, ∑ c ∈ supportImage r.μ R, φ (z, c) := by
      rw [← sum_product']
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hφ0 p
      obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
      exact mem_product.2 ⟨mem_univ _, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
    have step3 : ∑ z, ∑ c ∈ supportImage r.μ R, φ (z, c) =
        ∑ i, ((law r.μ r.X i - P (i, i)) + (law r.μ r.Y i - P (i, i))) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single i]
      · simp only [φ, ite_true, sum_add_distrib, sum_sub_distrib, sum_recMass, rowLaw, colLaw]
        rw [sum_law_pair_snd r.isLaw.1 R r.X i, sum_law_pair_snd r.isLaw.1 R r.Y i]
      · intro j _ hj
        simp [φ, Ne.symm hj]
      · simp
    rw [step3, sum_add_distrib, sum_row_off r hP, sum_col_off r hP] at step2
    linarith
  have hoff : ∀ e ∈ offDiagonal P, ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω *
      (log (rowLaw r R (r.X ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω)) +
        log (colLaw r R (r.Y ω) (R ω)) - log (recMass r R (r.X ω, r.Y ω) (R ω))) else 0) ≤
      ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * (log (recIncident r R e.1 (R ω)) +
        log (recIncident r R e.2 (R ω)) - 2 * log (recMass r R e (R ω))) else 0) := by
    intro e _
    refine sum_le_sum fun ω _ => ?_
    split_ifs with he
    · rcases (r.isLaw.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have hrow0 : 0 < rowLaw r R (r.X ω) (R ω) := law_pos r.isLaw.1 (fun ω => (r.X ω, R ω)) h0
        have hcol0 : 0 < colLaw r R (r.Y ω) (R ω) := law_pos r.isLaw.1 (fun ω => (r.Y ω, R ω)) h0
        have h1 := Real.log_le_log hrow0 (rowMass_le_incident r R hP.1 (r.X ω) (R ω))
        have h2 := Real.log_le_log hcol0 (colMass_le_incident r R hP.1 (r.Y ω) (R ω))
        subst he
        simp only
        have h3 : log (rowLaw r R (r.X ω) (R ω)) ≤ log (recIncident r R (r.X ω) (R ω)) := h1
        have h4 : log (colLaw r R (r.Y ω) (R ω)) ≤ log (recIncident r R (r.Y ω) (R ω)) := h2
        exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    · exact le_refl 0
  have := sum_le_sum hoff
  linarith

end B0184
