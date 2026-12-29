module

public import B0184.Bound.Ambiguity

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P)

def vertexRef (i : A) (c d : ℕ) : ℝ :=
  recIncident r r.C i c * recIncident r r.D i d / incidentMass P i

def cellRef (z : A × A) (c d : ℕ) : ℝ := recMass r r.C z c * recMass r r.D z d / P z

def refSet (c d : ℕ) : Finset ℝ :=
  (univ.image fun i => vertexRef r i c d) ∪ ((offDiagonal P).image fun e => cellRef r e c d)

theorem refSet_nonempty [Nonempty A] (c d : ℕ) : (refSet r c d).Nonempty :=
  (univ_nonempty.image _).mono subset_union_left

def refMax [Nonempty A] (c d : ℕ) : ℝ := (refSet r c d).max' (refSet_nonempty r c d)

section Ref

variable [Nonempty A]

theorem vertexRef_le_refMax (i : A) (c d : ℕ) : vertexRef r i c d ≤ refMax r c d := by
  unfold refMax refSet
  exact le_max' _ _ (mem_union_left _ (mem_image_of_mem (fun i => vertexRef r i c d) (mem_univ i)))

theorem cellRef_le_refMax {e : A × A} (he : e ∈ offDiagonal P) (c d : ℕ) :
    cellRef r e c d ≤ refMax r c d := by
  unfold refMax refSet
  exact le_max' _ _ (mem_union_right _ (mem_image_of_mem (fun e => cellRef r e c d) he))

omit [Nonempty A] in
theorem vertexRef_nonneg (hP : IsLaw P) (i : A) (c d : ℕ) : 0 ≤ vertexRef r i c d := by
  unfold vertexRef
  have : 0 ≤ incidentMass P i := add_nonneg (hP.1 _) (sum_nonneg fun _ _ => hP.1 _)
  have := recIncident_nonneg r r.C i c
  have := recIncident_nonneg r r.D i d
  positivity

theorem refMax_nonneg (hP : IsLaw P) (c d : ℕ) : 0 ≤ refMax r c d :=
  (vertexRef_nonneg r hP (Classical.arbitrary A) c d).trans (vertexRef_le_refMax r _ c d)

theorem refMax_cases (c d : ℕ) : (∃ i, refMax r c d = vertexRef r i c d) ∨
    ∃ e ∈ offDiagonal P, refMax r c d = cellRef r e c d := by
  have h := max'_mem (refSet r c d) (refSet_nonempty r c d)
  rcases mem_union.1 h with h | h
  · obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact Or.inl ⟨i, hi.symm⟩
  · obtain ⟨e, he, hi⟩ := mem_image.1 h
    exact Or.inr ⟨e, he, hi.symm⟩

end Ref

theorem lawX_pos (hdiag : ∀ i, 0 < P (i, i)) (hP : IsLaw P) (i : A) : 0 < law r.μ r.X i := by
  rw [law_X_eq]
  exact lt_of_lt_of_le (hdiag i) (single_le_sum (fun j _ => hP.1 (i, j)) (mem_univ i))

theorem lawY_pos (hdiag : ∀ i, 0 < P (i, i)) (hP : IsLaw P) (j : A) : 0 < law r.μ r.Y j := by
  rw [law_Y_eq]
  exact lt_of_lt_of_le (hdiag j) (single_le_sum (fun i _ => hP.1 (i, j)) (mem_univ j))

theorem incidentMass_sub_lawX (hP : IsLaw P) (i : A) :
    incidentMass P i - law r.μ r.X i = ∑ z ∈ (offDiagonal P).filter (fun z => z.2 = i), P z := by
  rw [incidentMass_eq, incidentCells_split, law_X_eq, sum_row_split hP.1 i P fun _ h => h]
  ring

theorem incidentMass_sub_lawY (hP : IsLaw P) (j : A) :
    incidentMass P j - law r.μ r.Y j = ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = j), P z := by
  rw [incidentMass_eq, incidentCells_split, law_Y_eq, sum_col_split hP.1 j P fun _ h => h]
  ring

theorem base_ambiguity_ge (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) :
    ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) + log (incidentMass P e.2) -
        2 * log (P e)) - 2 * ∑ e ∈ offDiagonal P, P e ≤
      ∑ ω, r.μ ω * (log (law r.μ r.X (r.X ω)) - log (P (r.X ω, r.Y ω)) +
        log (law r.μ r.Y (r.Y ω)) - log (P (r.X ω, r.Y ω))) := by
  set g : A × A → ℝ := fun z => log (law r.μ r.X z.1) - log (P z) + log (law r.μ r.Y z.2) -
    log (P z) with hg
  have e1 : ∑ ω, r.μ ω * (log (law r.μ r.X (r.X ω)) - log (P (r.X ω, r.Y ω)) +
      log (law r.μ r.Y (r.Y ω)) - log (P (r.X ω, r.Y ω))) = ∑ z, P z * g z := by
    rw [show (∑ ω, r.μ ω * (log (law r.μ r.X (r.X ω)) - log (P (r.X ω, r.Y ω)) +
      log (law r.μ r.Y (r.Y ω)) - log (P (r.X ω, r.Y ω)))) =
      ∑ ω, r.μ ω * g (r.X ω, r.Y ω) from rfl, sum_mul_comp r.isLaw.1 (fun ω => (r.X ω, r.Y ω)) g]
    rw [r.marginal]
    apply sum_subset (subset_univ _)
    intro z _ hz
    have : P z = 0 := by
      rw [← congrFun r.marginal z]
      exact law_eq_zero_of_notMem r.isLaw.1 hz
    rw [this, zero_mul]
  rw [e1, sum_diag_offDiagonal hP.1 (fun z => P z * g z) fun z h => by rw [h, zero_mul]]
  have hd : 0 ≤ ∑ i, P (i, i) * g (i, i) := by
    refine sum_nonneg fun i _ => mul_nonneg (hP.1 _) ?_
    simp only [hg]
    have h1 := Real.log_le_log (hdiag i) (show P (i, i) ≤ law r.μ r.X i by
      rw [law_X_eq]; exact single_le_sum (fun j _ => hP.1 (i, j)) (mem_univ i))
    have h2 := Real.log_le_log (hdiag i) (show P (i, i) ≤ law r.μ r.Y i by
      rw [law_Y_eq]; exact single_le_sum (fun j _ => hP.1 (j, i)) (mem_univ i))
    linarith
  have hrow : ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) - log (law r.μ r.X e.1)) ≤
      ∑ e ∈ offDiagonal P, P e := by
    rw [← sum_fiberwise_of_maps_to (fun z _ => mem_univ z.1)
      (fun e => P e * (log (incidentMass P e.1) - log (law r.μ r.X e.1)))]
    calc ∑ i, ∑ e ∈ (offDiagonal P).filter (fun z => z.1 = i),
          P e * (log (incidentMass P e.1) - log (law r.μ r.X e.1))
        = ∑ i, (∑ e ∈ (offDiagonal P).filter (fun z => z.1 = i), P e) *
            (log (incidentMass P i) - log (law r.μ r.X i)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun e he => ?_
          rw [(mem_filter.1 he).2]
      _ ≤ ∑ i, (incidentMass P i - law r.μ r.X i) := by
          refine sum_le_sum fun i _ => ?_
          have hx := lawX_pos r hdiag hP i
          have hb : law r.μ r.X i ≤ incidentMass P i := by
            have := incidentMass_sub_lawX r hP i
            have : 0 ≤ ∑ z ∈ (offDiagonal P).filter (fun z => z.2 = i), P z :=
              sum_nonneg fun _ _ => hP.1 _
            linarith
          have ho : ∑ e ∈ (offDiagonal P).filter (fun z => z.1 = i), P e ≤ law r.μ r.X i := by
            rw [law_X_eq, sum_row_split hP.1 i P fun _ h => h]
            linarith [hP.1 (i, i)]
          have ho0 : 0 ≤ ∑ e ∈ (offDiagonal P).filter (fun z => z.1 = i), P e :=
            sum_nonneg fun _ _ => hP.1 _
          have hl := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hb) hx)
          rw [Real.log_div (hx.trans_le hb).ne' hx.ne'] at hl
          have : (∑ e ∈ (offDiagonal P).filter (fun z => z.1 = i), P e) *
              (incidentMass P i / law r.μ r.X i - 1) ≤ incidentMass P i - law r.μ r.X i := by
            rw [div_sub_one hx.ne', mul_div_assoc']
            rw [div_le_iff₀ hx]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hl ho0]
      _ = ∑ e ∈ offDiagonal P, P e := by
          simp_rw [incidentMass_sub_lawX r hP]
          exact sum_fiberwise_of_maps_to (fun z _ => mem_univ z.2) P
  have hcol : ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.2) - log (law r.μ r.Y e.2)) ≤
      ∑ e ∈ offDiagonal P, P e := by
    rw [← sum_fiberwise_of_maps_to (fun z _ => mem_univ z.2)
      (fun e => P e * (log (incidentMass P e.2) - log (law r.μ r.Y e.2)))]
    calc ∑ j, ∑ e ∈ (offDiagonal P).filter (fun z => z.2 = j),
          P e * (log (incidentMass P e.2) - log (law r.μ r.Y e.2))
        = ∑ j, (∑ e ∈ (offDiagonal P).filter (fun z => z.2 = j), P e) *
            (log (incidentMass P j) - log (law r.μ r.Y j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun e he => ?_
          rw [(mem_filter.1 he).2]
      _ ≤ ∑ j, (incidentMass P j - law r.μ r.Y j) := by
          refine sum_le_sum fun j _ => ?_
          have hx := lawY_pos r hdiag hP j
          have hb : law r.μ r.Y j ≤ incidentMass P j := by
            have := incidentMass_sub_lawY r hP j
            have : 0 ≤ ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = j), P z :=
              sum_nonneg fun _ _ => hP.1 _
            linarith
          have ho : ∑ e ∈ (offDiagonal P).filter (fun z => z.2 = j), P e ≤ law r.μ r.Y j := by
            rw [law_Y_eq, sum_col_split hP.1 j P fun _ h => h]
            linarith [hP.1 (j, j)]
          have ho0 : 0 ≤ ∑ e ∈ (offDiagonal P).filter (fun z => z.2 = j), P e :=
            sum_nonneg fun _ _ => hP.1 _
          have hl := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hb) hx)
          rw [Real.log_div (hx.trans_le hb).ne' hx.ne'] at hl
          have : (∑ e ∈ (offDiagonal P).filter (fun z => z.2 = j), P e) *
              (incidentMass P j / law r.μ r.Y j - 1) ≤ incidentMass P j - law r.μ r.Y j := by
            rw [div_sub_one hx.ne', mul_div_assoc']
            rw [div_le_iff₀ hx]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hl ho0]
      _ = ∑ e ∈ offDiagonal P, P e := by
          simp_rw [incidentMass_sub_lawY r hP]
          exact sum_fiberwise_of_maps_to (fun z _ => mem_univ z.1) P
  have eoff : ∑ e ∈ offDiagonal P, P e * g e =
      ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) + log (incidentMass P e.2) -
        2 * log (P e)) -
      ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.1) - log (law r.μ r.X e.1)) -
      ∑ e ∈ offDiagonal P, P e * (log (incidentMass P e.2) - log (law r.μ r.Y e.2)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [hg]
    ring
  linarith

end B0184
