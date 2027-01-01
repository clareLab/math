module

public import B0201.Compactness
public import B0201.Tensor
public import B0201.Stabilized
public import B0201.Components
public import B0201.Rows
public import B0201.Necklace
public import B0201.Threshold
public import B0201.ErasureChannel
public import B0201.Duality

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem Tinf_transpose (hP : IsLaw P) : Tinf (transpose P) = Tinf P := by
  have h : ∀ m : ℕ, T (power (transpose P) m) = T (power P m) := fun m => by
    rw [show power (transpose P) m = transpose (power P m) from funext fun _ => rfl]
    exact B0185.T_transpose _ (isLaw_power hP m)
  simp only [Tinf, rate, h]

theorem stabilized_copy_coupling_bound : Statements.CopyCouplingBound := by
  intro A B _ _ P hP
  obtain ⟨h1, h2, _, h4⟩ := stabilized_copy_bound P hP
  exact ⟨(copy_coupling_bound P hP).2.1, fun P' hP' => (copy_bound_additive P P' hP hP').1,
    (copy_bound_additive P P hP hP).2, h1, h2, h4⟩

theorem meeting_component_dual_bounds : Statements.MeetingComponentDualBounds := by
  intro A B _ _ P hP
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := explicit_copy_bounds P hP
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, (copy_bound_duality P hP).2,
    copy_bound_equality.1 P hP⟩

theorem disjoint_rows_columns : Statements.DisjointRowsColumns := by
  intro A B _ _ P hP
  refine ⟨fun x x' hd => ?_, fun y y' hd => ?_⟩
  · obtain ⟨a1, a2, _, a4, a5, a6, a7, a8⟩ := (disjoint_rows_linear P hP).1 x x' hd
    exact ⟨a1, a5, a6, a1.trans a2, a4, a7, a8⟩
  · have hT := isLaw_transpose' hP
    obtain ⟨a1, a2, _, a4, a5, a6, a7, a8⟩ := (disjoint_rows_linear (transpose P) hT).1 y y' hd
    rw [Tinf_transpose hP] at a2 a7 a8
    rw [B0185.T_transpose P hP] at a8
    refine ⟨a1, a5, a6, a1.trans a2, fun n hn r => ?_, a7, a8⟩
    calc _ ≤ _ := a4 n hn (transposeExtension r _ (power_transpose P n))
      _ = r.costT := transposeExtension_costT r _ _

theorem neg_log_one_sub_missProb_necklaceLaw (k : ℕ) :
    -log (1 - missProb (necklaceLaw k)) = log (((k : ℝ) + 3) / 3) := by
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  have h1 : 1 - missProb (necklaceLaw k) = 3 / ((k : ℝ) + 3) := by
    rw [← sum_rowMass_mul_meetMass isLaw_necklaceLaw]
    simp only [rowMass_necklaceLaw, meetMass_necklaceLaw, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [h1, show ((k : ℝ) + 3) / 3 = (3 / ((k : ℝ) + 3))⁻¹ by field_simp, Real.log_inv]

theorem copy_bound_examples : Statements.CopyBoundExamples := by
  refine ⟨copy_bound_equality.2.1, fun k => ?_, copy_bound_threshold, erasure_row_bound⟩
  obtain ⟨h1, h2, h3⟩ := copy_bound_equality.2.2 k
  exact ⟨h1, h2, meetBound_necklaceLaw, neg_log_one_sub_missProb_necklaceLaw k, h3⟩

end B0201
