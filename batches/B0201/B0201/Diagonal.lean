module

public import B0201.Rows
public import B0185.Verify

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Transpose

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

omit [Fintype A] [Fintype B] in
theorem adjacent_transpose {z w : A × B} (h : Adjacent P z w) :
    Adjacent (transpose P) z.swap w.swap :=
  ⟨h.1, h.2.1, h.2.2.symm⟩

omit [Fintype A] [Fintype B] in
theorem reflTransGen_transpose {z w : A × B} (h : Relation.ReflTransGen (Adjacent P) z w) :
    Relation.ReflTransGen (Adjacent (transpose P)) z.swap w.swap := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (adjacent_transpose e)

theorem component_eq_iff {z w : A × B} (hw : 0 < P w) :
    component P z = component P w ↔ Relation.ReflTransGen (Adjacent P) z w := by
  refine ⟨fun h => ?_, component_eq⟩
  have hm : w ∈ component P w := mem_filter.2 ⟨mem_univ w, hw, .refl⟩
  rw [← h] at hm
  exact (mem_filter.1 hm).2.2

theorem componentEntropy_transpose (hP : IsLaw P) :
    componentEntropy (transpose P) = componentEntropy P := by
  have e := entropy_equiv hP.1 (Equiv.prodComm B A) (component (transpose P))
  have e' : entropy (transpose P) (component (transpose P)) =
      entropy P (fun w => component (transpose P) w.swap) := e
  unfold componentEntropy
  rw [e']
  refine entropy_congr hP.1 fun z w _ hw => ?_
  have hw' : 0 < transpose P w.swap := hw
  show component (transpose P) z.swap = component (transpose P) w.swap ↔
    component P z = component P w
  rw [component_eq_iff hw', component_eq_iff hw]
  constructor
  · intro h
    have h' := reflTransGen_transpose (P := transpose P) h
    rwa [show transpose (transpose P) = P from rfl, Prod.swap_swap, Prod.swap_swap] at h'
  · exact reflTransGen_transpose

end Transpose

section Equality

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem copy_bound_of_equality (hP : IsLaw P) (h : E P + T P = M P) :
    T P = Tinf P ∧ Tinf P = rowCopyBound P ∧ rowCopyBound P = colCopyBound P ∧
      colCopyBound P = componentEntropy P := by
  have hc := B0185.R0485 P hP
  have hT : T P = componentEntropy P := hc.1.1 h
  have hTi : Tinf P = componentEntropy P := hc.2.1.1 h
  have hs := stabilized_copy_bound P hP
  have h1 := componentEntropy_le_rowCopyBound hP
  have h2 : componentEntropy P ≤ colCopyBound P := by
    rw [← componentEntropy_transpose hP]
    exact componentEntropy_le_rowCopyBound (isLaw_transpose' hP)
  have h3 := (le_max_left (rowCopyBound P) (colCopyBound P)).trans hs.2.1
  have h4 := (le_max_right (rowCopyBound P) (colCopyBound P)).trans hs.2.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Equality

section Diagonal

variable {n : ℕ}

theorem diagonalLaw_transpose : transpose (diagonalLaw n) = diagonalLaw n := by
  funext z
  simp only [transpose, diagonalLaw, eq_comm]

theorem rowMass_diagonalLaw (i : Fin n) : rowMass (diagonalLaw n) i = 1 / (n : ℝ) := by
  simp [rowMass, diagonalLaw]

theorem isLaw_diagonalLaw (hn : 0 < n) : IsLaw (diagonalLaw n) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold diagonalLaw
    split_ifs
    · positivity
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp only [show ∀ i : Fin n, ∑ j, diagonalLaw n (i, j) = 1 / (n : ℝ) from
      rowMass_diagonalLaw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 hn.ne')

theorem rowsMeet_diagonalLaw (hn : 0 < n) (i i' : Fin n) :
    RowsMeet (diagonalLaw n) i i' ↔ i = i' := by
  constructor
  · rintro ⟨y, h1, h2⟩
    unfold diagonalLaw at h1 h2
    split_ifs at h1 h2 with e1 e2
    · exact e1.trans e2.symm
    all_goals exact absurd ‹(0 : ℝ) < 0› (lt_irrefl 0)
  · rintro rfl
    exact ⟨i, by simp [diagonalLaw, hn], by simp [diagonalLaw, hn]⟩

theorem meetMass_diagonalLaw (hn : 0 < n) (i : Fin n) :
    meetMass (diagonalLaw n) i = 1 / (n : ℝ) := by
  have e : univ.filter (RowsMeet (diagonalLaw n) i) = {i} := by
    ext i'
    simp [rowsMeet_diagonalLaw hn, eq_comm]
  rw [meetMass, e, sum_singleton, rowMass_diagonalLaw]

theorem meetBound_diagonalLaw (hn : 0 < n) : meetBound (diagonalLaw n) = log n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [meetBound, rowMass_diagonalLaw, meetMass_diagonalLaw hn, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv, neg_neg]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]

theorem missProb_diagonalLaw (hn : 0 < n) :
    -log (1 - missProb (diagonalLaw n)) = log n := by
  rw [← sum_rowMass_mul_meetMass (isLaw_diagonalLaw hn)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [rowMass_diagonalLaw, meetMass_diagonalLaw hn, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : ℝ) * (1 / n * (1 / n)) = (n : ℝ)⁻¹ by field_simp, Real.log_inv, neg_neg]

theorem T_diagonalLaw_le (hn : 0 < n) : T (diagonalLaw n) ≤ log n := by
  have hP := isLaw_diagonalLaw hn
  let r := Extension.ofRecords (diagonalLaw n) (diagonalLaw n) hP Prod.fst Prod.snd Prod.fst
    Prod.fst (law_pair_self _)
  have hc : condMutualInfo (diagonalLaw n) Prod.fst Prod.snd Prod.fst = 0 := by
    unfold condMutualInfo
    rw [entropy_congr hP.1 (f := fun z : Fin n × Fin n => (z.1, z.1)) (g := Prod.fst)
        fun _ _ _ _ => by simp,
      entropy_congr hP.1 (f := fun z : Fin n × Fin n => (z.1, z.2, z.1))
        (g := fun z => (z.2, z.1)) fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto]
    ring
  have hm : mutualInfo (diagonalLaw n) Prod.fst Prod.fst = entropy (diagonalLaw n) Prod.fst := by
    unfold mutualInfo
    rw [entropy_congr hP.1 (f := fun z : Fin n × Fin n => (z.1, z.1)) (g := Prod.fst)
      fun _ _ _ _ => by simp]
    ring
  have hH : entropy (diagonalLaw n) Prod.fst = log n := by
    rw [entropy_eq_sum_univ hP.1]
    simp only [← rowMass_eq_law, rowMass_diagonalLaw, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, negMulLog, one_div, Real.log_inv]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  calc T (diagonalLaw n) ≤ r.costT := T_le r
    _ = costTOf (diagonalLaw n) Prod.fst Prod.snd Prod.fst Prod.fst := Extension.ofRecords_costT
    _ = log n := by
      unfold costTOf
      rw [hc, hm, hH]
      ring

theorem diagonal_equality (hn : 0 < n) :
    T (diagonalLaw n) = log n ∧ Tinf (diagonalLaw n) = log n ∧
      rowCopyBound (diagonalLaw n) = log n ∧ colCopyBound (diagonalLaw n) = log n ∧
      -log (1 - missProb (diagonalLaw n)) = log n := by
  have hP := isLaw_diagonalLaw hn
  have h1 := meetBound_le_rowCopyBound hP
  rw [meetBound_diagonalLaw hn] at h1
  have h2 := (le_max_left _ _).trans (stabilized_copy_bound _ hP).2.1
  have h3 := Tinf_le_T (diagonalLaw n)
  have h4 := T_diagonalLaw_le hn
  have hc : colCopyBound (diagonalLaw n) = rowCopyBound (diagonalLaw n) := by
    rw [colCopyBound, diagonalLaw_transpose]
  refine ⟨by linarith, by linarith, by linarith, by rw [hc]; linarith,
    missProb_diagonalLaw hn⟩

end Diagonal

end B0201
