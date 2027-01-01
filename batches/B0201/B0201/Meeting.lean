module

public import B0201.Stabilized

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Sums

variable {Ω α : Type} [Fintype Ω] [Fintype α]

theorem sum_mul_comp_law (μ : Ω → ℝ) (f : Ω → α) (φ : α → ℝ) :
    ∑ ω, μ ω * φ (f ω) = ∑ a, law μ f a * φ a := by
  simp_rw [law_def, sum_mul]
  rw [← sum_fiberwise univ f (fun ω => μ ω * φ (f ω))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

end Sums

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem rowMass_eq_law (P : Table A B) (x : A) : rowMass P x = law P Prod.fst x := by
  rw [law_fst_pair P Prod.fst Prod.snd x, law_pair_self]
  rfl

theorem isLaw_rowMass (hP : IsLaw P) : IsLaw (rowMass P) := by
  have h : rowMass P = law P Prod.fst := funext (rowMass_eq_law P)
  rw [h]
  exact isLaw_law hP _

theorem rowMass_nonneg (hP : IsLaw P) (x : A) : 0 ≤ rowMass P x := (isLaw_rowMass hP).1 x

theorem law_first_eq {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (x : A) :
    law Q (fun z => z.1) x = rowMass P x := by
  rw [law_fst_pair Q (fun z => z.1) (fun z => z.2.2) x, hQ.2.1]
  rfl

theorem law_second_eq {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (x : A) :
    law Q (fun z => z.2.1) x = rowMass P x := by
  rw [law_fst_pair Q (fun z => z.2.1) (fun z => z.2.2) x, hQ.2.2]
  rfl

theorem le_first {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (z : A × A × B) :
    Q z ≤ P (z.1, z.2.2) := by
  rw [← hQ.2.1]
  exact single_le_sum (f := Q) (fun w _ => hQ.1.1 w) (by simp)

theorem le_second {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (z : A × A × B) :
    Q z ≤ P (z.2.1, z.2.2) := by
  rw [← hQ.2.2]
  exact single_le_sum (f := Q) (fun w _ => hQ.1.1 w) (by simp)

theorem rowsMeet_of_pos {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) {z : A × A × B}
    (hz : 0 < Q z) : RowsMeet P z.1 z.2.1 :=
  ⟨z.2.2, hz.trans_le (le_first hQ z), hz.trans_le (le_second hQ z)⟩

omit [Fintype A] in
theorem rowsMeet_self {x : A} (hx : 0 < rowMass P x) : RowsMeet P x x := by
  by_contra h
  have : ∀ y, P (x, y) ≤ 0 := fun y => by
    by_contra hy
    exact h ⟨y, lt_of_not_ge hy, lt_of_not_ge hy⟩
  have : rowMass P x ≤ 0 := sum_nonpos fun y _ => this y
  linarith

theorem rowMass_le_meetMass (hP : IsLaw P) {x : A} (hx : 0 < rowMass P x) :
    rowMass P x ≤ meetMass P x :=
  single_le_sum (f := rowMass P) (fun _ _ => rowMass_nonneg hP _)
    (mem_filter.2 ⟨mem_univ x, rowsMeet_self hx⟩)

theorem meetMass_pos (hP : IsLaw P) {x : A} (hx : 0 < rowMass P x) : 0 < meetMass P x :=
  hx.trans_le (rowMass_le_meetMass hP hx)

theorem meetMass_le_one (hP : IsLaw P) (x : A) : meetMass P x ≤ 1 := by
  rw [← (isLaw_rowMass hP).2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => rowMass_nonneg hP _

theorem sum_rowMass_mul_meetMass (hP : IsLaw P) :
    ∑ x, rowMass P x * meetMass P x = 1 - missProb P := by
  have h : ∀ x, rowMass P x * meetMass P x +
      ∑ x' ∈ univ.filter (fun x' => ¬ RowsMeet P x x'), rowMass P x * rowMass P x' =
        rowMass P x := fun x => by
    rw [meetMass, mul_sum, sum_filter_add_sum_filter_not, ← mul_sum, (isLaw_rowMass hP).2,
      mul_one]
  have hs := sum_congr rfl fun x (_ : x ∈ univ) => h x
  rw [sum_add_distrib, (isLaw_rowMass hP).2] at hs
  unfold missProb
  linarith

theorem missProb_nonneg (hP : IsLaw P) : 0 ≤ missProb P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (rowMass_nonneg hP _) (rowMass_nonneg hP _)

theorem missProb_lt_one (hP : IsLaw P) : missProb P < 1 := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < rowMass P x := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have := (isLaw_rowMass hP).2
    have : ∑ x, rowMass P x ≤ 0 := sum_nonpos fun x _ => h x
    linarith
  have hpos : 0 < ∑ x, rowMass P x * meetMass P x := by
    refine lt_of_lt_of_le (mul_pos hx (meetMass_pos hP hx))
      (single_le_sum (f := fun x => rowMass P x * meetMass P x) (fun x' _ => ?_) (mem_univ x))
    exact mul_nonneg (rowMass_nonneg hP x') (sum_nonneg fun _ _ => rowMass_nonneg hP _)
  rw [sum_rowMass_mul_meetMass hP] at hpos
  linarith

theorem neg_log_le_meetBound (hP : IsLaw P) : -log (1 - missProb P) ≤ meetBound P := by
  have h := sum_mul_log_le_log (isLaw_rowMass hP) (meetMass P) fun x hx => meetMass_pos hP hx
  rw [sum_rowMass_mul_meetMass hP] at h
  have e : meetBound P = -∑ x, rowMass P x * log (meetMass P x) := by
    rw [meetBound, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  linarith

theorem meetBound_le_copyInfo (hP : IsLaw P) {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    meetBound P ≤ copyInfo Q := by
  have hμ := hQ.1
  let f₁ : A × A × B → A := fun z => z.1
  let f₂ : A × A × B → A := fun z => z.2.1
  let F : A × A × B → ℝ := fun z =>
    law Q (fun w => (f₁ w, f₂ w)) (f₁ z, f₂ z) * meetMass P z.1
  let G : A × A × B → ℝ := fun z => rowMass P z.1 * rowMass P z.2.1
  have hp1 : ∀ z, 0 < Q z → 0 < rowMass P z.1 := fun z hz => by
    rw [← law_first_eq hQ]
    exact law_pos hμ.1 f₁ hz
  have hp2 : ∀ z, 0 < Q z → 0 < rowMass P z.2.1 := fun z hz => by
    rw [← law_second_eq hQ]
    exact law_pos hμ.1 f₂ hz
  have hF : ∀ z, 0 < Q z → 0 < F z := fun z hz =>
    mul_pos (law_pos hμ.1 (fun w => (f₁ w, f₂ w)) hz) (meetMass_pos hP (hp1 z hz))
  have hG : ∀ z, 0 < Q z → 0 < G z := fun z hz => mul_pos (hp1 z hz) (hp2 z hz)
  have hsum : ∑ z, Q z * (G z / F z) ≤ 1 := by
    have e : ∑ z, Q z * (G z / F z) = ∑ s ∈ supportImage Q (fun w => (f₁ w, f₂ w)),
        rowMass P s.1 * rowMass P s.2 / meetMass P s.1 := by
      rw [← sum_mul_div_law hμ.1 (fun w => (f₁ w, f₂ w))
        (fun s => rowMass P s.1 * rowMass P s.2 / meetMass P s.1)]
      refine sum_congr rfl fun z _ => ?_
      simp only [F, G, f₁, f₂]
      rw [div_div, mul_comm (meetMass P z.1)]
    rw [e]
    have hsub : supportImage Q (fun w => (f₁ w, f₂ w)) ⊆
        univ.filter (fun s : A × A => 0 < rowMass P s.1 ∧ RowsMeet P s.1 s.2) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := mem_supportImage.1 hs
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hp1 z hz, rowsMeet_of_pos hQ hz⟩
    calc ∑ s ∈ supportImage Q (fun w => (f₁ w, f₂ w)),
          rowMass P s.1 * rowMass P s.2 / meetMass P s.1
        ≤ ∑ s ∈ univ.filter (fun s : A × A => 0 < rowMass P s.1 ∧ RowsMeet P s.1 s.2),
          rowMass P s.1 * rowMass P s.2 / meetMass P s.1 :=
          sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
            div_nonneg (mul_nonneg (rowMass_nonneg hP _) (rowMass_nonneg hP _))
              (sum_nonneg fun _ _ => rowMass_nonneg hP _)
      _ = ∑ x, if 0 < rowMass P x then rowMass P x else 0 := by
          rw [sum_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : 0 < rowMass P x
          · simp only [hx, true_and, ite_true]
            rw [← sum_filter, ← sum_div, ← mul_sum]
            change rowMass P x * meetMass P x / meetMass P x = rowMass P x
            rw [mul_div_assoc, div_self (meetMass_pos hP hx).ne', mul_one]
          · simp [hx]
      _ = 1 := by
          rw [← (isLaw_rowMass hP).2]
          refine sum_congr rfl fun x _ => ?_
          split_ifs with hx
          · rfl
          · exact (le_antisymm (not_lt.1 hx) (rowMass_nonneg hP x)).symm
  have hnn := sum_mul_log_div_nonneg hμ F G hF hG hsum
  have e1 : copyInfo Q = ∑ z, Q z * log (law Q (fun w => (f₁ w, f₂ w)) (f₁ z, f₂ z) /
      (law Q f₁ (f₁ z) * law Q f₂ (f₂ z))) := mutualInfo_eq hμ.1 f₁ f₂
  have e2 : meetBound P = ∑ z, Q z * (-log (meetMass P z.1)) := by
    rw [sum_mul_comp_law Q f₁ (fun x => -log (meetMass P x)), meetBound]
    exact sum_congr rfl fun x _ => by rw [law_first_eq hQ]
  have e3 : ∑ z, Q z * log (F z / G z) = copyInfo Q - meetBound P := by
    rw [e1, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (hμ.1 z).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have ha := law_pos hμ.1 (fun w => (f₁ w, f₂ w)) h0
      have hm := meetMass_pos hP (hp1 z h0)
      have hg : 0 < rowMass P z.1 * rowMass P z.2.1 := hG z h0
      simp only [F, G, f₁, f₂] at ha ⊢
      rw [law_first_eq hQ, law_second_eq hQ, mul_div_right_comm,
        Real.log_mul (div_pos ha hg).ne' hm.ne']
      ring
  linarith

theorem meetBound_le_rowCopyBound (hP : IsLaw P) : meetBound P ≤ rowCopyBound P :=
  le_rowCopyBound hP fun _ hQ => meetBound_le_copyInfo hP hQ

theorem entropy_bound_le_copyInfo (hP : IsLaw P) {Q : A × A × B → ℝ}
    (hQ : IsCopyCoupling P Q) : 2 * M P - hY P ≤ copyInfo Q := by
  have hμ := hQ.1
  have h1 : entropy Q (fun z => z.1) = hX P := hQ.firstExtension.entropy_source hP Prod.fst
  have h2 : entropy Q (fun z => z.2.1) = hX P := hQ.secondExtension.entropy_source hP Prod.fst
  have h3 : entropy Q (fun z => z.2.2) = hY P := hQ.firstExtension.entropy_source hP Prod.snd
  have h13 : entropy Q (fun z => (z.1, z.2.2)) = entropy P (fun z => (z.1, z.2)) :=
    hQ.firstExtension.entropy_source hP (fun z => (z.1, z.2))
  have h23 : entropy Q (fun z => (z.2.1, z.2.2)) = entropy P (fun z => (z.1, z.2)) :=
    hQ.secondExtension.entropy_source hP (fun z => (z.1, z.2))
  let v : Fin 3 → A × A × B → ℕ := ![fun z => code z.1, fun z => code z.2.1, fun z => code z.2.2]
  have d0 : Determines v {0} (fun z => z.1) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun z => z.2.1) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun z => z.2.2) := determines_code fun _ => rfl
  have d02 : Determines v {0, 2} (fun z => (z.1, z.2.2)) :=
    determines_congr (determines_pair d0 d2) (by decide)
  have d12 : Determines v {1, 2} (fun z => (z.2.1, z.2.2)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  rw [entropy_sets hμ.1 d0] at h1
  rw [entropy_sets hμ.1 d1] at h2
  rw [entropy_sets hμ.1 d2] at h3
  rw [entropy_sets hμ.1 d02] at h13
  rw [entropy_sets hμ.1 d12] at h23
  unfold copyInfo
  rw [mi_sets hμ.1 d0 d1 {0, 1}]
  have n1 := cmi_sets_nonneg hμ v {0} {1} {2} {0, 2} {1, 2} {0, 1, 2}
  have n2 := setEntropy_mono hμ.1 v {0, 1} {0, 1, 2} (by decide)
  have hM : M P = hX P + hY P - entropy P (fun z => (z.1, z.2)) := rfl
  linarith

theorem entropy_bound_le_rowCopyBound (hP : IsLaw P) : 2 * M P - hY P ≤ rowCopyBound P :=
  le_rowCopyBound hP fun _ hQ => entropy_bound_le_copyInfo hP hQ

theorem hX_transpose (hP : IsLaw P) : hX (transpose P) = hY P :=
  entropy_equiv hP.1 (Equiv.prodComm B A) Prod.fst

theorem hY_transpose (hP : IsLaw P) : hY (transpose P) = hX P :=
  entropy_equiv hP.1 (Equiv.prodComm B A) Prod.snd

theorem M_transpose (hP : IsLaw P) : M (transpose P) = M P := by
  have e := entropy_equiv hP.1 (Equiv.prodComm B A) (fun z => (z.1, z.2))
  have e' : entropy P (fun w : A × B => (w.2, w.1)) = entropy P (fun w => (w.1, w.2)) :=
    entropy_congr hP.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  change hX (transpose P) + hY (transpose P) - entropy (transpose P) (fun z => (z.1, z.2)) =
    hX P + hY P - entropy P (fun z => (z.1, z.2))
  rw [hX_transpose hP, hY_transpose hP]
  have e'' : entropy (transpose P) (fun z => (z.1, z.2)) = entropy P (fun w => (w.2, w.1)) := e
  rw [e'', e']
  ring

theorem entropy_bound_le_colCopyBound (hP : IsLaw P) : 2 * M P - hX P ≤ colCopyBound P := by
  have h := entropy_bound_le_rowCopyBound (isLaw_transpose' hP)
  rwa [M_transpose hP, hY_transpose hP] at h

end B0201
