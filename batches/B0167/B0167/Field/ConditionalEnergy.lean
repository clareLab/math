module

public import B0167.Field.Retention
public import B0167.Field.ThreePoint
public import B0167.Field.Elimination

@[expose] public section

namespace B0167

open Finset B0118

noncomputable section

variable {n s : ℕ}

theorem sum_lt_eq_half_weightedPairSum {v d : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hd : ∀ i j, d i j = d j i) :
    ∑ x, ∑ y, (if x < y then v x y * d x y else 0) = weightedPairSum v d / 2 := by
  have h : ∀ x y, v x y * d x y = (if x < y then v x y * d x y else 0) +
      (if y < x then v y x * d y x else 0) := fun x y => by
    rcases lt_trichotomy x y with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
    · subst h
      rw [ite_eq_right (lt_irrefl _), hv.2.1, zero_mul, add_zero]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add, hv.1.apply x y, hd]
  unfold weightedPairSum
  have e : ∑ x, ∑ y, v x y * d x y = ∑ x, ∑ y, (if x < y then v x y * d x y else 0) +
      ∑ x, ∑ y, (if y < x then v y x * d y x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => h x y
  have e2 : ∑ x, ∑ y, (if y < x then v y x * d y x else 0) =
      ∑ x, ∑ y, (if x < y then v x y * d x y else 0) := Finset.sum_comm
  rw [e, e2]
  ring

theorem bernoulliExpectation_kronReduction_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {r : Fin n → ℝ} {δ : ℝ} (hr : ∀ x, 1 - δ ≤ r x ∧ r x ≤ 1) (hδ : δ < 1) {x y : Fin n}
    (hxy : x ≠ y) :
    bernoulliExpectation r (List.finRange n) (fun B => kronReduction w B x y) ≤
      r x * r y / (1 - δ) ^ 2 * bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => kronReduction w B x y) := by
  have hV : ({x, y} : Finset (Fin n)) ⊆ (List.finRange n).toFinset := by
    rw [List.toFinset_finRange]
    exact subset_univ _
  have hite : ∀ r' : Fin n → ℝ, bernoulliExpectation r' (List.finRange n)
      (fun B => kronReduction w B x y) = (∏ z ∈ ({x, y} : Finset (Fin n)), r' z) *
      bernoulliExpectation r' (List.finRange n)
        (fun B => kronReduction w (B ∪ {x, y}) x y) := fun r' =>
    (bernoulliExpectation_congr r' _
      (G := fun B => if ({x, y} : Finset (Fin n)) ⊆ B then kronReduction w B x y else 0)
      fun B _ => by
        split_ifs with h
        · rfl
        · refine kronReduction_eq_zero hw fun h' => h ?_
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h'.1
          · exact h'.2).trans
      (bernoulliExpectation_ite_subset r' (List.nodup_finRange n) hV
        (fun B => kronReduction w B x y))
  rw [hite r, hite (fun _ => 1 - δ), Finset.prod_pair hxy, Finset.prod_pair hxy]
  have hc : (0 : ℝ) < 1 - δ := by linarith
  have hmono : bernoulliExpectation r (List.finRange n)
      (fun B => kronReduction w (B ∪ {x, y}) x y) ≤
      bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => kronReduction w (B ∪ {x, y}) x y) := by
    refine bernoulliExpectation_le_of_antitone
      (fun z => ⟨hc.le, (hr z).1, (hr z).2⟩) _ ?_
    intro B B' h
    exact kronReduction_le_of_subset hw (Finset.union_subset_union h subset_rfl)
      (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
  obtain ⟨hrx, -⟩ := hr x
  obtain ⟨hry, -⟩ := hr y
  have hc' : 1 - δ ≠ 0 := hc.ne'
  have e : r x * r y / (1 - δ) ^ 2 * ((1 - δ) * (1 - δ) *
      bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => kronReduction w (B ∪ {x, y}) x y)) =
      r x * r y * bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => kronReduction w (B ∪ {x, y}) x y) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmono (mul_nonneg (by linarith) (by linarith))

theorem conditionalEnergy_le {K δ : ℝ} (hK : 1 ≤ K) {k : Fin s → ℕ}
    {A A' : Fin n → Fin s → ℝ} (hA' : ∀ x a, 1 ≤ A' x a ∧ A' x a ≤ K)
    (hA : ∀ x a, 0 < A x a) (hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (24 * K ^ 6)) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) (f : (Fin n → Fin s) → ℝ) :
    ∑ σ, fieldLaw k A' σ * ∑ B, retentionWeight (fun x => A x (σ x) / A' x (σ x)) B *
      ∑ x, ∑ y, (if x < y then kronReduction w B x y *
        ((f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) / 2) else 0) ≤
    2 / (1 - δ) ^ 2 * fieldDirichletForm k A' w f := by
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hδ1 : δ < 1 := by
    have h24 : 1 / (24 * K ^ 6) ≤ 1 / 24 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hc : (0 : ℝ) < 1 - δ := by linarith
  have hA'0 : ∀ x a, 0 < A' x a := fun x a => lt_of_lt_of_le one_pos (hA' x a).1
  set d : Matrix (Fin n) (Fin n) ℝ := fun x y => fieldDefect k A' f x y with hd
  set T : (Fin n → Fin s) → Fin n → Fin n → ℝ := fun σ x y =>
    (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) / 2 with hT
  set E : Fin n → Fin n → ℝ := fun x y => bernoulliExpectation (fun _ => 1 - δ)
    (List.finRange n) (fun B => kronReduction w B x y) with hE
  set r : (Fin n → Fin s) → Fin n → ℝ := fun σ x => A x (σ x) / A' x (σ x) with hr
  have hT0 : ∀ σ x y, 0 ≤ T σ x y := fun σ x y =>
    div_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hA x (σ x)) (hA y (σ y))).le) zero_le_two
  have h1 : ∀ σ, ∑ B, retentionWeight (r σ) B *
      ∑ x, ∑ y, (if x < y then kronReduction w B x y * T σ x y else 0) =
      ∑ x, ∑ y, (if x < y then T σ x y * bernoulliExpectation (r σ) (List.finRange n)
        (fun B => kronReduction w B x y) else 0) := by
    intro σ
    rw [← bernoulliExpectation_finRange (r σ)
      (fun B => ∑ x, ∑ y, (if x < y then kronReduction w B x y * T σ x y else 0)),
      bernoulliExpectation_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bernoulliExpectation_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · simp only [ite_eq_left h]
      rw [← bernoulliExpectation_mul_left]
      exact bernoulliExpectation_congr _ _ fun B _ => mul_comm _ _
    · simp only [ite_eq_right h]
      exact bernoulliExpectation_const _ _ 0
  have h2 : ∀ σ, ∑ x, ∑ y, (if x < y then T σ x y * bernoulliExpectation (r σ)
      (List.finRange n) (fun B => kronReduction w B x y) else 0) ≤
      ∑ x, ∑ y, (if x < y then T σ x y * (r σ x * r σ y / (1 - δ) ^ 2 * E x y) else 0) := by
    intro σ
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h : x < y
    · simp only [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (bernoulliExpectation_kronReduction_le hw
        (fun z => hp z (σ z)) hδ1 (ne_of_lt h)) (hT0 σ x y)
    · simp only [ite_eq_right h, le_refl]
  have h3 : ∀ x y, ∑ σ, fieldLaw k A' σ * (T σ x y * (r σ x * r σ y / (1 - δ) ^ 2 * E x y)) =
      E x y * d x y / (1 - δ) ^ 2 := by
    intro x y
    have e : E x y * d x y / (1 - δ) ^ 2 = ∑ σ, E x y / (1 - δ) ^ 2 / 2 *
        (fieldLaw k A' σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
          (A' x (σ x) * A' y (σ y))) := by
      simp only [hd, fieldDefect]
      rw [← Finset.mul_sum]
      ring
    rw [e]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 := (hA x (σ x)).ne'
    have h2 := (hA y (σ y)).ne'
    have h3 := (hA'0 x (σ x)).ne'
    have h4 := (hA'0 y (σ y)).ne'
    have h5 := hc.ne'
    simp only [hT, hr]
    field_simp
  have h4 : ∀ G : (Fin n → Fin s) → Fin n → Fin n → ℝ,
      ∑ σ, fieldLaw k A' σ * ∑ x, ∑ y, (if x < y then G σ x y else 0) =
      ∑ x, ∑ y, (if x < y then ∑ σ, fieldLaw k A' σ * G σ x y else 0) := by
    intro G
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x < y <;> simp [h]
  have hds : ∀ i j, d i j = d j i := fun i j => fieldDefect_symm k A' f i j
  have hdn : ∀ i j, 0 ≤ d i j := fun i j => fieldDefect_nonneg hA'0 f i j
  have h5 : ∑ x, ∑ y, (if x < y then E x y * d x y else 0) =
      bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => weightedPairSum (kronReduction w B) d) / 2 := by
    have e : bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
        (fun B => ∑ x, ∑ y, (if x < y then kronReduction w B x y * d x y else 0)) =
        bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
          (fun B => weightedPairSum (kronReduction w B) d) / 2 := by
      rw [bernoulliExpectation_congr _ _
        (G := fun B => 2⁻¹ * weightedPairSum (kronReduction w B) d) fun B _ => by
          rw [sum_lt_eq_half_weightedPairSum (isWeight_kronReduction hw B) hds]
          ring, bernoulliExpectation_mul_left]
      ring
    rw [← e, bernoulliExpectation_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bernoulliExpectation_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · simp only [ite_eq_left h, hE]
      rw [mul_comm (bernoulliExpectation _ _ _), ← bernoulliExpectation_mul_left]
      exact bernoulliExpectation_congr _ _ fun B _ => mul_comm _ _
    · simp only [ite_eq_right h]
      exact (bernoulliExpectation_const _ _ 0).symm
  have hΓ : (1 : ℝ) ≤ 6 * K ^ 6 := by nlinarith
  have hq : ∀ x : Fin n, 1 - (fun _ => 1 - δ) x ≤ 1 / (4 * (6 * K ^ 6)) := fun x => by
    have e : 1 / (4 * (6 * K ^ 6)) = 1 / (24 * K ^ 6) := by ring
    rw [e]
    simp only [sub_sub_cancel]
    exact hδ
  have h6 := bernoulliExpectation_weightedPairSum_le_two_mul
    (p := fun _ => 1 - δ) (fun _ => ⟨hc.le, by show 1 - δ ≤ 1; linarith⟩) hds hdn
    (fun i j z hij hiz hjz => fieldDefect_le_three_point hK hA' f hij hiz hjz) hΓ hq w hw
  have h7 : fieldDirichletForm k A' w f = weightedPairSum w d / 2 := by
    rw [fieldDirichletForm_eq_fieldDefect]
    exact sum_lt_eq_half_weightedPairSum hw hds
  have hstep : ∑ σ, fieldLaw k A' σ * ∑ B, retentionWeight (r σ) B *
      ∑ x, ∑ y, (if x < y then kronReduction w B x y * T σ x y else 0) ≤
      ∑ σ, fieldLaw k A' σ * ∑ x, ∑ y,
        (if x < y then T σ x y * (r σ x * r σ y / (1 - δ) ^ 2 * E x y) else 0) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [h1 σ]
    exact mul_le_mul_of_nonneg_left (h2 σ) (fieldLaw_nonneg hA'0 σ)
  rw [h4] at hstep
  simp only [h3] at hstep
  have e8 : ∑ x, ∑ y, (if x < y then E x y * d x y / (1 - δ) ^ 2 else 0) =
      (∑ x, ∑ y, (if x < y then E x y * d x y else 0)) / (1 - δ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x < y <;> simp [h]
  rw [e8, h5] at hstep
  refine hstep.trans ?_
  rw [h7]
  have hc2 : (0 : ℝ) < (1 - δ) ^ 2 := by positivity
  have hc' : 1 - δ ≠ 0 := hc.ne'
  rw [div_le_iff₀ hc2]
  have e9 : 2 / (1 - δ) ^ 2 * (weightedPairSum w d / 2) * (1 - δ) ^ 2 =
      weightedPairSum w d := by
    field_simp
  rw [e9]
  have h6' : bernoulliExpectation (fun _ => 1 - δ) (List.finRange n)
      (fun B => weightedPairSum (kronReduction w B) d) ≤ 2 * weightedPairSum w d := h6
  linarith

end

end B0167
