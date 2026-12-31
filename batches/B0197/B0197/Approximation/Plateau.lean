module

public import B0197.Embedding.Gradient

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {l : ℕ}

def coverRadius (l : ℕ) : ℝ := √(2 * l) + 4

def plateauRadius (l : ℕ) : ℝ := min (bumpRadius l / 2) 1

def plateauScale (l : ℕ) : ℝ := plateauRadius l / coverRadius l

def plateauSupportRadius (l : ℕ) : ℝ := 1 / (8 * plateauScale l)

def plateauAt (m : ℝ) (q g : Heis l) : ℝ := bump l (dilation (plateauScale l * m) (q⁻¹ * g))

theorem coverRadius_pos : 0 < coverRadius l := by
  unfold coverRadius
  positivity

theorem plateauRadius_pos : 0 < plateauRadius l :=
  lt_min (half_pos bumpRadius_pos) one_pos

theorem plateauScale_pos : 0 < plateauScale l :=
  div_pos plateauRadius_pos coverRadius_pos

theorem plateauSupportRadius_pos : 0 < plateauSupportRadius l := by
  unfold plateauSupportRadius
  have := plateauScale_pos (l := l)
  positivity

theorem heisDist_one_dilation_mul (hl : 0 < l) {c : ℝ} (hc : 0 < c) (q g : Heis l) :
    heisDist 1 (dilation c (q⁻¹ * g)) = c * heisDist q g := by
  have h := heisDist_dilation hl hc 1 (q⁻¹ * g)
  rw [dilation_one] at h
  rw [h, ← heisDist_eq_one_left]

theorem bump_eq_one_of_heisDist_le (hl : 0 < l) {h : Heis l}
    (hh : heisDist 1 h ≤ plateauRadius l) : bump l h = 1 := by
  refine (bumpCoord l).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  show ‖coordMeasurableEquiv l h‖ ≤ bumpRadius l / 2
  have h1 := norm_coord_le_of_heisDist_le hl hh
  have hr1 : plateauRadius l ≤ 1 := min_le_right _ _
  have hr0 := (plateauRadius_pos (l := l)).le
  have h2 : max (plateauRadius l) (plateauRadius l ^ 2) ≤ plateauRadius l :=
    max_le le_rfl (by nlinarith)
  exact h1.trans (h2.trans (min_le_left _ _))

theorem plateauAt_nonneg (m : ℝ) (q g : Heis l) : 0 ≤ plateauAt m q g := bump_nonneg _

theorem plateauAt_le_one (m : ℝ) (q g : Heis l) : plateauAt m q g ≤ 1 := bump_le_one _

theorem plateauAt_eq_one (hl : 0 < l) {m : ℝ} (hm : 0 < m) {q g : Heis l}
    (h : heisDist q g ≤ coverRadius l / m) : plateauAt m q g = 1 := by
  refine bump_eq_one_of_heisDist_le hl ?_
  have hs := plateauScale_pos (l := l)
  rw [heisDist_one_dilation_mul hl (mul_pos hs hm)]
  have e : plateauRadius l = plateauScale l * m * (coverRadius l / m) := by
    unfold plateauScale
    field_simp [(coverRadius_pos (l := l)).ne']
  rw [e]
  exact mul_le_mul_of_nonneg_left h (mul_pos hs hm).le

theorem lt_plateauSupportRadius (hl : 0 < l) {m : ℝ} (hm : 0 < m) {q g : Heis l}
    (h : 1 / 8 ≤ heisDist 1 (dilation (plateauScale l * m) (q⁻¹ * g)) → False) :
    heisDist q g < plateauSupportRadius l / m := by
  have hs := plateauScale_pos (l := l)
  rw [heisDist_one_dilation_mul hl (mul_pos hs hm)] at h
  by_contra hc
  refine h ?_
  have e : (1 : ℝ) / 8 = plateauScale l * m * (plateauSupportRadius l / m) := by
    unfold plateauSupportRadius
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (not_lt.1 hc) (mul_pos hs hm).le

theorem heisDist_lt_of_plateauAt_ne_zero (hl : 0 < l) {m : ℝ} (hm : 0 < m) {q g : Heis l}
    (h : plateauAt m q g ≠ 0) : heisDist q g < plateauSupportRadius l / m :=
  lt_plateauSupportRadius hl hm fun h' => (not_lt.2 h') (heisDist_lt_of_bump_ne_zero hl h)

theorem differentiable_coordRep_plateauAt (m : ℝ) (q : Heis l) :
    Differentiable ℝ (coordRep (plateauAt m q)) :=
  differentiable_coordRep_mul_left q⁻¹
    (differentiable_coordRep_dilation _ differentiable_coordRep_bump)

theorem horizontalDeriv_plateauAt (m : ℝ) (q g : Heis l) :
    horizontalDeriv (plateauAt m q) g = (plateauScale l * m) •
      horizontalDeriv (bump l) (dilation (plateauScale l * m) (q⁻¹ * g)) := by
  have h1 := horizontalDeriv_mul_left (f := fun x => bump l (dilation (plateauScale l * m) x))
    (differentiable_coordRep_dilation _ differentiable_coordRep_bump) q⁻¹ g
  rw [horizontalDeriv_dilation differentiable_coordRep_bump] at h1
  exact h1

theorem horizontalDeriv_plateauAt_eq_zero (hl : 0 < l) {m : ℝ} (hm : 0 < m) {q g : Heis l}
    (h : plateauSupportRadius l / m ≤ heisDist q g) : horizontalDeriv (plateauAt m q) g = 0 := by
  rw [horizontalDeriv_plateauAt]
  by_cases h8 : 1 / 8 ≤ heisDist 1 (dilation (plateauScale l * m) (q⁻¹ * g))
  · rw [horizontalDeriv_bump_eq_zero hl h8, smul_zero]
  · exact absurd (lt_plateauSupportRadius hl hm h8) (not_lt.2 h)

theorem exists_horizontalDeriv_plateauAt_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℝ, 0 < m →
    ∀ (q g : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)),
      |horizontalDeriv (plateauAt m q) g p| ≤ m * L * horizNorm p := by
  obtain ⟨L, hL0, hL⟩ := horizontalDeriv_bump_le (k := l)
  have hs := plateauScale_pos (l := l)
  refine ⟨plateauScale l * L, by positivity, fun m hm q g p => ?_⟩
  rw [horizontalDeriv_plateauAt, smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (mul_pos hs hm)]
  have h := hL (dilation (plateauScale l * m) (q⁻¹ * g)) p
  rw [Real.norm_eq_abs] at h
  calc plateauScale l * m * |horizontalDeriv (bump l) (dilation (plateauScale l * m)
        (q⁻¹ * g)) p| ≤ plateauScale l * m * (L * horizNorm p) :=
        mul_le_mul_of_nonneg_left h (mul_pos hs hm).le
    _ = m * (plateauScale l * L) * horizNorm p := by ring

end

end B0197
