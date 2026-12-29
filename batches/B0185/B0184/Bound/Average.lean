module

public import B0184.Bound.WeightedLog

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A] {δ : ℝ}

def relativeSum (P : Table A A) (d : ℝ) :=
  ∑ e ∈ offDiagonal P, P e * log (d / P e)

theorem average_incident_bound (hP : IsLaw P) {d L u : ℝ} (hd : 0 < d)
    (hdiag : ∀ i, P (i, i) = d) (hu : 0 < u) (hu' : u ≤ 1) (hL : 0 < L)
    (hD : ∀ i, ∑ e ∈ incidentCells P i, P e ≤ u * d) :
    r.ingletonDeficit ≤ (∑ e ∈ offDiagonal P, P e) *
      (12 + log u + log L + 2 / L) + relativeSum P d + relativeSum P d / L := by
  let a := fun e => 2 * d / P e
  have hp : ∀ i, 0 < P (i, i) := fun i => by rw [hdiag]; exact hd
  have hi : ∀ i, incidentMass P i ≤ 2 * d := by
    intro i
    rw [incidentMass_eq, hdiag]
    nlinarith [hD i]
  have ha : ∀ e ∈ offDiagonal P, max (incidentMass P e.1) (incidentMass P e.2) ≤ a e * P e := by
    intro e he
    rw [show a e = 2 * d / P e from rfl, div_mul_cancel₀ _ (mem_offDiagonal.mp he).2.ne']
    exact max_le (hi _) (hi _)
  have hw := weighted_incident_bound r hP hp (mul_pos hu hd) hD a ha
  have ht : ∀ e ∈ offDiagonal P,
      min (r.condInfoAt e) (4 + log (1 + log (a e))) ≤
        3 + log L + 2 / L + log (d / P e) / L := by
    intro e he
    have he' := (mem_offDiagonal.mp he).2
    have he2 : P e ≤ 2 * d := by
      have h := single_le_sum (f := P) (fun z _ => hP.1 z)
        (show e ∈ incidentCells P e.1 by simp [incidentCells, he])
      nlinarith [hD e.1]
    have hn : 0 ≤ log (a e) := Real.log_nonneg ((one_le_div he').mpr he2)
    have hpos : 0 < 1 + log (a e) := by linarith
    have hx := Real.log_le_sub_one_of_pos (div_pos hpos hL)
    rw [Real.log_div hpos.ne' hL.ne'] at hx
    refine le_trans (min_le_right _ _) ?_
    have heq : log (a e) = log 2 + log (d / P e) := by
      rw [show a e = 2 * (d / P e) by unfold a; ring, Real.log_mul (by norm_num) (by positivity)]
    rw [heq] at hx ⊢
    rw [add_div, add_div] at hx
    have hl := div_le_div_of_nonneg_right
      (show 1 + log 2 ≤ 2 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      hL.le
    rw [add_div] at hl
    linarith
  have hs : ∀ e ∈ offDiagonal P, log (u * d / P e) = log u + log (d / P e) := by
    intro e he
    rw [mul_div_assoc, Real.log_mul hu.ne' (div_pos hd (mem_offDiagonal.mp he).2).ne']
  refine hw.trans ?_
  unfold relativeSum
  rw [sum_mul, sum_mul, sum_div, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rw [hs e he, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (ht e he) (hP.1 e)]

end B0184
