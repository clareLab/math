module

public import B0184.Finite.Law

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def tv (P Q : A → ℝ) := (∑ i, |P i - Q i|) / 2

def commonMass (P Q : A → ℝ) (i : A) := min (P i) (Q i)

def transport (P Q : A → ℝ) (i j : A) :=
  (if i = j then commonMass P Q i else 0) +
    (P i - commonMass P Q i) * (Q j - commonMass P Q j) / tv P Q

variable {P Q : A → ℝ}

theorem tv_nonneg (P Q : A → ℝ) : 0 ≤ tv P Q := by unfold tv; positivity

theorem tv_comm (P Q : A → ℝ) : tv P Q = tv Q P := by
  simp only [tv, abs_sub_comm (P _) (Q _)]

theorem sum_common (hp : IsLaw P) (hq : IsLaw Q) :
    ∑ i, commonMass P Q i = 1 - tv P Q := by
  have he : ∀ i, 2 * commonMass P Q i = P i + Q i - |P i - Q i| := by
    intro i
    unfold commonMass
    rcases le_total (P i) (Q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have := sum_congr (s₁ := univ) rfl fun i _ => he i
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hp.2, hq.2] at this
  unfold tv
  linarith

theorem tv_zero (h : tv P Q = 0) : P = Q := by
  unfold tv at h
  have he : ∑ i, |P i - Q i| = 0 := by linarith
  funext i
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp he i (mem_univ i)))

theorem transport_nonneg (hp : IsLaw P) (hq : IsLaw Q) (i j : A) :
    0 ≤ transport P Q i j := by
  apply add_nonneg
  · split
    · exact le_min (hp.1 _) (hq.1 _)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_right _ _))) (tv_nonneg P Q)

theorem transport_row (hp : IsLaw P) (hq : IsLaw Q) (i : A) :
    ∑ j, transport P Q i j = P i := by
  unfold transport
  rw [sum_add_distrib, sum_ite_eq, ← sum_div, ← mul_sum, sum_sub_distrib,
    hq.2, sum_common hp hq, sub_sub_cancel, ite_eq_left (mem_univ i)]
  rcases (tv_nonneg P Q).eq_or_lt with h | h
  · rw [tv_zero h.symm]
    simp [commonMass]
  · rw [mul_div_cancel_right₀ _ h.ne']
    ring

theorem transport_col (hp : IsLaw P) (hq : IsLaw Q) (j : A) :
    ∑ i, transport P Q i j = Q j := by
  rw [← transport_row hq hp j]
  refine sum_congr rfl fun i _ => ?_
  unfold transport
  rw [tv_comm]
  unfold commonMass
  rw [min_comm (Q i), min_comm (Q j), mul_comm]
  by_cases h : i = j
  · subst i; simp
  · simp [h, Ne.symm h]

theorem transport_diag (P Q : A → ℝ) (i : A) : transport P Q i i = commonMass P Q i := by
  unfold transport commonMass
  rcases le_total (P i) (Q i) with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

end B0184
