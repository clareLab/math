module

public import B0192.Hughes.GradedMatrix
public import B0192.SkewLaurent.ConstantTerm

public section

namespace B0192

open SkewLaurentSeries

variable {I μ ν D : Type*} [DivisionRing D] [Fintype μ] [Fintype ν]

theorem columnRank_le_of_lowest_degree (S : Finset I) (A : I → Matrix μ ν D)
    (w : I → ℤ) (m : ℤ) (hm : ∀ a ∈ S, m ≤ w a) :
    columnRank (Matrix.of fun i j => ∑ a ∈ S.filter (fun t => w t = m), A a i j) ≤
      columnRank (Matrix.of fun i j =>
        ∑ a ∈ S, (single (A a i j) (w a) : CentralLaurentSeries D)) := by
  let t := (single (1 : D) (-m) : CentralLaurentSeries D)
  have ht : t ≠ 0 := single_unit_ne_zero (1 : Dˣ) _
  rw [← columnRank_scale (Matrix.of fun i j =>
      ∑ a ∈ S, (single (A a i j) (w a) : CentralLaurentSeries D))
    (fun _ => t) (fun _ => 1) (fun _ => ht) (fun _ => one_ne_zero)]
  apply columnRank_le_of_constantTerm
  intro i j
  simp only [Matrix.of_apply, mul_one, Finset.mul_sum, t, single_mul_single, one_zpow]
  constructor
  · intro l hl
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have := hm a ha
    rw [coeff_single, ite_eq_right (by omega)]
  · rw [coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_single]
    by_cases hw : w a = m
    · rw [ite_eq_left (by omega), ite_eq_left hw, one_mul]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right hw]

end B0192
