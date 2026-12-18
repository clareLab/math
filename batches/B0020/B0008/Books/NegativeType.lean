import B0008.Common
import B0008.Statements.Books

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks

noncomputable section

def tenMatrix (c : ℝ) (k l : ℕ) : ℝ :=
  if k = l then 0 else if k < 8 ∧ l < 8 then 2 else c

def tenWeight (k : ℕ) : ℝ :=
  if k < 8 then 1 else -4

theorem tenWeight_sum : ∑ k ∈ Finset.range 10, tenWeight k = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tenWeight]
  norm_num

theorem tenMatrix_sum (c : ℝ) :
    ∑ k ∈ Finset.range 10, ∑ l ∈ Finset.range 10, tenWeight k * tenWeight l * tenMatrix c k l =
      112 - 96 * c := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tenWeight, tenMatrix]
  norm_num
  ring

theorem tenMatrix_fin_sum (c : ℝ) :
    ∑ i : Fin 10, ∑ j : Fin 10, tenWeight i.val * tenWeight j.val * tenMatrix c i.val j.val =
      112 - 96 * c := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ∑ j : Fin 10, tenWeight k * tenWeight j.val * tenMatrix c k j.val) 10]
  rw [← tenMatrix_sum c]
  exact Finset.sum_congr rfl fun k _ =>
    Fin.sum_univ_eq_sum_range (fun l => tenWeight k * tenWeight l * tenMatrix c k l) 10

theorem tenPoint_eq (i j : Fin 10) : tenPoint i j = tenMatrix (2 / Real.sqrt 3) i.val j.val := by
  unfold tenPoint tenMatrix
  simp only [Fin.ext_iff]

theorem tenPoint_not_negativeType : ¬ NegativeType tenPoint := by
  intro h
  have hb := h (fun i => tenWeight i.val) (by
    show ∑ i : Fin 10, tenWeight i.val = 0
    rw [Fin.sum_univ_eq_sum_range tenWeight 10]
    exact tenWeight_sum)
  simp only [tenPoint_eq] at hb
  rw [tenMatrix_fin_sum] at hb
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hc : 2 / Real.sqrt 3 < 7 / 6 := by
    rw [div_lt_iff₀ hpos]
    nlinarith
  linarith

theorem tenPoint_realizable (h : ManyPageBooks) (K : Type) [Field K]
    (hE : EuclideanSpectral K 2) (hC : GeodesicSpectralCATZero K) :
    SpectralRealizable K tenPoint := by
  obtain ⟨Y, _, P, f, hf⟩ := h K 1 8 hE hC
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 3 := by nlinarith
  set a : ℝ := 1 / Real.sqrt 3 with ha
  have ha2 : a ^ 2 = 1 / 3 := by rw [ha, div_pow, hr]; norm_num
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hpos]; exact hr1
  have ha0 : 0 ≤ a := by positivity
  have hq : Real.sqrt (4 / 3) = 2 / Real.sqrt 3 := by
    rw [show (4 / 3 : ℝ) = (2 / Real.sqrt 3) ^ 2 by rw [div_pow, hr]; norm_num]
    exact Real.sqrt_sq (by positivity)
  let coord : Fin 10 → ℝ := fun i => if i.val < 8 then 0 else if i.val = 8 then a else -a
  let height : Fin 10 → ℝ := fun i => if i.val < 8 then 1 else 0
  let page : Fin 10 → Fin 8 := fun i => ⟨i.val % 8, Nat.mod_lt _ (by norm_num)⟩
  refine realizable_of_points P
    (fun i => f (page i) (height i) (EuclideanSpace.single 0 (coord i))) ?_
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [tenPoint]
  have hh : ∀ k, height k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    simp only [height]
    split_ifs <;> norm_num
  have hs : ∀ k (l : Fin 1),
      (EuclideanSpace.single 0 (coord k) : EuclideanSpace ℝ (Fin 1)) l ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k l
    have hl : (EuclideanSpace.single 0 (coord k) : EuclideanSpace ℝ (Fin 1)) l = coord k := by
      simp [Subsingleton.elim l 0]
    rw [hl]
    simp only [coord]
    split_ifs <;> constructor <;> linarith
  rw [hf _ _ _ _ _ _ (hh i) (hh j) (hs i) (hs j), PiLp.dist_single_same, Real.dist_eq, sq_abs]
  simp only [tenPoint, ite_eq_right hij]
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
  · have hp : page i ≠ page j := by
      intro e
      apply hij
      ext
      simpa [page, Fin.ext_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e
    have e1 : coord i = 0 := ite_eq_left hi
    have e2 : coord j = 0 := ite_eq_left hj
    have e3 : height i = 1 := ite_eq_left hi
    have e4 : height j = 1 := ite_eq_left hj
    have hand : i.val < 8 ∧ j.val < 8 := ⟨hi, hj⟩
    rw [ite_eq_left hand, ite_eq_right hp, e1, e2, e3, e4]
    rw [show ((0 : ℝ) - 0) ^ 2 + (1 + 1) ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · have e1 : coord i = 0 := ite_eq_left hi
    have e2 : (0 - coord j) ^ 2 = 1 / 3 := by
      simp only [coord, ite_eq_right hj]
      split_ifs <;> rw [← ha2] <;> ring
    have e3 : height i = 1 := ite_eq_left hi
    have e4 : height j = 0 := ite_eq_right hj
    have hand : ¬ (i.val < 8 ∧ j.val < 8) := fun hh => hj hh.2
    rw [ite_eq_right hand, e1, e2, e3, e4]
    split_ifs
    · rw [show (1 / 3 : ℝ) + (1 - 0) ^ 2 = 4 / 3 by norm_num, hq]
    · rw [show (1 / 3 : ℝ) + (1 + 0) ^ 2 = 4 / 3 by norm_num, hq]
  · have e1 : coord j = 0 := ite_eq_left hj
    have e2 : (coord i - 0) ^ 2 = 1 / 3 := by
      simp only [coord, ite_eq_right hi]
      split_ifs <;> rw [← ha2] <;> ring
    have e3 : height i = 0 := ite_eq_right hi
    have e4 : height j = 1 := ite_eq_left hj
    have hand : ¬ (i.val < 8 ∧ j.val < 8) := fun hh => hi hh.1
    rw [ite_eq_right hand, e1, e2, e3, e4]
    split_ifs
    · rw [show (1 / 3 : ℝ) + (0 - 1) ^ 2 = 4 / 3 by norm_num, hq]
    · rw [show (1 / 3 : ℝ) + (0 + 1) ^ 2 = 4 / 3 by norm_num, hq]
  · have e2 : (coord i - coord j) ^ 2 = 4 / 3 := by
      have hi' := i.isLt
      have hj' := j.isLt
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      simp only [coord, ite_eq_right hi, ite_eq_right hj]
      split_ifs <;> first | omega | (rw [show (4 / 3 : ℝ) = 4 * (1 / 3) by norm_num, ← ha2]; ring)
    have e3 : height i = 0 := ite_eq_right hi
    have e4 : height j = 0 := ite_eq_right hj
    have hand : ¬ (i.val < 8 ∧ j.val < 8) := fun hh => hi hh.1
    rw [ite_eq_right hand, e2, e3, e4]
    split_ifs
    · rw [show (4 / 3 : ℝ) + (0 - 0) ^ 2 = 4 / 3 by norm_num, hq]
    · rw [show (4 / 3 : ℝ) + (0 + 0) ^ 2 = 4 / 3 by norm_num, hq]

theorem notNegativeType (h : ManyPageBooks) : NotNegativeType := by
  refine ⟨?_, tenPoint_not_negativeType⟩
  intro K _ hE hC
  exact tenPoint_realizable h K hE hC

end

end B0008
