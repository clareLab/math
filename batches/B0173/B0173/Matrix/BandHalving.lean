module

public import B0173.Matrix.OperatorInequalities

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

section Projections

variable {H : Matrix m m ℂ} (hH : H.IsHermitian) (band : ℝ → ℕ)

def bandProjection (j : ℕ) : Matrix m m ℂ :=
  spectralFunction hH fun t => if 0 < t ∧ band t = j then 1 else 0

def upperProjection (j : ℕ) : Matrix m m ℂ :=
  spectralFunction hH fun t => if 0 < t ∧ j ≤ band t then 1 else 0

def rangeProjection : Matrix m m ℂ := spectralFunction hH fun t => if 0 < t then 1 else 0

theorem spectralFunction_zero : spectralFunction hH (fun _ => 0) = 0 := by
  rw [spectralFunction_const, Complex.ofReal_zero, zero_smul]

theorem bandProjection_mul_bandProjection (j k : ℕ) :
    bandProjection hH band j * bandProjection hH band k =
      if j = k then bandProjection hH band j else 0 := by
  unfold bandProjection
  rw [spectralFunction_mul]
  split_ifs with hjk
  · subst hjk
    congr 1
    funext t
    split_ifs <;> simp
  · rw [← spectralFunction_zero hH]
    congr 1
    funext t
    split_ifs with h1 h2 <;> simp
    exact hjk (h1.2.symm.trans h2.2)

theorem bandProjection_mul_upperProjection (j : ℕ) :
    bandProjection hH band j * upperProjection hH band j = bandProjection hH band j := by
  unfold bandProjection upperProjection
  rw [spectralFunction_mul]
  congr 1
  funext t
  split_ifs with h1 h2 <;> simp_all

theorem upperProjection_mul_bandProjection (j : ℕ) :
    upperProjection hH band j * bandProjection hH band j = bandProjection hH band j := by
  unfold bandProjection upperProjection
  rw [spectralFunction_mul]
  congr 1
  funext t
  split_ifs with h1 h2 <;> simp_all

theorem upperProjection_mul_self (j : ℕ) :
    upperProjection hH band j * upperProjection hH band j = upperProjection hH band j := by
  unfold upperProjection
  rw [spectralFunction_mul]
  congr 1
  funext t
  split_ifs <;> simp

theorem conjTranspose_bandProjection (j : ℕ) :
    (bandProjection hH band j)ᴴ = bandProjection hH band j :=
  conjTranspose_spectralFunction hH _

theorem conjTranspose_upperProjection (j : ℕ) :
    (upperProjection hH band j)ᴴ = upperProjection hH band j :=
  conjTranspose_spectralFunction hH _

theorem posSemidef_bandProjection (j : ℕ) : (bandProjection hH band j).PosSemidef :=
  posSemidef_spectralFunction hH fun k => by split_ifs <;> norm_num

theorem posSemidef_one_sub_bandProjection (j : ℕ) :
    ((1 : Matrix m m ℂ) - bandProjection hH band j).PosSemidef := by
  rw [← spectralFunction_one hH]
  exact posSemidef_spectralFunction_sub hH fun k => by split_ifs <;> norm_num

theorem posSemidef_one_sub_upperProjection (j : ℕ) :
    ((1 : Matrix m m ℂ) - upperProjection hH band j).PosSemidef := by
  rw [← spectralFunction_one hH]
  exact posSemidef_spectralFunction_sub hH fun k => by split_ifs <;> norm_num

variable {Lb : ℕ} (hband : ∀ k, 0 < hH.eigenvalues k → band (hH.eigenvalues k) < Lb)
include hband

theorem sum_bandProjection :
    ∑ j ∈ range Lb, bandProjection hH band j = rangeProjection hH := by
  unfold bandProjection rangeProjection
  rw [spectralFunction_sum]
  refine spectralFunction_congr hH fun k => ?_
  by_cases hk : 0 < hH.eigenvalues k
  · rw [ite_eq_left hk, sum_eq_single (band (hH.eigenvalues k))]
    · simp [hk]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj h.2.symm)]
    · intro h
      exact absurd (mem_range.2 (hband k hk)) h
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun j _ => ite_eq_right fun h => hk h.1

theorem upperProjection_eq_sum (j : ℕ) :
    upperProjection hH band j =
      ∑ k ∈ range Lb, if j ≤ k then bandProjection hH band k else 0 := by
  have e : ∀ k ∈ range Lb, (if j ≤ k then bandProjection hH band k else 0) =
      spectralFunction hH fun t => if j ≤ k then (if 0 < t ∧ band t = k then 1 else 0) else 0 := by
    intro k _
    split_ifs with h
    · rfl
    · exact (spectralFunction_zero hH).symm
  rw [sum_congr rfl e, spectralFunction_sum]
  unfold upperProjection
  refine spectralFunction_congr hH fun k => ?_
  by_cases hk : 0 < hH.eigenvalues k
  · rw [sum_eq_single (band (hH.eigenvalues k))]
    · by_cases hj : j ≤ band (hH.eigenvalues k) <;> simp [hk, hj]
    · intro l _ hl
      split_ifs with h1 h2
      · exact absurd h2.2.symm hl
      · rfl
      · rfl
    · intro h
      exact absurd (mem_range.2 (hband k hk)) h
  · rw [ite_eq_right (fun h => hk h.1)]
    refine (sum_eq_zero fun l _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd h2.1 hk
    · rfl
    · rfl

theorem sum_band_decomposition (A : Matrix m m ℂ)
    (hA : rangeProjection hH * A * rangeProjection hH = A) :
    ∑ j ∈ range Lb, (bandProjection hH band j * A * upperProjection hH band j +
      upperProjection hH band j * A * bandProjection hH band j -
        bandProjection hH band j * A * bandProjection hH band j) = A := by
  set P := bandProjection hH band
  have hsplit : A = ∑ j ∈ range Lb, ∑ k ∈ range Lb, P j * A * P k := by
    conv_lhs => rw [← hA, ← sum_bandProjection hH band hband]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
  have e1 : ∀ j, P j * A * upperProjection hH band j =
      ∑ k ∈ range Lb, if j ≤ k then P j * A * P k else 0 := by
    intro j
    rw [upperProjection_eq_sum hH band hband j, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · rw [Matrix.mul_zero]
  have e2 : ∀ j, upperProjection hH band j * A * P j =
      ∑ k ∈ range Lb, if j ≤ k then P k * A * P j else 0 := by
    intro j
    rw [upperProjection_eq_sum hH band hband j, sum_mul, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · rw [Matrix.zero_mul, Matrix.zero_mul]
  have e3 : ∀ j ∈ range Lb, P j * A * P j =
      ∑ k ∈ range Lb, if j = k then P j * A * P k else 0 := by
    intro j hj
    rw [sum_ite_eq, ite_eq_left hj]
  simp only [e1, e2]
  have e4 : (∑ j ∈ range Lb, ∑ k ∈ range Lb, if j ≤ k then P k * A * P j else 0) =
      ∑ j ∈ range Lb, ∑ k ∈ range Lb, if k ≤ j then P j * A * P k else 0 := sum_comm
  rw [sum_sub_distrib, sum_add_distrib, e4, sum_congr rfl e3, ← sum_add_distrib,
    ← sum_sub_distrib]
  conv_rhs => rw [hsplit]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), ite_eq_right h.ne]
    abel
  · simp
  · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le, ite_eq_right h.ne']
    abel

end Projections

end

end B0173
