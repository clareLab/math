module

public import B0173.Matrix.SignSelection

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

def dyadicBand (r₀ : ℝ) (t : ℝ) : ℕ := Nat.log 2 ⌊t / r₀⌋₊

theorem lt_of_dyadicBand_eq {r₀ t : ℝ} (hr : 0 < r₀) {j : ℕ} (h : dyadicBand r₀ t = j) :
    t < 2 ^ (j + 1) * r₀ := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two ⌊t / r₀⌋₊
  rw [show Nat.log 2 ⌊t / r₀⌋₊ = j from h] at h1
  have h2 := Nat.lt_floor_add_one (t / r₀)
  have h3 : ((⌊t / r₀⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (j + 1) := by
    have : ⌊t / r₀⌋₊ + 1 ≤ 2 ^ (j + 1) := h1
    exact_mod_cast this
  rw [div_lt_iff₀ hr] at h2
  nlinarith

theorem le_of_le_dyadicBand {r₀ t : ℝ} (hr : 0 < r₀) {j : ℕ} (hj : 1 ≤ j)
    (h : j ≤ dyadicBand r₀ t) : 2 ^ j * r₀ ≤ t := by
  unfold dyadicBand at h
  have hn : ⌊t / r₀⌋₊ ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at h
    omega
  have h1 := Nat.pow_log_le_self 2 hn
  have h2 : 2 ^ j ≤ ⌊t / r₀⌋₊ := (Nat.pow_le_pow_right two_pos h).trans h1
  have h3 : (2 : ℝ) ^ j ≤ t / r₀ := by
    have : ((2 ^ j : ℕ) : ℝ) ≤ ⌊t / r₀⌋₊ := by exact_mod_cast h2
    push_cast at this
    exact this.trans (Nat.floor_le (by
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hn
      exact hn rfl))
  rwa [le_div_iff₀ hr] at h3

theorem trace_spectralFunction_re {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (trace (spectralFunction hA f)).re = ∑ k, f (hA.eigenvalues k) := by
  rw [spectralFunction, trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_unitary,
    Matrix.one_mul,
    trace_diagonal, Complex.re_sum]
  simp

theorem re_trace_bandProjection_le {H : Matrix m m ℂ} (hH : H.IsHermitian) {r₀ : ℝ}
    (hr : 0 < r₀) (j : ℕ) :
    (trace (bandProjection hH (dyadicBand r₀) j)).re ≤ eigenvalueCount hH (2 ^ (j + 1) * r₀) := by
  rw [bandProjection, trace_spectralFunction_re, eigenvalueCount, card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  refine sum_le_sum fun k _ => ?_
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (lt_of_dyadicBand_eq hr h1.2).le h2
  · simp
  · simp

theorem upperProjection_zero {H : Matrix m m ℂ} (hH : H.IsHermitian) (band : ℝ → ℕ) :
    upperProjection hH band 0 = rangeProjection hH := by
  rw [upperProjection, rangeProjection]
  congr 1
  funext t
  simp

end

end B0173
