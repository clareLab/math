module

public import B0184.Bound.Identity
public import B0184.Finite.Conditioning

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def threshold (d : ℕ) := 1 - 1 / (d : ℝ)

def slope (d : ℕ) (u : ℝ) := log (1 - u) + log (d - 1 : ℝ) - log u

theorem threshold_mem {d : ℕ} (hd : 1 < d) :
    0 < threshold d ∧ threshold d < 1 := by
  have hh : (1 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  rw [threshold]
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr hh), sub_lt_self _ (by positivity)⟩

theorem slope_nonneg {d : ℕ} (hd : 1 < d) {u : ℝ} (hu : 0 < u) (ht : u ≤ threshold d) :
    0 ≤ slope d u := by
  have hh : (1 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hx : 0 < 1 - u := sub_pos.mpr (ht.trans_lt (threshold_mem hd).2)
  have hy : 0 < (d : ℝ) - 1 := by linarith
  rw [slope, ← Real.log_mul hx.ne' hy.ne', sub_nonneg]
  apply Real.log_le_log hu
  rw [threshold, le_sub_comm, div_le_iff₀ hp] at ht
  linarith

theorem slope_threshold {d : ℕ} (hd : 1 < d) : slope d (threshold d) = 0 := by
  have hh : (1 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  rw [slope, ← Real.log_mul (sub_pos.mpr (threshold_mem hd).2).ne'
    (sub_pos.mpr hh).ne', sub_eq_zero]
  congr 1
  unfold threshold
  field_simp
  ring

theorem entropyModulus_affine {d : ℕ} (hd : 1 < d) (t : ℝ) :
    entropyModulus d t = -log (1 - min t (threshold d)) + t * slope d (min t (threshold d)) := by
  rw [entropyModulus, ite_eq_right (not_le.mpr hd)]
  change binEntropy (min t (threshold d)) + _ = _
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  change _ + min t (threshold d) * _ = _
  rcases le_total t (threshold d) with h | h
  · rw [min_eq_left h, slope]
    ring
  · rw [min_eq_right h, slope_threshold hd]
    have := congrArg (fun x => threshold d * x) (slope_threshold hd)
    unfold slope at this
    linarith

theorem entropyModulus_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ entropyModulus d t := by
  unfold entropyModulus
  split_ifs with h
  · exact le_rfl
  · have hh : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have h1 := threshold_mem (not_le.mp h)
    exact add_nonneg
      (Real.binEntropy_nonneg (le_min ht h1.1.le) ((min_le_right _ _).trans h1.2.le))
      (mul_nonneg (le_min ht h1.1.le) (Real.log_nonneg (by linarith)))

theorem entropyModulus_zero (d : ℕ) : entropyModulus d 0 = 0 := by
  rcases le_or_gt d 1 with h | h
  · simp [entropyModulus, h]
  · have hh := (threshold_mem h).1
    rw [entropyModulus_affine h, min_eq_left hh.le]
    simp

theorem continuous_entropyModulus (d : ℕ) : Continuous (entropyModulus d) := by
  change Continuous (fun t => entropyModulus d t)
  by_cases h : d ≤ 1
  · simp [entropyModulus, h, continuous_const]
  · unfold entropyModulus
    simp only [h, ite_false]
    fun_prop

end B0184
