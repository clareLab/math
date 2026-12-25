module

public import Mathlib.Analysis.Fourier.ZMod
public import SelbergDefinitions.Statement.Paper
public import SelbergDefinitions.TwistGammaFactor

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate ZMod

namespace Selberg

def twistConductorScale (d q : ℕ) : ℝ := (q : ℝ) ^ ((d : ℝ) / 2)

def twistGammaConstant (d L e : ℕ) : ℝ :=
  (π ^ (-(e : ℝ) / 2)) ^ (d % 2) *
    ∏ j : Fin (d / 2), 2 * (2 * π) ^ (-twistDiscreteShift d L j)

def twistArchWeight (d : ℕ) (j : Fin (d / 2 + d % 2)) : ℝ :=
  if j.val < d / 2 then 1 else 1 / 2

def twistArchShift (d L e : ℕ) (j : Fin (d / 2 + d % 2)) : ℝ :=
  if h : j.val < d / 2 then twistDiscreteShift d L ⟨j.val, h⟩ else (e : ℝ) / 2

def twistArchimedean (d L e : ℕ) {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ = 1) : Archimedean := by
  have twistConductorScale_pos (d : ℕ) {q : ℕ} (hq : 0 < q) :
      0 < twistConductorScale d q := rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  have twistDiscreteShift_nonneg (d L : ℕ) (j : Fin (d / 2)) :
      0 ≤ twistDiscreteShift d L j := by
    have h : 1 ≤ twistDiscreteWeight d L j := by unfold twistDiscreteWeight; omega
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num)
  exact {
    Q := twistConductorScale d q * (π ^ (-((d % 2 : ℕ) : ℝ) / 2)) *
      (2 * π) ^ (-((d / 2 : ℕ) : ℝ))
    hQ := mul_pos (mul_pos (twistConductorScale_pos d hq) (rpow_pos_of_pos pi_pos _))
      (rpow_pos_of_pos (by positivity) _)
    r := d / 2 + d % 2
    weight := twistArchWeight d
    shift := fun j => (twistArchShift d L e j : ℂ)
    hw := fun j => by unfold twistArchWeight; split <;> norm_num
    hs := fun j => by
      rw [Complex.ofReal_re]
      unfold twistArchShift
      split
      · exact twistDiscreteShift_nonneg ..
      · positivity
    root := w
    hr := hw }

end Selberg
