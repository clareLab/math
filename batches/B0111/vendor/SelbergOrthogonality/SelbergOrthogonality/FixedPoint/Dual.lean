module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

noncomputable section

open Finset

namespace Selberg.FixedPoint

def pair (u z : Fin 2 → ℂ) : ℝ := (∑ r, u r * z r).re

def dualVec (ψ : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) : Fin 2 → ℂ :=
  fun r => (ψ (Pi.single r 1) : ℂ) - Complex.I * ψ (Pi.single r Complex.I)

theorem decomp (z : Fin 2 → ℂ) :
    z = ∑ r, ((z r).re • (Pi.single r (1 : ℂ) : Fin 2 → ℂ) +
      (z r).im • (Pi.single r Complex.I : Fin 2 → ℂ)) := by
  ext s
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Complex.real_smul, mul_one]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  exact (Complex.re_add_im (z s)).symm

theorem pair_dualVec (ψ : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) (z : Fin 2 → ℂ) : pair (dualVec ψ) z = ψ z := by
  conv_rhs => rw [decomp z]
  rw [map_sum]
  unfold pair dualVec
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im (z r)]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
  ring

theorem pair_add (u u' z : Fin 2 → ℂ) : pair (u + u') z = pair u z + pair u' z := by
  unfold pair
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [add_mul]

theorem pair_sub (u u' z : Fin 2 → ℂ) : pair (u - u') z = pair u z - pair u' z := by
  unfold pair
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [sub_mul]

def pairL (z : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pair u z
      map_add' := fun u u' => pair_add u u' z
      map_smul' := fun a u => by
        unfold pair
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        rw [← Complex.re_ofReal_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        ring }

theorem pairL_apply (z u : Fin 2 → ℂ) : pairL z u = pair u z := by
  simp [pairL]

theorem pair_tsum {ι : Type*} {w : ι → Fin 2 → ℂ} (hw : Summable w) (z : Fin 2 → ℂ) :
    pair (∑' i, w i) z = ∑' i, pair (w i) z := by
  rw [← pairL_apply, (pairL z).map_tsum hw]
  simp only [pairL_apply]

def rowLin (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun c := fun r => ((c * Φ (Pi.single r 1)).re : ℂ) -
    Complex.I * ((c * Φ (Pi.single r Complex.I)).re : ℂ)
  map_add' c c' := by
    ext r
    simp only [add_mul, Complex.add_re, Complex.ofReal_add, Pi.add_apply]
    ring
  map_smul' a c := by
    ext r
    simp only [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, Complex.ofReal_mul,
      RingHom.id_apply, Pi.smul_apply]
    ring

def row (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) : ℂ →L[ℝ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap (rowLin Φ)

def reMul (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (c : ℂ) : (Fin 2 → ℂ) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((LinearMap.mulLeft ℝ c).comp Φ)

theorem row_eq (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (c : ℂ) : row Φ c = dualVec (reMul Φ c) := by
  ext r
  simp only [row, rowLin, dualVec, reMul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    Complex.reLm_coe]

theorem pair_row (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (c : ℂ) (z : Fin 2 → ℂ) :
    pair (row Φ c) z = (c * Φ z).re := by
  rw [row_eq, pair_dualVec]
  rfl

theorem norm_single_le (r : Fin 2) (c : ℂ) : ‖(Pi.single r c : Fin 2 → ℂ)‖ ≤ ‖c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun s => ?_
  by_cases h : s = r
  · subst h; simp
  · simp [h]

theorem norm_dualVec_le (ψ : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z, |ψ z| ≤ M * ‖z‖) : ‖dualVec ψ‖ ≤ 2 * M := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => ?_
  unfold dualVec
  have h1 := (h (Pi.single r 1)).trans (mul_le_mul_of_nonneg_left (norm_single_le r 1) hM)
  have h2 := (h (Pi.single r Complex.I)).trans
    (mul_le_mul_of_nonneg_left (norm_single_le r Complex.I) hM)
  simp only [norm_one, Complex.norm_I, mul_one] at h1 h2
  calc ‖(ψ (Pi.single r 1) : ℂ) - Complex.I * ψ (Pi.single r Complex.I)‖
      ≤ ‖(ψ (Pi.single r 1) : ℂ)‖ + ‖Complex.I * ψ (Pi.single r Complex.I)‖ := norm_sub_le _ _
    _ ≤ M + M := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add h1 h2
    _ = 2 * M := by ring

theorem norm_row_le (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ z, ‖Φ z‖ ≤ M * ‖z‖) :
    ‖row Φ‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
  rw [row_eq]
  refine (norm_dualVec_le _ (M := M * ‖c‖) (by positivity) fun z => ?_).trans (le_of_eq (by ring))
  unfold reMul
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Complex.reLm_coe]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  calc ‖c‖ * ‖Φ z‖ ≤ ‖c‖ * (M * ‖z‖) := mul_le_mul_of_nonneg_left (h z) (norm_nonneg c)
    _ = M * ‖c‖ * ‖z‖ := by ring

end Selberg.FixedPoint
