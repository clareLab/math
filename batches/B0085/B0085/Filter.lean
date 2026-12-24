module

public import B0085.Matrix.Monotone
public import B0085.PartialTrace
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0085

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def excessPart (τ D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => max x 0) (τ - D)

noncomputable def excessProjection (τ D : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc heaviside (τ - D)

noncomputable def filterOp (τ D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt D * cfc pseudoInverseSqrt (D + excessPart τ D)

section Filter

variable {τ D : Matrix ι ι ℂ} (hτ : τ.PosSemidef) (hD : D.PosSemidef)
include hτ hD

theorem excessPart_eq : excessPart τ D = (hτ.1.sub hD.1).cfc (fun x => max x 0) :=
  (hτ.1.sub hD.1).cfc_eq _

theorem excessProjection_eq : excessProjection τ D = (hτ.1.sub hD.1).cfc heaviside :=
  (hτ.1.sub hD.1).cfc_eq _

theorem posSemidef_excessPart : (excessPart τ D).PosSemidef := by
  rw [excessPart_eq hτ hD]
  exact posSemidef_cfc _ fun _ => le_max_right _ _

theorem posSemidef_excessPart_sub : (excessPart τ D - (τ - D)).PosSemidef := by
  rw [excessPart_eq hτ hD]
  have h := posSemidef_cfc_sub (hτ.1.sub hD.1) (f := fun x => x) (g := fun x => max x 0)
    fun _ => le_max_left _ _
  rwa [cfc_id_eq] at h

theorem posSemidef_excessProjection : (excessProjection τ D).PosSemidef := by
  rw [excessProjection_eq hτ hD]
  exact posSemidef_cfc _ fun _ => heaviside_nonneg _

theorem posSemidef_one_sub_excessProjection :
    (1 - (excessProjection τ D)ᴴ * excessProjection τ D).PosSemidef := by
  rw [excessProjection_eq hτ hD, conjTranspose_cfc, cfc_mul_cfc,
    cfc_congr_eigenvalues _ (f := fun x => heaviside x * heaviside x) (g := heaviside)
      fun _ => heaviside_mul_heaviside _]
  exact posSemidef_one_sub_cfc_heaviside _

theorem trace_excessPart :
    (excessPart τ D).trace = (excessProjection τ D * (τ - D)).trace := by
  have e : excessProjection τ D * (τ - D) = (hτ.1.sub hD.1).cfc (fun x => max x 0) := by
    rw [excessProjection_eq hτ hD]
    calc (hτ.1.sub hD.1).cfc heaviside * (τ - D)
        = (hτ.1.sub hD.1).cfc heaviside * (hτ.1.sub hD.1).cfc (fun x => x) := by
          rw [cfc_id_eq]
      _ = (hτ.1.sub hD.1).cfc (fun x => heaviside x * x) := cfc_mul_cfc _ _ _
      _ = (hτ.1.sub hD.1).cfc (fun x => max x 0) := cfc_congr_eigenvalues _ fun k => by
          unfold heaviside
          split_ifs with h
          · rw [one_mul, max_eq_left h.le]
          · rw [zero_mul, max_eq_right (not_lt.mp h)]
  rw [e, excessPart_eq hτ hD]

theorem posSemidef_filterSum : (D + excessPart τ D).PosSemidef :=
  hD.add (posSemidef_excessPart hτ hD)

theorem filterOp_eq : filterOp τ D =
    hD.1.cfc Real.sqrt * (posSemidef_filterSum hτ hD).1.cfc pseudoInverseSqrt := by
  rw [filterOp, hD.1.cfc_eq, (posSemidef_filterSum hτ hD).1.cfc_eq]

theorem posSemidef_one_sub_filterOp :
    (1 - (filterOp τ D)ᴴ * filterOp τ D).PosSemidef := by
  have hM := posSemidef_filterSum hτ hD
  rw [filterOp_eq hτ hD, conjTranspose_mul, conjTranspose_cfc, conjTranspose_cfc]
  set R := hM.1.cfc pseudoInverseSqrt with hR
  have e1 : R * hD.1.cfc Real.sqrt * (hD.1.cfc Real.sqrt * R) = R * D * R := by
    rw [show R * hD.1.cfc Real.sqrt * (hD.1.cfc Real.sqrt * R) =
      R * (hD.1.cfc Real.sqrt * hD.1.cfc Real.sqrt) * R by simp only [Matrix.mul_assoc],
      cfc_sqrt_mul_self hD]
  have e2 : R * (D + excessPart τ D) * R = hM.1.cfc heaviside := cfc_pseudoInverseSqrt_conj hM
  have h1 := posSemidef_one_sub_cfc_heaviside hM.1
  have h2 : (R * excessPart τ D * R).PosSemidef := by
    have h := (posSemidef_excessPart hτ hD).mul_mul_conjTranspose_same R
    rwa [hR, conjTranspose_cfc] at h
  rw [e1]
  have e3 : 1 - R * D * R = (1 - hM.1.cfc heaviside) + R * excessPart τ D * R := by
    rw [← e2, Matrix.mul_add, Matrix.add_mul]
    abel
  rw [e3]
  exact h1.add h2

theorem cfc_heaviside_mul_sqrt :
    (posSemidef_filterSum hτ hD).1.cfc heaviside * hD.1.cfc Real.sqrt = hD.1.cfc Real.sqrt := by
  refine cfc_heaviside_mul_eq (posSemidef_filterSum hτ hD) ?_
  rw [cfc_sqrt_mul_conjTranspose hD, add_sub_cancel_left]
  exact posSemidef_excessPart hτ hD

theorem filterOp_mul_conj :
    filterOp τ D * (D + excessPart τ D) * (filterOp τ D)ᴴ = D := by
  have hM := posSemidef_filterSum hτ hD
  rw [filterOp_eq hτ hD, conjTranspose_mul, conjTranspose_cfc, conjTranspose_cfc]
  calc hD.1.cfc Real.sqrt * hM.1.cfc pseudoInverseSqrt * (D + excessPart τ D) *
        (hM.1.cfc pseudoInverseSqrt * hD.1.cfc Real.sqrt)
      = hD.1.cfc Real.sqrt * (hM.1.cfc pseudoInverseSqrt * (D + excessPart τ D) *
          hM.1.cfc pseudoInverseSqrt) * hD.1.cfc Real.sqrt := by simp only [Matrix.mul_assoc]
    _ = hD.1.cfc Real.sqrt * (hM.1.cfc heaviside * hD.1.cfc Real.sqrt) := by
        rw [cfc_pseudoInverseSqrt_conj hM, Matrix.mul_assoc]
    _ = D := by rw [cfc_heaviside_mul_sqrt hτ hD, cfc_sqrt_mul_self hD]

theorem posSemidef_sub_filterOp_conj {X : Matrix ι ι ℂ} (hX : (D + excessPart τ D - X).PosSemidef) :
    (D - filterOp τ D * X * (filterOp τ D)ᴴ).PosSemidef := by
  have h := posSemidef_sub_congr hX (filterOp τ D)
  rwa [filterOp_mul_conj hτ hD] at h

theorem posSemidef_sub_filterOp_conj_self :
    (D - filterOp τ D * τ * (filterOp τ D)ᴴ).PosSemidef := by
  refine posSemidef_sub_filterOp_conj hτ hD ?_
  have h := posSemidef_excessPart_sub hτ hD
  convert h using 1
  abel

theorem posSemidef_sub_filterOp_conj_bound :
    (D - filterOp τ D * D * (filterOp τ D)ᴴ).PosSemidef := by
  refine posSemidef_sub_filterOp_conj hτ hD ?_
  rw [add_sub_cancel_left]
  exact posSemidef_excessPart hτ hD

theorem re_trace_filter_defect_le :
    ((1 - filterOp τ D) * τ * (1 - filterOp τ D)ᴴ).trace.re ≤ (excessPart τ D).trace.re := by
  have hM := posSemidef_filterSum hτ hD
  set M := D + excessPart τ D with hMdef
  set G := filterOp τ D with hG
  have h1 : ((1 - G) * τ * (1 - G)ᴴ).trace.re ≤ ((1 - G) * M * (1 - G)ᴴ).trace.re := by
    refine re_trace_le_of_posSemidef_sub (posSemidef_sub_congr ?_ (1 - G))
    have h := posSemidef_excessPart_sub hτ hD
    convert h using 1
    rw [hMdef]
    abel
  have hGM : G * M = hD.1.cfc Real.sqrt * hM.1.cfc Real.sqrt := by
    rw [hG, filterOp_eq hτ hD, Matrix.mul_assoc]
    congr 1
    calc hM.1.cfc pseudoInverseSqrt * M = hM.1.cfc pseudoInverseSqrt * hM.1.cfc (fun x => x) := by
          rw [cfc_id_eq]
      _ = hM.1.cfc Real.sqrt := by
          rw [cfc_mul_cfc]
          exact cfc_congr_eigenvalues _ fun k => by
            rw [mul_comm]
            exact mul_pseudoInverseSqrt (hM.eigenvalues_nonneg k)
  have hMGh : M * Gᴴ = (G * M)ᴴ := by
    rw [conjTranspose_mul, hM.1.eq]
  have hMD : (M - D).PosSemidef := by
    rw [hMdef, add_sub_cancel_left]
    exact posSemidef_excessPart hτ hD
  have hsq := re_trace_nonneg_of_mul (posSemidef_cfc_sqrt hD) (posSemidef_cfc_sqrt_sub hD hM hMD)
  have e : (1 - G) * M * (1 - G)ᴴ = M - G * M - M * Gᴴ + G * M * Gᴴ := by
    rw [conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have hGMG : G * M * Gᴴ = D := filterOp_mul_conj hτ hD
  rw [e, hGMG, hMGh, trace_add, trace_sub, trace_sub, trace_conjTranspose, hGM] at h1
  rw [Matrix.mul_sub, trace_sub, cfc_sqrt_mul_self hD, Complex.sub_re] at hsq
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at h1
  have hQ : (excessPart τ D).trace.re = M.trace.re - D.trace.re := by
    rw [hMdef, trace_add, Complex.add_re]
    ring
  rw [hQ]
  linarith

end Filter

end B0085
