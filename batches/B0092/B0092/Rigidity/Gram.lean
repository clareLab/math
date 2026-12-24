module

public import B0034.Height.CauchyBinet
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements

variable {n : ℕ}

noncomputable def frobeniusNormSq (G : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖G i j‖ ^ 2

theorem frobeniusNormSq_nonneg (G : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frobeniusNormSq G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem exists_spectral_gram (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ), star V * V = 1 ∧ V * star V = 1 ∧
      (∀ i, 0 ≤ μ i) ∧ Mᴴ * M = V * diagonal (fun i => (μ i : ℂ)) * star V := by
  classical
  have hH := isHermitian_conjTranspose_mul_self M
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), hH.eigenvalues,
    Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _,
    eigenvalues_conjTranspose_mul_self_nonneg M, ?_⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem det_unitary_conj {V D : Matrix (Fin n) (Fin n) ℂ} (hV : V * star V = 1) :
    (V * D * star V).det = D.det := by
  rw [det_mul, det_mul, mul_comm (det V), mul_assoc, ← det_mul, hV, det_one, mul_one]

theorem trace_unitary_conj {V D : Matrix (Fin n) (Fin n) ℂ} (hV : star V * V = 1) :
    (V * D * star V).trace = D.trace := by
  rw [trace_mul_comm, ← mul_assoc, hV, one_mul]

theorem one_add_smul_unitary_conj {V : Matrix (Fin n) (Fin n) ℂ} (hV : V * star V = 1)
    (μ : Fin n → ℝ) (c : ℝ) :
    1 + (c : ℂ) • (V * diagonal (fun i => (μ i : ℂ)) * star V) =
      V * diagonal (fun i => ((1 + c * μ i : ℝ) : ℂ)) * star V := by
  have hd : diagonal (fun i => ((1 + c * μ i : ℝ) : ℂ)) =
      1 + (c : ℂ) • diagonal (fun i => (μ i : ℂ)) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  rw [hd, mul_add, add_mul, mul_one, hV, mul_smul_comm, smul_mul_assoc]

theorem det_one_add_smul_gram {M V : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    (hV : V * star V = 1) (hM : Mᴴ * M = V * diagonal (fun i => (μ i : ℂ)) * star V) (c : ℝ) :
    (1 + (c : ℂ) • (Mᴴ * M)).det = ∏ i, ((1 + c * μ i : ℝ) : ℂ) := by
  rw [hM, one_add_smul_unitary_conj hV, det_unitary_conj hV, det_diagonal]

theorem det_one_add_gram {M V : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    (hV : V * star V = 1) (hM : Mᴴ * M = V * diagonal (fun i => (μ i : ℂ)) * star V) :
    (1 + Mᴴ * M).det = ∏ i, ((1 + μ i : ℝ) : ℂ) := by
  have h := det_one_add_smul_gram hV hM 1
  simp only [Complex.ofReal_one, one_smul, one_mul] at h
  exact h

theorem re_trace_mul_conjTranspose (X : Matrix (Fin n) (Fin n) ℂ) :
    (X * Xᴴ).trace.re = frobeniusNormSq X := by
  have h : ∀ i, (X * Xᴴ) i i = ∑ j, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  unfold frobeniusNormSq
  simp only [Matrix.trace, Matrix.diag, h, Complex.re_sum, Complex.ofReal_re]

theorem re_trace_conjTranspose_mul (X : Matrix (Fin n) (Fin n) ℂ) :
    (Xᴴ * X).trace.re = frobeniusNormSq X := by
  rw [trace_mul_comm, re_trace_mul_conjTranspose]

theorem frobeniusNormSq_mul_unitary (G : Matrix (Fin n) (Fin n) ℂ) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V * star V = 1) : frobeniusNormSq (G * V) = frobeniusNormSq G := by
  rw [← re_trace_mul_conjTranspose, ← re_trace_mul_conjTranspose, conjTranspose_mul,
    show G * V * (Vᴴ * Gᴴ) = G * (V * star V) * Gᴴ by
      rw [star_eq_conjTranspose]
      noncomm_ring, hV, mul_one]

theorem frobeniusNormSq_mul_diagonal_le (X : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℝ)
    (he : ∀ j, |e j| ≤ 1) :
    frobeniusNormSq (X * diagonal (fun j => (e j : ℂ))) ≤ frobeniusNormSq X := by
  unfold frobeniusNormSq
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have h1 : |e j| ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_abs]
    exact he j
  nlinarith [sq_nonneg ‖X i j‖]

theorem det_one_add_gram_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    (1 + Mᴴ * M).det = (((1 + Mᴴ * M).det.re : ℝ) : ℂ) := by
  rw [det_one_add_conjTranspose_mul_self, Complex.ofReal_re]

theorem one_le_re_det_one_add_gram (M : Matrix (Fin n) (Fin n) ℂ) :
    1 ≤ (1 + Mᴴ * M).det.re := by
  rw [re_det_one_add_conjTranspose_mul_self]
  have h := single_le_sum (f := fun p : Finset (Fin n) × Finset (Fin n) =>
    ‖minor M p.1 p.2‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ ((∅ : Finset (Fin n)), ∅))
  simp only [minor_empty, norm_one, one_pow] at h
  exact h

theorem re_det_one_add_gram_le_exp (N : Matrix (Fin n) (Fin n) ℂ) :
    (1 + Nᴴ * N).det.re ≤ Real.exp (frobeniusNormSq N) := by
  obtain ⟨W, ν, hW1, hW2, hν, hN⟩ := exists_spectral_gram N
  rw [det_one_add_gram hW2 hN, ← Complex.ofReal_prod, Complex.ofReal_re]
  have htr : frobeniusNormSq N = ∑ i, ν i := by
    rw [← re_trace_conjTranspose_mul, hN, trace_unitary_conj hW1, trace_diagonal,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [htr, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => by linarith [hν i]) fun i _ => ?_
  linarith [Real.add_one_le_exp (ν i)]

theorem re_det_one_add_smul_gram_le_pow (M : Matrix (Fin n) (Fin n) ℂ) {c : ℝ} {m : ℕ}
    (hc : 0 ≤ c) (hcm : c ≤ m) :
    (1 + (c : ℂ) • (Mᴴ * M)).det.re ≤ (1 + Mᴴ * M).det.re ^ m := by
  obtain ⟨V, μ, hV1, hV2, hμ, hM⟩ := exists_spectral_gram M
  rw [det_one_add_smul_gram hV2 hM, det_one_add_gram hV2 hM, ← Complex.ofReal_prod,
    ← Complex.ofReal_prod, Complex.ofReal_re, Complex.ofReal_re, ← prod_pow]
  refine prod_le_prod₀ (fun i _ => by nlinarith [hμ i]) fun i _ => ?_
  have h1 : 1 + c * μ i ≤ 1 + (m : ℝ) * μ i := by nlinarith [hμ i]
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ μ i by linarith [hμ i]) m
  linarith

theorem det_one_add_gram_add_eq (M G : Matrix (Fin n) (Fin n) ℂ) :
    ∃ N : Matrix (Fin n) (Fin n) ℂ, frobeniusNormSq N ≤ frobeniusNormSq G ∧
      (1 + Mᴴ * M + Gᴴ * G).det = (1 + Mᴴ * M).det * (1 + Nᴴ * N).det := by
  obtain ⟨V, μ, hV1, hV2, hμ, hM⟩ := exists_spectral_gram M
  set F : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((Real.sqrt (1 + μ i) : ℝ) : ℂ) with hF
  set E : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun i => ((1 / Real.sqrt (1 + μ i) : ℝ) : ℂ) with hE
  have hpos : ∀ i, 0 < Real.sqrt (1 + μ i) := fun i => Real.sqrt_pos.mpr (by linarith [hμ i])
  have hFE : F * E = 1 := by
    rw [hF, hE, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, mul_one_div_cancel (hpos i).ne', Complex.ofReal_one]
  have hEF : E * F = 1 := by
    rw [hF, hE, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, one_div_mul_cancel (hpos i).ne', Complex.ofReal_one]
  have hFF : F * F = diagonal fun i => ((1 + 1 * μ i : ℝ) : ℂ) := by
    rw [hF, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [hμ i]), one_mul]
  have hEh : Eᴴ = E := by
    rw [hE, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨G * V * E, ?_, ?_⟩
  · calc frobeniusNormSq (G * V * E) ≤ frobeniusNormSq (G * V) := by
          rw [hE]
          refine frobeniusNormSq_mul_diagonal_le _ _ fun j => ?_
          rw [abs_of_pos (one_div_pos.mpr (hpos j))]
          rw [div_le_one (hpos j)]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + μ j) := Real.sqrt_le_sqrt (by linarith [hμ j])
      _ = frobeniusNormSq G := frobeniusNormSq_mul_unitary G hV2
  · have hkey : 1 + Mᴴ * M + Gᴴ * G =
        V * F * (1 + (G * V * E)ᴴ * (G * V * E)) * F * star V := by
      have h1 : V * F * (1 + (G * V * E)ᴴ * (G * V * E)) * F * star V =
          V * (F * F) * star V +
            (V * star V) * Gᴴ * G * (V * star V) := by
        rw [conjTranspose_mul, conjTranspose_mul, hEh, star_eq_conjTranspose]
        have h2 : V * F * (1 + E * (Vᴴ * Gᴴ) * (G * V * E)) * F * Vᴴ =
            V * (F * F) * Vᴴ + V * (F * E) * Vᴴ * Gᴴ * G * V * (E * F) * Vᴴ := by
          noncomm_ring
        rw [h2, hFE, hEF]
        noncomm_ring
      rw [h1, hFF, ← one_add_smul_unitary_conj hV2, hV2, ← hM]
      simp
    rw [hkey, det_mul, det_mul, det_mul, det_mul]
    have hdF : F.det * F.det = (1 + Mᴴ * M).det := by
      rw [← det_mul, hFF, det_diagonal, det_one_add_gram hV2 hM]
      simp
    have hdV : V.det * (star V).det = 1 := by rw [← det_mul, hV2, det_one]
    calc V.det * F.det * (1 + (G * V * E)ᴴ * (G * V * E)).det * F.det * (star V).det =
        (V.det * (star V).det) * (F.det * F.det) *
          (1 + (G * V * E)ᴴ * (G * V * E)).det := by ring
      _ = _ := by rw [hdV, hdF, one_mul]

theorem re_det_one_add_gram_add (M G : Matrix (Fin n) (Fin n) ℂ) :
    (1 + Mᴴ * M).det.re ≤ (1 + Mᴴ * M + Gᴴ * G).det.re ∧
      (1 + Mᴴ * M + Gᴴ * G).det.re ≤ (1 + Mᴴ * M).det.re * Real.exp (frobeniusNormSq G) := by
  obtain ⟨N, hN, h⟩ := det_one_add_gram_add_eq M G
  rw [h, det_one_add_gram_eq M, det_one_add_gram_eq N, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]
  have ha := one_le_re_det_one_add_gram M
  have hb := one_le_re_det_one_add_gram N
  have hc := re_det_one_add_gram_le_exp N
  have hd := Real.exp_le_exp.mpr hN
  constructor
  · nlinarith
  · nlinarith

end B0092
