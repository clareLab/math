module

public import B0077.Spectral.Hellinger
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0077

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder

section PartialTrace

variable {κ γ : Type*} [Fintype κ] [Fintype γ]

def partialTrace (ρ : Matrix (κ × γ) (κ × γ) ℂ) : Matrix κ κ ℂ :=
  fun i j => ∑ c, ρ (i, c) (j, c)

theorem trace_partialTrace (ρ : Matrix (κ × γ) (κ × γ) ℂ) :
    (partialTrace ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]

theorem trace_mul_kronecker_one [DecidableEq γ] (ρ : Matrix (κ × γ) (κ × γ) ℂ) (X : Matrix κ κ ℂ) :
    (ρ * X ⊗ₖ (1 : Matrix γ γ ℂ)).trace = (partialTrace ρ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type,
    partialTrace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.one_apply]

end PartialTrace

section Variational

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

noncomputable def resolventSum (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (t : ℝ) : ℝ :=
  ∑ j, ∑ l, eigenOverlap hρ hσ j l * hσ.eigenvalues l ^ 2 /
    (hρ.eigenvalues j + t * hσ.eigenvalues l)

noncomputable def variationalValue (ρ σ : Matrix n n ℂ) (t : ℝ) (Y : Matrix n n ℂ) : ℝ :=
  2 * (Yᴴ * σ).trace.re - (Yᴴ * ρ * Y).trace.re - t * (Yᴴ * Y * σ).trace.re

theorem trace_conj_eq {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) (M : Matrix n n ℂ) :
    (V * M * Vᴴ).trace = M.trace := by
  rw [trace_mul_cycle, hV, Matrix.one_mul]

theorem eq_conj_diagonal (hρ : ρ.IsHermitian) :
    ρ = (hρ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun k => (hρ.eigenvalues k : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [← cfc_id_eq hρ]
  rw [cfc_eq_conj]

theorem two_mul_re_sub_le (z a : ℂ) {c : ℝ} (hc : 0 < c) :
    2 * (star z * a).re - c * ‖z‖ ^ 2 ≤ ‖a‖ ^ 2 / c := by
  rw [le_div_iff₀ hc]
  have h1 : (star z * a).re = z.re * a.re + z.im * a.im := by
    simp [Complex.mul_re]
  rw [h1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg (a.re - c * z.re), sq_nonneg (a.im - c * z.im)]

theorem two_mul_re_sub_eq (a : ℂ) {c : ℝ} (hc : 0 < c) :
    2 * (star (a / c) * a).re - c * ‖a / c‖ ^ 2 = ‖a‖ ^ 2 / c := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h1 : star (a / c) * a = ((‖a‖ ^ 2 / c : ℝ) : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.star_def,
      star_mul_self_eq]
    push_cast
    rfl
  rw [h1, Complex.ofReal_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  field_simp
  ring

theorem variationalValue_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (t : ℝ)
    (Z : Matrix n n ℂ) :
    variationalValue ρ σ t ((hρ.eigenvectorUnitary : Matrix n n ℂ) * Z *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
    ∑ j, ∑ l, (2 * (star (Z j l) * (((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) j l * (hσ.eigenvalues l : ℂ))).re -
      (hρ.eigenvalues j + t * hσ.eigenvalues l) * ‖Z j l‖ ^ 2) := by
  set U := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set V := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  set Dμ := diagonal (fun k => (hρ.eigenvalues k : ℂ))
  set Dν := diagonal (fun k => (hσ.eigenvalues k : ℂ))
  have hU : ∀ X, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, eigenvectorUnitary_conjTranspose_mul hρ, Matrix.one_mul]
  have hV : ∀ X, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, eigenvectorUnitary_conjTranspose_mul hσ, Matrix.one_mul]
  have hVV : Vᴴ * V = 1 := eigenvectorUnitary_conjTranspose_mul hσ
  have hρe : ρ = U * Dμ * Uᴴ := eq_conj_diagonal hρ
  have hσe : σ = V * Dν * Vᴴ := eq_conj_diagonal hσ
  have e1 : (U * Z * Vᴴ)ᴴ * σ = V * (Zᴴ * (Uᴴ * V) * Dν) * Vᴴ := by
    rw [hσe]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e2 : (U * Z * Vᴴ)ᴴ * ρ * (U * Z * Vᴴ) = V * (Zᴴ * Dμ * Z) * Vᴴ := by
    rw [hρe]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU]
  have e3 : (U * Z * Vᴴ)ᴴ * (U * Z * Vᴴ) * σ = V * (Zᴴ * Z * Dν) * Vᴴ := by
    rw [hσe]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU, hV]
  have t1 : ∀ W : Matrix n n ℂ, (Zᴴ * W * Dν).trace =
      ∑ j, ∑ l, star (Z j l) * (W j l * (hσ.eigenvalues l : ℂ)) := by
    intro W
    rw [Matrix.trace]
    simp only [Matrix.diag, Dν, mul_diagonal]
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hD : Dμ * Z = Matrix.of (fun j l => (hρ.eigenvalues j : ℂ) * Z j l) := by
    ext j l
    simp only [Dμ, diagonal_mul, Matrix.of_apply]
  have t2 : (Zᴴ * Dμ * Z).trace =
      ∑ j, ∑ l, ((hρ.eigenvalues j * ‖Z j l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, hD]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, star_mul_self_eq]
    push_cast
    ring
  have t3 : (Zᴴ * Z * Dν).trace =
      ∑ j, ∑ l, ((hσ.eigenvalues l * ‖Z j l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Dν, mul_diagonal]
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul_self_eq]
    push_cast
    ring
  rw [variationalValue, e1, e2, e3, trace_conj_eq hVV, trace_conj_eq hVV, trace_conj_eq hVV, t1,
    t2, t3, Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.ofReal_re]
  ring

theorem conj_mul_conj_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (Y : Matrix n n ℂ) :
    (hρ.eigenvectorUnitary : Matrix n n ℂ) * ((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Y *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)) * (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ = Y := by
  simp only [← Matrix.mul_assoc, eigenvectorUnitary_mul_conjTranspose hρ, Matrix.one_mul]
  rw [Matrix.mul_assoc, eigenvectorUnitary_mul_conjTranspose hσ, Matrix.mul_one]

theorem norm_overlap_mul_sq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (j l : n) :
    ‖((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ)) j l *
      (hσ.eigenvalues l : ℂ)‖ ^ 2 = eigenOverlap hρ hσ j l * hσ.eigenvalues l ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, eigenOverlap]

theorem variationalValue_le (hρ : ρ.PosDef) (hσ : σ.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (Y : Matrix n n ℂ) : variationalValue ρ σ t Y ≤ resolventSum hρ.1 hσ.1 t := by
  rw [← conj_mul_conj_eq hρ.1 hσ.1 Y, variationalValue_eq, resolventSum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have hc : 0 < hρ.1.eigenvalues j + t * hσ.1.eigenvalues l :=
    add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos j)
      (mul_nonneg ht (hσ.eigenvalues_pos l).le)
  rw [← norm_overlap_mul_sq]
  exact two_mul_re_sub_le _ _ hc

theorem exists_variationalValue_eq (hρ : ρ.PosDef) (hσ : σ.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Y : Matrix n n ℂ, variationalValue ρ σ t Y = resolventSum hρ.1 hσ.1 t := by
  set W := (hρ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.1.eigenvectorUnitary : Matrix n n ℂ)
  refine ⟨(hρ.1.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.of (fun j l => W j l * (hσ.1.eigenvalues l : ℂ) /
      ((hρ.1.eigenvalues j + t * hσ.1.eigenvalues l : ℝ) : ℂ)) *
    (hσ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ, ?_⟩
  rw [variationalValue_eq, resolventSum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have hc : 0 < hρ.1.eigenvalues j + t * hσ.1.eigenvalues l :=
    add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos j)
      (mul_nonneg ht (hσ.eigenvalues_pos l).le)
  rw [Matrix.of_apply, ← norm_overlap_mul_sq]
  exact two_mul_re_sub_eq _ hc

end Variational

section Kronecker

variable {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ]

theorem variationalValue_kronecker (ρ σ : Matrix (κ × γ) (κ × γ) ℂ) (t : ℝ) (Y : Matrix κ κ ℂ) :
    variationalValue ρ σ t (Y ⊗ₖ (1 : Matrix γ γ ℂ)) =
      variationalValue (partialTrace ρ) (partialTrace σ) t Y := by
  have hc : (Y ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ = Yᴴ ⊗ₖ (1 : Matrix γ γ ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have e1 : ((Y ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * σ).trace = (Yᴴ * partialTrace σ).trace := by
    rw [hc, trace_mul_comm, trace_mul_kronecker_one, trace_mul_comm]
  have e2 : ((Y ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * ρ * (Y ⊗ₖ (1 : Matrix γ γ ℂ))).trace =
      (Yᴴ * partialTrace ρ * Y).trace := by
    rw [hc, trace_mul_cycle, ← mul_kronecker_mul, Matrix.one_mul, trace_mul_comm,
      trace_mul_kronecker_one, ← Matrix.mul_assoc, trace_mul_cycle]
  have e3 : ((Y ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (Y ⊗ₖ (1 : Matrix γ γ ℂ)) * σ).trace =
      (Yᴴ * Y * partialTrace σ).trace := by
    rw [hc, ← mul_kronecker_mul, Matrix.one_mul, trace_mul_comm, trace_mul_kronecker_one,
      trace_mul_comm]
  rw [variationalValue, variationalValue, e1, e2, e3]

theorem resolventSum_partialTrace_le [DecidableEq κ] {ρ σ : Matrix (κ × γ) (κ × γ) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (hρ' : (partialTrace ρ).PosDef)
    (hσ' : (partialTrace σ).PosDef) {t : ℝ}
    (ht : 0 ≤ t) : resolventSum hρ'.1 hσ'.1 t ≤ resolventSum hρ.1 hσ.1 t := by
  obtain ⟨Y, hY⟩ := exists_variationalValue_eq hρ' hσ' ht
  rw [← hY, ← variationalValue_kronecker]
  exact variationalValue_le hρ hσ ht _

end Kronecker

section Integral

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

noncomputable def truncatedRelativeEntropy (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (T : ℝ) :
    ℝ :=
  ∑ j, ∑ l, eigenOverlap hρ hσ j l * hρ.eigenvalues j * (Real.log (1 + T) +
    Real.log (hρ.eigenvalues j) - Real.log (hρ.eigenvalues j + T * hσ.eigenvalues l))

theorem truncatedRelativeEntropy_zero (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    truncatedRelativeEntropy hρ hσ 0 = 0 := by
  simp [truncatedRelativeEntropy]

theorem hasDerivAt_truncatedRelativeEntropy (hρ : ρ.PosDef) (hσ : σ.PosDef) {T : ℝ}
    (hT : 0 ≤ T) : HasDerivAt (truncatedRelativeEntropy hρ.1 hσ.1)
      ((∑ j, hρ.1.eigenvalues j) / (1 + T) - ∑ l, hσ.1.eigenvalues l +
        T * resolventSum hρ.1 hσ.1 T) T := by
  have hpos : ∀ j l, 0 < hρ.1.eigenvalues j + T * hσ.1.eigenvalues l := fun j l =>
    add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos j) (mul_nonneg hT (hσ.eigenvalues_pos l).le)
  have h1T : (0 : ℝ) < 1 + T := by linarith
  have hd : ∀ j l, HasDerivAt (fun T => eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j *
      (Real.log (1 + T) + Real.log (hρ.1.eigenvalues j) -
        Real.log (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l)))
      (eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j *
        (1 / (1 + T) + 0 - 1 * hσ.1.eigenvalues l /
          (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l))) T := by
    intro j l
    have ha : HasDerivAt (fun T : ℝ => Real.log (1 + T)) (1 / (1 + T)) T :=
      ((hasDerivAt_id T).const_add 1).log h1T.ne'
    have hb : HasDerivAt (fun T : ℝ => Real.log (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l))
        (1 * hσ.1.eigenvalues l / (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l)) T :=
      (((hasDerivAt_id T).mul_const (hσ.1.eigenvalues l)).const_add
        (hρ.1.eigenvalues j)).log (hpos j l).ne'
    exact ((ha.add (hasDerivAt_const T _)).sub hb).const_mul _
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hd j l).congr_deriv ?_
  have e1 : ∀ j l, eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j *
      (1 / (1 + T) + 0 - 1 * hσ.1.eigenvalues l /
        (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l)) =
      eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j / (1 + T) -
        eigenOverlap hρ.1 hσ.1 j l * hσ.1.eigenvalues l +
        T * (eigenOverlap hρ.1 hσ.1 j l * hσ.1.eigenvalues l ^ 2 /
          (hρ.1.eigenvalues j + T * hσ.1.eigenvalues l)) := by
    intro j l
    have h := (hpos j l).ne'
    field_simp
    ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ j, ∑ l, eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j / (1 + T) =
      (∑ j, hρ.1.eigenvalues j) / (1 + T) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, sum_eigenOverlap_right, one_mul]
  have s2 : ∑ j, ∑ l, eigenOverlap hρ.1 hσ.1 j l * hσ.1.eigenvalues l =
      ∑ l, hσ.1.eigenvalues l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, sum_eigenOverlap_left, one_mul]
  rw [s1, s2, resolventSum, Finset.mul_sum]
  simp only [Finset.mul_sum]

theorem truncatedRelativeEntropy_partialTrace_le {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {ρ σ : Matrix (κ × γ) (κ × γ) ℂ} (hρ : ρ.PosDef)
    (hσ : σ.PosDef) (hρ' : (partialTrace ρ).PosDef) (hσ' : (partialTrace σ).PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    truncatedRelativeEntropy hρ'.1 hσ'.1 T ≤ truncatedRelativeEntropy hρ.1 hσ.1 T := by
  have trρ : ∑ j, hρ'.1.eigenvalues j = ∑ j, hρ.1.eigenvalues j := by
    rw [← re_trace_eq_sum_eigenvalues, ← re_trace_eq_sum_eigenvalues, trace_partialTrace]
  have trσ : ∑ j, hσ'.1.eigenvalues j = ∑ j, hσ.1.eigenvalues j := by
    rw [← re_trace_eq_sum_eigenvalues, ← re_trace_eq_sum_eigenvalues, trace_partialTrace]
  set G : ℝ → ℝ := fun T =>
    truncatedRelativeEntropy hρ.1 hσ.1 T - truncatedRelativeEntropy hρ'.1 hσ'.1 T with hG
  have hd : ∀ T, 0 ≤ T → HasDerivAt G (T * (resolventSum hρ.1 hσ.1 T -
      resolventSum hρ'.1 hσ'.1 T)) T := by
    intro T hT
    have h := (hasDerivAt_truncatedRelativeEntropy hρ hσ hT).sub
      (hasDerivAt_truncatedRelativeEntropy hρ' hσ' hT)
    convert h using 1
    rw [trρ, trσ]
    ring
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hd x (le_of_lt hx)).deriv]
      exact mul_nonneg (le_of_lt hx)
        (sub_nonneg.mpr (resolventSum_partialTrace_le hρ hσ hρ' hσ' (le_of_lt hx)))
  have h0 : G 0 = 0 := by
    simp only [hG, truncatedRelativeEntropy_zero, sub_self]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  rw [h0] at h
  simp only [hG] at h
  linarith

theorem tendsto_log_sub_log {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    Tendsto (fun T => Real.log (1 + T) - Real.log (μ + T * ν)) atTop (𝓝 (-Real.log ν)) := by
  have h1 : Tendsto (fun T : ℝ => (T⁻¹ + 1) / (μ * T⁻¹ + ν)) atTop (𝓝 ((0 + 1) / (μ * 0 + ν))) :=
    (tendsto_inv_atTop_zero.add tendsto_const_nhds).div
      ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds)
      (by simpa using hν.ne')
  have hv : (0 + 1) / (μ * 0 + ν) = ν⁻¹ := by ring
  rw [hv] at h1
  have h2 := ((Real.continuousAt_log (inv_ne_zero hν.ne')).tendsto).comp h1
  rw [Real.log_inv] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hA : 0 < 1 + T := by linarith
  have hB : 0 < μ + T * ν := by positivity
  have e : (T⁻¹ + 1) / (μ * T⁻¹ + ν) = (1 + T) / (μ + T * ν) := by
    field_simp
  simp only [Function.comp_apply]
  rw [e, Real.log_div hA.ne' hB.ne']

theorem tendsto_truncatedRelativeEntropy (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Tendsto (truncatedRelativeEntropy hρ.1 hσ.1) atTop (𝓝 (relativeEntropy hρ.1 hσ.1)) := by
  unfold truncatedRelativeEntropy relativeEntropy
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => ?_
  have h := (tendsto_const_nhds (x := Real.log (hρ.1.eigenvalues j))).add
    (tendsto_log_sub_log (hρ.eigenvalues_pos j) (hσ.eigenvalues_pos l))
  have h' := h.const_mul (eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j)
  convert h' using 1
  · funext T
    ring

theorem relativeEntropy_partialTrace_le {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {ρ σ : Matrix (κ × γ) (κ × γ) ℂ} (hρ : ρ.PosDef)
    (hσ : σ.PosDef) (hρ' : (partialTrace ρ).PosDef) (hσ' : (partialTrace σ).PosDef) :
    relativeEntropy hρ'.1 hσ'.1 ≤ relativeEntropy hρ.1 hσ.1 :=
  le_of_tendsto_of_tendsto (tendsto_truncatedRelativeEntropy hρ' hσ')
    (tendsto_truncatedRelativeEntropy hρ hσ)
    (eventually_atTop.mpr ⟨0, fun _ hT =>
      truncatedRelativeEntropy_partialTrace_le hρ hσ hρ' hσ' hT⟩)

end Integral

end B0077
