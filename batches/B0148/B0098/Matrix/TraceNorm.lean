module

public import B0098.Matrix.Support
public import B0098.Basic

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι m n : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n]

theorem sqrt_eq_cfc {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M = hM.1.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_real_sqrt M (nonneg_iff_posSemidef.mpr hM), cfcₙ_eq_cfc, hM.1.cfc_eq]

theorem traceNorm_eq (X : Matrix m n ℂ) (h : (Xᴴ * X).PosSemidef) :
    traceNorm X = (h.1.cfc Real.sqrt).trace.re := by
  rw [traceNorm, sqrt_eq_cfc h]

theorem traceNorm_nonneg (X : Matrix m n ℂ) : 0 ≤ traceNorm X := by
  rw [traceNorm_eq X (posSemidef_conjTranspose_mul_self X), ← sum_eigenvalues_eq_re_trace]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem re_trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have h := re_trace_nonneg (hB.mul_mul_conjTranspose_same (hA.1.cfc Real.sqrt))
  rwa [conjTranspose_cfc, trace_mul_cycle, cfc_sqrt_mul_self hA] at h

theorem re_trace_mul_le {A B : Matrix ι ι ℂ} (hQ : (1 - A).PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ B.trace.re := by
  have h := re_trace_mul_nonneg hQ hB
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
  linarith

theorem exists_polar (X : Matrix m n ℂ) (h : (Xᴴ * X).PosSemidef) :
    ∃ W : Matrix n m ℂ, (1 - W * Wᴴ).PosSemidef ∧ Wᴴ * h.1.cfc Real.sqrt = X ∧
      (X * W).trace = (traceNorm X : ℂ) := by
  obtain ⟨h1, h2⟩ := factor_through_sqrt h (C := Xᴴ) (by rw [conjTranspose_conjTranspose])
  refine ⟨h.1.cfc pseudoInverseSqrt * Xᴴ, h2, ?_, ?_⟩
  · have e := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_cfc, conjTranspose_conjTranspose] at e
  · rw [trace_mul_comm, Matrix.mul_assoc]
    have e : h.1.cfc pseudoInverseSqrt * h.1.cfc (fun x => x) = h.1.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      exact cfc_congr_eigenvalues _ fun k => by
        rw [mul_comm]; exact mul_pseudoInverseSqrt (h.eigenvalues_nonneg k)
    rw [cfc_id_eq] at e
    rw [e, trace_cfc_eq_ofReal, traceNorm_eq X h]

theorem norm_trace_mul_le_traceNorm (X : Matrix m n ℂ) {U : Matrix n m ℂ}
    (hU : (1 - U * Uᴴ).PosSemidef) : ‖(X * U).trace‖ ≤ traceNorm X := by
  have h := posSemidef_conjTranspose_mul_self X
  obtain ⟨W, hW, hWX, -⟩ := exists_polar X h
  have hRR : h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) *
      h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = h.1.cfc Real.sqrt := by
    rw [cfc_mul_cfc]
    exact cfc_congr_eigenvalues _ fun k => Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hRh := conjTranspose_cfc h.1 (fun x => Real.sqrt (Real.sqrt x))
  generalize h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = R at hRR hRh
  have htr : (X * U).trace = ((Wᴴ * R) * (R * U)).trace := by
    rw [← hWX, ← hRR]
    simp only [Matrix.mul_assoc]
  have h1 : frobeniusNorm (Wᴴ * R) ≤ frobeniusNorm R :=
    frobeniusNorm_mul_le_left (C := Wᴴ) (by rw [conjTranspose_conjTranspose]; exact hW) R
  have h2 : frobeniusNorm (R * U) ≤ frobeniusNorm R := frobeniusNorm_mul_le_right hU R
  have hF : frobeniusNorm R * frobeniusNorm R = traceNorm X := by
    rw [← sq, frobeniusNorm_sq_eq_re_trace, hRh, hRR, traceNorm_eq X h]
  calc ‖(X * U).trace‖ = ‖((Wᴴ * R) * (R * U)).trace‖ := by rw [htr]
    _ ≤ frobeniusNorm (Wᴴ * R) * frobeniusNorm (R * U) := norm_trace_mul_le _ _
    _ ≤ frobeniusNorm R * frobeniusNorm R :=
        mul_le_mul h1 h2 (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    _ = traceNorm X := hF

theorem re_trace_mul_le_traceNorm (X : Matrix m n ℂ) {U : Matrix n m ℂ}
    (hU : (1 - U * Uᴴ).PosSemidef) : (X * U).trace.re ≤ traceNorm X :=
  (Complex.re_le_norm _).trans (norm_trace_mul_le_traceNorm X hU)

theorem posSemidef_one_sub_one : (1 - (1 : Matrix ι ι ℂ) * 1ᴴ).PosSemidef := by
  rw [conjTranspose_one, Matrix.mul_one, sub_self]
  exact PosSemidef.zero

theorem norm_trace_le_traceNorm (X : Matrix ι ι ℂ) : ‖X.trace‖ ≤ traceNorm X := by
  simpa using norm_trace_mul_le_traceNorm X posSemidef_one_sub_one

theorem re_trace_le_traceNorm (X : Matrix ι ι ℂ) : X.trace.re ≤ traceNorm X :=
  (Complex.re_le_norm _).trans (norm_trace_le_traceNorm X)

theorem traceNorm_add_le (X Y : Matrix m n ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨W, hW, -, htr⟩ := exists_polar (X + Y) (posSemidef_conjTranspose_mul_self _)
  have e : traceNorm (X + Y) = (X * W).trace.re + (Y * W).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, htr, Complex.ofReal_re]
  rw [e]
  exact add_le_add (re_trace_mul_le_traceNorm X hW) (re_trace_mul_le_traceNorm Y hW)

theorem traceNorm_neg (X : Matrix m n ℂ) : traceNorm (-X) = traceNorm X := by
  rw [traceNorm, traceNorm, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem traceNorm_sub_comm (X Y : Matrix m n ℂ) : traceNorm (X - Y) = traceNorm (Y - X) := by
  rw [← traceNorm_neg, neg_sub]

theorem traceNorm_of_posSemidef {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    traceNorm X = X.trace.re := by
  rw [traceNorm, hX.1.eq, CFC.sqrt_mul_self X (nonneg_iff_posSemidef.mpr hX)]

theorem abs_eq_max_add_max (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]

theorem max_sub_max_eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem traceNorm_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ k, |hX.eigenvalues k| := by
  have hb : (hX.cfc (fun x => |x|)).PosSemidef := posSemidef_cfc hX fun _ => abs_nonneg _
  have hbb : hX.cfc (fun x => |x|) * hX.cfc (fun x => |x|) = Xᴴ * X := by
    rw [cfc_mul_cfc, hX.eq]
    have e : hX.cfc (fun x => x) * hX.cfc (fun x => x) = X * X := by rw [cfc_id_eq]
    rw [← e, cfc_mul_cfc]
    exact cfc_congr_eigenvalues _ fun k => abs_mul_abs_self _
  rw [traceNorm, CFC.sqrt_unique hbb (nonneg_iff_posSemidef.mpr hb)]
  exact (sum_eigenvalues_eq_re_trace hX (fun x => |x|)).symm

theorem heaviside_mul_self_eq_max (x : ℝ) : heaviside x * x = max x 0 := by
  unfold heaviside
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.mp h)]

theorem heaviside_neg_mul_self_eq (x : ℝ) : heaviside (-x) * x = -max (-x) 0 := by
  unfold heaviside
  split_ifs with h
  · rw [one_mul, max_eq_left h.le, neg_neg]
  · rw [zero_mul, max_eq_right (not_lt.mp h), neg_zero]

theorem sum_max_eq_re_trace {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    ∑ k, max (hD.eigenvalues k) 0 = (hD.cfc heaviside * D).trace.re := by
  have e : hD.cfc heaviside * hD.cfc (fun x => x) = hD.cfc (fun x => max x 0) := by
    rw [cfc_mul_cfc]
    exact cfc_congr_eigenvalues hD fun k => heaviside_mul_self_eq_max _
  rw [cfc_id_eq] at e
  rw [e]
  exact sum_eigenvalues_eq_re_trace hD (fun x => max x 0)

theorem sum_max_neg_eq_re_trace {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    ∑ k, max (-hD.eigenvalues k) 0 = -(hD.cfc (fun x => heaviside (-x)) * D).trace.re := by
  have e : hD.cfc (fun x => heaviside (-x)) * hD.cfc (fun x => x) =
      hD.cfc (fun x => -max (-x) 0) := by
    rw [cfc_mul_cfc]
    exact cfc_congr_eigenvalues hD fun k => heaviside_neg_mul_self_eq _
  rw [cfc_id_eq] at e
  have hs := sum_eigenvalues_eq_re_trace hD (fun x => -max (-x) 0)
  rw [e, ← hs, Finset.sum_neg_distrib, neg_neg]

theorem re_trace_eq_sum_eigenvalues {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    D.trace.re = ∑ k, hD.eigenvalues k := by
  have hs := sum_eigenvalues_eq_re_trace hD (fun x => x)
  rw [hs, cfc_id_eq]

theorem traceDistance_eq_max {ρ σ : Matrix ι ι ℂ} (h : (ρ - σ).IsHermitian) :
    traceDistance ρ σ =
      max (∑ k, max (h.eigenvalues k) 0) (∑ k, max (-h.eigenvalues k) 0) := by
  have h1 : traceNorm (ρ - σ) =
      ∑ k, max (h.eigenvalues k) 0 + ∑ k, max (-h.eigenvalues k) 0 := by
    rw [traceNorm_of_isHermitian h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => abs_eq_max_add_max _
  have h2 : ρ.trace.re - σ.trace.re =
      ∑ k, max (h.eigenvalues k) 0 - ∑ k, max (-h.eigenvalues k) 0 := by
    rw [← Complex.sub_re, ← trace_sub, ← Finset.sum_sub_distrib, re_trace_eq_sum_eigenvalues h]
    exact Finset.sum_congr rfl fun k _ => (max_sub_max_eq _).symm
  rw [traceDistance, h1, h2]
  generalize ∑ k, max (h.eigenvalues k) 0 = a
  generalize ∑ k, max (-h.eigenvalues k) 0 = b
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (by linarith), max_eq_right hab]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hab]
    ring

theorem re_trace_mul_le_sum_max {D Q : Matrix ι ι ℂ} (hD : D.IsHermitian) (hQ : Q.PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) : (Q * D).trace.re ≤ ∑ k, max (hD.eigenvalues k) 0 := by
  have hP : (hD.cfc (fun x => max x 0)).PosSemidef := posSemidef_cfc hD fun _ => le_max_right _ _
  have hN : (hD.cfc (fun x => max (-x) 0)).PosSemidef :=
    posSemidef_cfc hD fun _ => le_max_right _ _
  have e : D = hD.cfc (fun x => max x 0) - hD.cfc (fun x => max (-x) 0) := by
    rw [← cfc_sub]
    exact (cfc_id_eq hD).symm.trans (cfc_congr_eigenvalues hD fun k => (max_sub_max_eq _).symm)
  have h1 := re_trace_mul_le hQ1 hP
  have h2 := re_trace_mul_nonneg hQ hN
  have hs := sum_eigenvalues_eq_re_trace hD (fun x => max x 0)
  rw [hs]
  conv_lhs => rw [e]
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

theorem posSemidef_cfc_heaviside {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (f : ℝ → ℝ) :
    (hD.cfc (fun x => heaviside (f x))).PosSemidef :=
  posSemidef_cfc hD fun _ => heaviside_nonneg _

theorem posSemidef_one_sub_cfc_heaviside' {D : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (f : ℝ → ℝ) : (1 - hD.cfc (fun x => heaviside (f x))).PosSemidef := by
  rw [← cfc_const_one hD]
  exact posSemidef_cfc_sub hD fun k => heaviside_le_one _

theorem cfc_heaviside_mul_self {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (f : ℝ → ℝ) :
    hD.cfc (fun x => heaviside (f x)) * hD.cfc (fun x => heaviside (f x)) =
      hD.cfc (fun x => heaviside (f x)) := by
  rw [cfc_mul_cfc]
  exact cfc_congr_eigenvalues hD fun k => heaviside_mul_heaviside _

end B0098
