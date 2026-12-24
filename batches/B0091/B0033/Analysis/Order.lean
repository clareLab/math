module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ntr (X : Mat n) : ℝ := (trace X).re / n

def hs (X : Mat n) : ℝ := ntr (Xᴴ * X)

def IsContraction (Z : Matrix ι ι ℂ) : Prop := Zᴴ * Z ≤ 1

theorem continuousOn_spectrum (A : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  Matrix.finite_real_spectrum.continuousOn f

omit [DecidableEq ι] in
theorem trace_re_nonneg {Y : Matrix ι ι ℂ} (h : 0 ≤ Y) : 0 ≤ (trace Y).re :=
  (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp h).trace_nonneg).1

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_of_nonneg {Y : Matrix ι ι ℂ} (h : 0 ≤ Y) : Y.IsHermitian :=
  (nonneg_iff_posSemidef.mp h).isHermitian

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem conjTranspose_mul_self_nonneg (Y : Matrix κ ι ℂ) : 0 ≤ Yᴴ * Y :=
  (posSemidef_conjTranspose_mul_self Y).nonneg

omit [DecidableEq ι] in
theorem conj_nonneg {X C : Matrix ι ι ℂ} (hX : 0 ≤ X) (hC : C.IsHermitian) : 0 ≤ C * X * C := by
  have h := star_left_conjugate_nonneg hX C
  rwa [star_eq_conjTranspose, hC.eq] at h

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem conj_le {X Y : Matrix ι ι ℂ} (h : X ≤ Y) (B : Matrix ι κ ℂ) :
    Bᴴ * X * B ≤ Bᴴ * Y * B := by
  rw [Matrix.le_iff] at h ⊢
  have h' := h.conjTranspose_mul_mul_same B
  rwa [Matrix.mul_sub, Matrix.sub_mul] at h'

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem conjTranspose_conj_nonneg {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (B : Matrix ι κ ℂ) :
    0 ≤ Bᴴ * X * B :=
  ((nonneg_iff_posSemidef.mp hX).conjTranspose_mul_mul_same B).nonneg

theorem trace_mul_nonneg {P Y : Matrix ι ι ℂ} (hP : 0 ≤ P) (hY : 0 ≤ Y) :
    0 ≤ (trace (P * Y)).re := by
  have hS : star (CFC.sqrt P) = CFC.sqrt P :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have h := trace_re_nonneg (star_left_conjugate_nonneg hY (CFC.sqrt P))
  rw [hS] at h
  rw [← CFC.sqrt_mul_sqrt_self P hP, Matrix.mul_assoc, trace_mul_comm]
  exact h

theorem mul_self_le_self {H : Matrix ι ι ℂ} (h0 : 0 ≤ H) (h1 : H ≤ 1) : H * H ≤ H := by
  have hH := isHermitian_of_nonneg h0
  have a := conj_nonneg h0 (isHermitian_one.sub hH)
  have b := conj_nonneg (sub_nonneg.mpr h1) hH
  have e : H - H * H = (1 - H) * H * (1 - H) + H * (1 - H) * H := by noncomm_ring
  rw [← sub_nonneg, e]
  exact add_nonneg a b

theorem isContraction_of_nonneg_le_one {H : Matrix ι ι ℂ} (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    IsContraction H := by
  unfold IsContraction
  rw [(isHermitian_of_nonneg h0).eq]
  exact (mul_self_le_self h0 h1).trans h1

theorem IsContraction.smul {Z : Matrix ι ι ℂ} (hZ : IsContraction Z) {u : ℂ} (hu : ‖u‖ = 1) :
    IsContraction (u • Z) := by
  unfold IsContraction at *
  have hu' : star u * u = 1 := by
    rw [show star u = (starRingEnd ℂ) u from rfl, Complex.conj_mul', hu]
    simp
  rw [conjTranspose_smul, smul_mul_smul_comm, hu', one_smul]
  exact hZ

theorem spectrum_le_of_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b : ℝ}
    (h : H ≤ algebraMap ℝ (Matrix ι ι ℂ) b) : ∀ x ∈ spectrum ℝ H, x ≤ b :=
  (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp h

theorem le_spectrum_of_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {a : ℝ}
    (h : algebraMap ℝ (Matrix ι ι ℂ) a ≤ H) : ∀ x ∈ spectrum ℝ H, a ≤ x :=
  (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp h

theorem spectrum_nonneg {H : Matrix ι ι ℂ} (h : 0 ≤ H) : ∀ x ∈ spectrum ℝ H, 0 ≤ x :=
  le_spectrum_of_le (isHermitian_of_nonneg h) (by rwa [map_zero])

theorem spectrum_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : H ≤ 1) :
    ∀ x ∈ spectrum ℝ H, x ≤ 1 :=
  spectrum_le_of_le hH (by rwa [map_one])

theorem neg_one_le_spectrum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : -1 ≤ H) :
    ∀ x ∈ spectrum ℝ H, -1 ≤ x :=
  le_spectrum_of_le hH (by rwa [map_neg, map_one])

theorem mul_self_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h₁ : -1 ≤ H) (h₂ : H ≤ 1) :
    H * H ≤ 1 := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have e : H * H = cfc (fun t : ℝ => t * t) H := by
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) H, cfc_id' ℝ H]
  rw [e]
  apply cfc_le_one
  intro x hx
  have a := neg_one_le_spectrum hH h₁ x hx
  have b := spectrum_le_one hH h₂ x hx
  nlinarith

theorem trace_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f H) = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

theorem re_trace_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (trace (cfc f H)).re = ∑ i, f (hH.eigenvalues i) := by
  rw [trace_cfc hH f, Complex.re_sum]
  simp

theorem re_trace_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (trace H).re = ∑ i, hH.eigenvalues i := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  conv_lhs => rw [← cfc_id' ℝ H]
  exact re_trace_cfc hH _

theorem eig_abs_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h₁ : -1 ≤ H) (h₂ : H ≤ 1)
    (i : ι) : |hH.eigenvalues i| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_spectrum hH h₁ _ (hH.eigenvalues_mem_spectrum_real i),
    spectrum_le_one hH h₂ _ (hH.eigenvalues_mem_spectrum_real i)⟩

omit [DecidableEq ι] in
theorem sum_le_card_support (g e : ι → ℝ) (h0 : ∀ i, e i = 0 → g i ≤ 0) (h1 : ∀ i, g i ≤ 1) :
    ∑ i, g i ≤ Fintype.card {i // e i ≠ 0} := by
  have hc : (Fintype.card {i // e i ≠ 0} : ℝ) = ∑ i, if e i ≠ 0 then (1 : ℝ) else 0 := by
    rw [Fintype.card_subtype, Finset.natCast_card_filter]
  rw [hc]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact h1 i
  · exact h0 i (not_not.mp hi)

theorem abs_trace_le_rank {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h₁ : -1 ≤ H) (h₂ : H ≤ 1) :
    |(trace H).re| ≤ H.rank := by
  rw [re_trace_eq_sum hH, hH.rank_eq_card_non_zero_eigs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_card_support _ _ (fun i hi => by simp [hi]) (eig_abs_le_one hH h₁ h₂)

theorem trace_sq_le_rank {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h₁ : -1 ≤ H) (h₂ : H ≤ 1) :
    (trace (H * H)).re ≤ H.rank := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have e : H * H = cfc (fun t : ℝ => t * t) H := by
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) H, cfc_id' ℝ H]
  rw [e, re_trace_cfc hH, hH.rank_eq_card_non_zero_eigs]
  refine sum_le_card_support _ _ (fun i hi => by simp [hi]) fun i => ?_
  have := abs_le.mp (eig_abs_le_one hH h₁ h₂ i)
  nlinarith

omit [DecidableEq ι] in
theorem re_trace_mul_conjTranspose {P Z : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    (trace (P * Zᴴ)).re = (trace (P * Z)).re := by
  have e : P * Zᴴ = (Z * P)ᴴ := by rw [conjTranspose_mul, hP.eq]
  rw [e, trace_conjTranspose, trace_mul_comm Z P]
  exact Complex.conj_re _

theorem re_trace_mul_le_of_isContraction {P Z : Matrix ι ι ℂ} (hP : 0 ≤ P) (hZ : IsContraction Z) :
    (trace (P * Z)).re ≤ (trace P).re := by
  have hH := isHermitian_of_nonneg hP
  have h1 : 0 ≤ (1 - Z)ᴴ * (1 - Z) + (1 - Zᴴ * Z) :=
    add_nonneg (conjTranspose_mul_self_nonneg _) (sub_nonneg.mpr hZ)
  have e : (1 - Z)ᴴ * (1 - Z) + (1 - Zᴴ * Z) = (1 - Z) + (1 - Zᴴ) := by
    rw [conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  rw [e] at h1
  have h2 := trace_mul_nonneg hP h1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re] at h2
  rw [re_trace_mul_conjTranspose hH] at h2
  linarith

theorem exists_phase (t : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * t = ‖t‖ := by
  refine ⟨Complex.exp (((-Complex.arg t : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  calc Complex.exp (((-Complex.arg t : ℝ) : ℂ) * Complex.I) * t
      = Complex.exp (((-Complex.arg t : ℝ) : ℂ) * Complex.I) *
          (‖t‖ * Complex.exp ((Complex.arg t : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = ‖t‖ * Complex.exp (((-Complex.arg t : ℝ) : ℂ) * Complex.I +
          (Complex.arg t : ℂ) * Complex.I) := by
        rw [Complex.exp_add]
        ring
    _ = ‖t‖ := by
        rw [Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

theorem norm_trace_mul_le_of_nonneg {P Z : Matrix ι ι ℂ} (hP : 0 ≤ P) (hZ : IsContraction Z) :
    ‖trace (P * Z)‖ ≤ (trace P).re := by
  obtain ⟨u, hu, hut⟩ := exists_phase (trace (P * Z))
  have h := re_trace_mul_le_of_isContraction hP (hZ.smul hu)
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, hut] at h
  simpa using h

theorem norm_trace_mul_le {K D Z : Matrix ι ι ℂ} (h₁ : -K ≤ D) (h₂ : D ≤ K) (hZ : IsContraction Z) :
    ‖trace (D * Z)‖ ≤ (trace K).re := by
  have hp : 0 ≤ K + D := by
    have h := sub_nonneg.mpr h₁
    rwa [sub_neg_eq_add, add_comm] at h
  have hm : 0 ≤ K - D := sub_nonneg.mpr h₂
  have a := norm_trace_mul_le_of_nonneg hp hZ
  have b := norm_trace_mul_le_of_nonneg hm hZ
  have e : (2 : ℂ) * trace (D * Z) = trace ((K + D) * Z) - trace ((K - D) * Z) := by
    rw [Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub]
    ring
  have e2 : (trace (K + D)).re + (trace (K - D)).re = 2 * (trace K).re := by
    rw [trace_add, trace_sub, Complex.add_re, Complex.sub_re]
    ring
  have hn : ‖(2 : ℂ) * trace (D * Z)‖ = 2 * ‖trace (D * Z)‖ := by
    rw [norm_mul, Complex.norm_two]
  have := norm_sub_le (trace ((K + D) * Z)) (trace ((K - D) * Z))
  rw [← e, hn] at this
  linarith

theorem trace_sq_add_le (Y₁ Y₂ : Matrix ι ι ℂ) :
    (trace ((Y₁ + Y₂)ᴴ * (Y₁ + Y₂))).re ≤
      2 * (trace (Y₁ᴴ * Y₁)).re + 2 * (trace (Y₂ᴴ * Y₂)).re := by
  have h := trace_re_nonneg (conjTranspose_mul_self_nonneg (Y₁ - Y₂))
  have e : (Y₁ + Y₂)ᴴ * (Y₁ + Y₂) + (Y₁ - Y₂)ᴴ * (Y₁ - Y₂) =
      Y₁ᴴ * Y₁ + Y₁ᴴ * Y₁ + (Y₂ᴴ * Y₂ + Y₂ᴴ * Y₂) := by
    rw [conjTranspose_add, conjTranspose_sub]
    noncomm_ring
  have h2 := congrArg (fun X => (trace X).re) e
  simp only [trace_add, Complex.add_re] at h2
  linarith

omit [DecidableEq ι] in
theorem re_trace_conjTranspose_mul_comm (Y₁ Y₂ : Matrix ι ι ℂ) :
    (trace (Y₂ᴴ * Y₁)).re = (trace (Y₁ᴴ * Y₂)).re := by
  have e : Y₂ᴴ * Y₁ = (Y₁ᴴ * Y₂)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, trace_conjTranspose]
  exact Complex.conj_re _

omit [DecidableEq ι] in
theorem trace_sq_avg_le {α : Type*} [Fintype α] (Y : α → Matrix ι ι ℂ) :
    (trace ((∑ a, Y a)ᴴ * (∑ a, Y a))).re ≤
      Fintype.card α * ∑ a, (trace ((Y a)ᴴ * Y a)).re := by
  have key : ∀ a b, (trace ((Y a - Y b)ᴴ * (Y a - Y b))).re =
      (trace ((Y a)ᴴ * Y a)).re + (trace ((Y b)ᴴ * Y b)).re - 2 * (trace ((Y a)ᴴ * Y b)).re := by
    intro a b
    have h1 := re_trace_conjTranspose_mul_comm (Y a) (Y b)
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
    linarith
  have hsum : (trace ((∑ a, Y a)ᴴ * (∑ a, Y a))).re = ∑ a, ∑ b, (trace ((Y a)ᴴ * Y b)).re := by
    simp only [conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, trace_sum, Complex.re_sum]
    exact Finset.sum_comm
  have hnn : 0 ≤ ∑ a, ∑ b, (trace ((Y a - Y b)ᴴ * (Y a - Y b))).re :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      trace_re_nonneg (conjTranspose_mul_self_nonneg _)
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hnn
  rw [hsum]
  linarith

theorem trace_re_sq_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ((trace H).re) ^ 2 ≤ Fintype.card ι * (trace (H * H)).re := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have e : H * H = cfc (fun t : ℝ => t * t) H := by
    rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) H, cfc_id' ℝ H]
  rw [e, re_trace_cfc hH, re_trace_eq_sum hH]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := hH.eigenvalues)
  simpa [sq] using this

theorem hs_nonneg (X : Mat n) : 0 ≤ hs X := by
  unfold hs ntr
  exact div_nonneg (trace_re_nonneg (conjTranspose_mul_self_nonneg X)) (Nat.cast_nonneg n)

end

end B0033
