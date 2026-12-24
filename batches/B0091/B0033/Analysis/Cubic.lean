module

public import B0033.Analysis.Order

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def g0 (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (4 : ℂ)⁻¹ • ((9 : ℂ) • (X * X * X) - (6 : ℂ) • (X * X) + X)

def f0 (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (4 : ℂ)⁻¹ • (((3 : ℂ) • X - 1) * ((3 : ℂ) • X - 1))

omit [Fintype ι] [DecidableEq ι] in
theorem smul_nonneg_complex {A : Matrix ι ι ℂ} (hA : 0 ≤ A) {c : ℂ} (hc : 0 ≤ c) :
    0 ≤ c • A :=
  ((nonneg_iff_posSemidef.mp hA).smul hc).nonneg

theorem real_nonneg_complex {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ≤ (c : ℂ) :=
  Complex.zero_le_real.mpr hc

theorem ofNat_nonneg_complex (k : ℕ) [k.AtLeastTwo] : (0 : ℂ) ≤ (OfNat.ofNat k : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simp, by simp⟩

omit [Fintype ι] in
theorem one_nonneg_matrix : (0 : Matrix ι ι ℂ) ≤ 1 := PosSemidef.one.nonneg

theorem four_inv_nonneg : (0 : ℂ) ≤ (4 : ℂ)⁻¹ := by
  have e : (4 : ℂ)⁻¹ = (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  rw [e]
  exact real_nonneg_complex (by norm_num)

omit [DecidableEq ι] in
theorem trace_g0 (X : Matrix ι ι ℂ) :
    trace (g0 X) = (4 : ℂ)⁻¹ * (9 * trace (X * (X * X)) - 6 * trace (X * X) + trace X) := by
  simp only [g0, trace_smul, trace_sub, trace_add, smul_eq_mul, Matrix.mul_assoc]

theorem g0_eq (X : Matrix ι ι ℂ) :
    g0 X = (4 : ℂ)⁻¹ • (((3 : ℂ) • X - 1) * X * ((3 : ℂ) • X - 1)) := by
  unfold g0
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  module

theorem g0_nonneg {X : Matrix ι ι ℂ} (h : 0 ≤ X) : 0 ≤ g0 X := by
  have hX := isHermitian_of_nonneg h
  have hC : ((3 : ℂ) • X - 1).IsHermitian := (hX.smul (IsSelfAdjoint.ofNat 3)).sub isHermitian_one
  rw [g0_eq]
  exact smul_nonneg_complex (conj_nonneg h hC) four_inv_nonneg

theorem trace_g0_diff (X Y : Matrix ι ι ℂ) :
    (16 : ℂ) * (trace (g0 X) - trace (g0 Y)) =
      trace ((X - Y) * ((27 : ℂ) • ((X + Y) * (X + Y)) + (9 : ℂ) • ((X - Y) * (X - Y)) -
        (24 : ℂ) • (X + Y) + (4 : ℂ) • 1)) := by
  have h1 : trace (X * (Y * X)) = trace (X * (X * Y)) := by
    rw [trace_mul_comm X (Y * X), Matrix.mul_assoc, trace_mul_comm Y (X * X), Matrix.mul_assoc]
  have h2 : trace (Y * (X * X)) = trace (X * (X * Y)) := by
    rw [trace_mul_comm Y (X * X), Matrix.mul_assoc]
  have h3 : trace (Y * (X * Y)) = trace (X * (Y * Y)) := by
    rw [trace_mul_comm Y (X * Y), Matrix.mul_assoc]
  have h4 : trace (Y * (Y * X)) = trace (X * (Y * Y)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm (Y * Y) X]
  have h5 : trace (Y * X) = trace (X * Y) := trace_mul_comm Y X
  rw [trace_g0, trace_g0]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, trace_add, trace_sub,
    trace_smul, smul_eq_mul, h1, h2, h3, h4, h5]
  ring

theorem trace_g0_sub_le {X Y K : Matrix ι ι ℂ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) (h₁ : -K ≤ X - Y) (h₂ : X - Y ≤ K) :
    |(trace (g0 X)).re - (trace (g0 Y)).re| ≤ 73 / 16 * (trace K).re := by
  have hX := isHermitian_of_nonneg hX0
  have hY := isHermitian_of_nonneg hY0
  have hDh : (X - Y).IsHermitian := hX.sub hY
  have hSh : (X + Y).IsHermitian := hX.add hY
  have hS0 : 0 ≤ X + Y := add_nonneg hX0 hY0
  have hR0 : 0 ≤ (2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y) := by
    have e : (2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y) = (1 - X) + (1 - Y) := by module
    rw [e]
    exact add_nonneg (sub_nonneg.mpr hX1) (sub_nonneg.mpr hY1)
  have hRh : ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.ofNat 2)).sub hSh
  have hD1 : X - Y ≤ 1 := by
    rw [← sub_nonneg]
    have e : (1 : Matrix ι ι ℂ) - (X - Y) = (1 - X) + Y := by abel
    rw [e]
    exact add_nonneg (sub_nonneg.mpr hX1) hY0
  have hD2 : -1 ≤ X - Y := by
    rw [← sub_nonneg]
    have e : X - Y - -1 = X + (1 - Y) := by abel
    rw [e]
    exact add_nonneg hX0 (sub_nonneg.mpr hY1)
  have hDD : (X - Y) * (X - Y) ≤ 1 := mul_self_le_one hDh hD2 hD1
  have hDD0 : 0 ≤ (X - Y) * (X - Y) := by
    have h := conjTranspose_mul_self_nonneg (X - Y)
    rwa [hDh.eq] at h
  have hSR : 0 ≤ (X + Y) * ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) := by
    have a := conj_nonneg hS0 hRh
    have b := conj_nonneg hR0 hSh
    have e : (X + Y) * ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) =
        ((1 / 2 : ℝ) : ℂ) • (((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) * (X + Y) *
          ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) +
          (X + Y) * ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) * (X + Y)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      push_cast
      module
    rw [e]
    exact smul_nonneg_complex (add_nonneg a b) (real_nonneg_complex (by norm_num))
  set W := (27 : ℂ) • ((X + Y) * (X + Y)) + (9 : ℂ) • ((X - Y) * (X - Y)) -
    (24 : ℂ) • (X + Y) + (4 : ℂ) • (1 : Matrix ι ι ℂ) with hW
  have hU : 0 ≤ (73 : ℂ) • (1 : Matrix ι ι ℂ) - W := by
    have e : (73 : ℂ) • (1 : Matrix ι ι ℂ) - W =
        (9 : ℂ) • (1 - (X - Y) * (X - Y)) +
          (27 : ℂ) • ((X + Y) * ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y))) +
          (30 : ℂ) • ((2 : ℂ) • (1 : Matrix ι ι ℂ) - (X + Y)) := by
      rw [hW]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      module
    rw [e]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact smul_nonneg_complex (sub_nonneg.mpr hDD) (ofNat_nonneg_complex 9)
    · exact smul_nonneg_complex hSR (ofNat_nonneg_complex 27)
    · exact smul_nonneg_complex hR0 (ofNat_nonneg_complex 30)
  have hL : 0 ≤ (3 : ℂ) • W + (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hTh : ((9 : ℂ) • (X + Y) - (4 : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
      (hSh.smul (IsSelfAdjoint.ofNat 9)).sub (isHermitian_one.smul (IsSelfAdjoint.ofNat 4))
    have e : (3 : ℂ) • W + (4 : ℂ) • (1 : Matrix ι ι ℂ) =
        ((9 : ℂ) • (X + Y) - (4 : ℂ) • (1 : Matrix ι ι ℂ))ᴴ *
          ((9 : ℂ) • (X + Y) - (4 : ℂ) • (1 : Matrix ι ι ℂ)) +
          (27 : ℂ) • ((X - Y) * (X - Y)) := by
      rw [hTh.eq, hW]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [e]
    exact add_nonneg (conjTranspose_mul_self_nonneg _)
      (smul_nonneg_complex hDD0 (ofNat_nonneg_complex 27))
  have hWh : W.IsHermitian := by
    have h1 : ((X + Y) * (X + Y)).IsHermitian := by
      have h := isHermitian_conjTranspose_mul_self (X + Y)
      rwa [hSh.eq] at h
    have h2 : ((X - Y) * (X - Y)).IsHermitian := by
      have h := isHermitian_conjTranspose_mul_self (X - Y)
      rwa [hDh.eq] at h
    rw [hW]
    exact (((h1.smul (IsSelfAdjoint.ofNat 27)).add (h2.smul (IsSelfAdjoint.ofNat 9))).sub
      (hSh.smul (IsSelfAdjoint.ofNat 24))).add (isHermitian_one.smul (IsSelfAdjoint.ofNat 4))
  set Z := ((1 / 73 : ℝ) : ℂ) • W with hZ
  have hZh : Z.IsHermitian := hWh.smul (Complex.conj_ofReal _)
  have hZ1 : Z ≤ 1 := by
    rw [← sub_nonneg]
    have e : (1 : Matrix ι ι ℂ) - Z = ((1 / 73 : ℝ) : ℂ) • ((73 : ℂ) • (1 : Matrix ι ι ℂ) - W) := by
      rw [hZ]
      push_cast
      module
    rw [e]
    exact smul_nonneg_complex hU (real_nonneg_complex (by norm_num))
  have hZ2 : -1 ≤ Z := by
    rw [← sub_nonneg]
    have e : Z - -1 = ((1 / 219 : ℝ) : ℂ) •
        ((3 : ℂ) • W + (4 : ℂ) • (1 : Matrix ι ι ℂ) + (215 : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [hZ]
      push_cast
      module
    rw [e]
    exact smul_nonneg_complex (add_nonneg hL (smul_nonneg_complex one_nonneg_matrix
      (ofNat_nonneg_complex 215))) (real_nonneg_complex (by norm_num))
  have hC : IsContraction Z := by
    unfold IsContraction
    rw [hZh.eq]
    exact mul_self_le_one hZh hZ2 hZ1
  have hM := norm_trace_mul_le h₁ h₂ hC
  have hid := trace_g0_diff X Y
  rw [← hW] at hid
  have hdz : trace ((X - Y) * W) = 73 * trace ((X - Y) * Z) := by
    rw [hZ, Matrix.mul_smul, trace_smul, smul_eq_mul]
    push_cast
    ring
  have hre := congrArg Complex.re hid
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.sub_re] at hre
  have hn : ‖trace ((X - Y) * W)‖ = 73 * ‖trace ((X - Y) * Z)‖ := by
    rw [hdz, norm_mul]
    simp
  have hb := Complex.abs_re_le_norm (trace ((X - Y) * W))
  have e : (trace (g0 X)).re - (trace (g0 Y)).re = (trace ((X - Y) * W)).re / 16 := by
    linarith
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith

theorem trace_odd_zero {J W : Matrix ι ι ℂ} (hJ : J * J = 1) (h : J * W * J = -W) :
    trace W = 0 := by
  have h1 : trace (J * W * J) = trace W := by
    rw [trace_mul_cycle, hJ, Matrix.one_mul]
  rw [h, trace_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

theorem trace_g0_offdiag_le {J Xd Xo : Matrix ι ι ℂ} (hJ : J * J = 1)
    (hd : J * Xd * J = Xd) (ho : J * Xo * J = -Xo) (hoh : Xo.IsHermitian) (hd1 : Xd ≤ 1) :
    (trace (g0 (Xd + Xo))).re - (trace (g0 Xd)).re ≤ 21 / 4 * (trace (Xo * Xo)).re := by
  have hJ' : ∀ M : Matrix ι ι ℂ, J * (J * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hc : ∀ A B : Matrix ι ι ℂ, J * (A * B) * J = (J * A * J) * (J * B * J) := fun A B => by
    simp only [Matrix.mul_assoc, hJ']
  have z1 : trace Xo = 0 := trace_odd_zero hJ ho
  have z2 : trace (Xd * (Xd * Xo)) = 0 := trace_odd_zero hJ (by
    simp only [hc, hd, ho, Matrix.mul_neg])
  have z3 : trace (Xd * (Xo * Xd)) = 0 := trace_odd_zero hJ (by
    simp only [hc, hd, ho, Matrix.neg_mul, Matrix.mul_neg])
  have z4 : trace (Xo * (Xd * Xd)) = 0 := trace_odd_zero hJ (by
    simp only [hc, hd, ho, Matrix.neg_mul])
  have z5 : trace (Xo * (Xo * Xo)) = 0 := trace_odd_zero hJ (by
    simp only [hc, ho, Matrix.neg_mul, Matrix.mul_neg, neg_neg])
  have z6 : trace (Xd * Xo) = 0 := trace_odd_zero hJ (by
    simp only [hc, hd, ho, Matrix.mul_neg])
  have z7 : trace (Xo * Xd) = 0 := trace_odd_zero hJ (by
    simp only [hc, hd, ho, Matrix.neg_mul])
  have c1 : trace (Xd * (Xo * Xo)) = trace (Xo * (Xd * Xo)) := by
    rw [trace_mul_comm Xd (Xo * Xo), Matrix.mul_assoc, trace_mul_comm Xo (Xo * Xd),
      Matrix.mul_assoc]
  have c2 : trace (Xo * (Xo * Xd)) = trace (Xo * (Xd * Xo)) := by
    rw [trace_mul_comm Xo (Xo * Xd), Matrix.mul_assoc]
  have hdiff : (4 : ℂ) * (trace (g0 (Xd + Xo)) - trace (g0 Xd)) =
      27 * trace (Xo * (Xd * Xo)) - 6 * trace (Xo * Xo) := by
    rw [trace_g0, trace_g0]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add, z1, z2, z3, z4, z5,
      z6, z7, c1, c2]
    ring
  have hb : (trace (Xo * (Xd * Xo))).re ≤ (trace (Xo * Xo)).re := by
    have h := trace_re_nonneg (conj_nonneg (sub_nonneg.mpr hd1) hoh)
    have e : Xo * (1 - Xd) * Xo = Xo * Xo - Xo * (Xd * Xo) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e, trace_sub, Complex.sub_re] at h
    linarith
  have hre := congrArg Complex.re hdiff
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.sub_re] at hre
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_mul_conjTranspose_pow (Y : Matrix ι κ ℂ) :
    trace (Y * Yᴴ) = trace (Yᴴ * Y) ∧
      trace (Y * Yᴴ * (Y * Yᴴ)) = trace (Yᴴ * Y * (Yᴴ * Y)) ∧
      trace (Y * Yᴴ * (Y * Yᴴ * (Y * Yᴴ))) = trace (Yᴴ * Y * (Yᴴ * Y * (Yᴴ * Y))) := by
  refine ⟨trace_mul_comm _ _, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm Y]
    simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_g0_mul_conjTranspose (Y : Matrix ι κ ℂ) :
    trace (g0 (Y * Yᴴ)) = trace (g0 (Yᴴ * Y)) := by
  obtain ⟨e1, e2, e3⟩ := trace_mul_conjTranspose_pow Y
  rw [trace_g0, trace_g0, e1, e2, e3]

omit [DecidableEq ι] in
theorem trace_g0_proj_sub {E : Matrix ι ι ℂ} {Z : Matrix ι κ ℂ} (hE : IsStarProjection E)
    (hEZ : E * Z = Z) :
    trace (g0 (E - Z * Zᴴ)) = trace E - Fintype.card κ + trace (g0 (1 - Zᴴ * Z)) := by
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hEh : Eᴴ = E := by
    rw [← star_eq_conjTranspose]
    exact hE.isSelfAdjoint.star_eq
  obtain ⟨t1, t2, t3⟩ := trace_mul_conjTranspose_pow Z
  have hZE : Zᴴ * E = Zᴴ := by
    have h := congrArg conjTranspose hEZ
    rwa [conjTranspose_mul, hEh] at h
  set P := Z * Zᴴ with hP
  set Q := Zᴴ * Z with hQ
  have hEP : E * P = P := by rw [hP, ← Matrix.mul_assoc, hEZ]
  have hPE : P * E = P := by rw [hP, Matrix.mul_assoc, hZE]
  have hEPP : E * (P * P) = P * P := by rw [← Matrix.mul_assoc, hEP]
  have s2 : (E - P) * (E - P) = E - (2 : ℂ) • P + P * P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hEE, hEP, hPE]
    module
  have s3 : (E - P) * ((E - P) * (E - P)) = E - (3 : ℂ) • P + (3 : ℂ) • (P * P) - P * (P * P) := by
    rw [s2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_smul, hEE, hEP, hPE, hEPP]
    module
  have u2 : (1 - Q) * (1 - Q) = 1 - (2 : ℂ) • Q + Q * Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    module
  have u3 : (1 - Q) * ((1 - Q) * (1 - Q)) = 1 - (3 : ℂ) • Q + (3 : ℂ) • (Q * Q) - Q * (Q * Q) := by
    rw [u2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  rw [trace_g0, trace_g0, s3, s2, u3, u2]
  simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, trace_one, t1, t2, t3]
  ring

theorem g0_eq_f0_sub (M : Matrix ι ι ℂ) : g0 M = f0 M - (1 - M) * f0 M := by
  unfold g0 f0
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, smul_sub]
  module

theorem one_sub_mul_f0_nonneg {M : Matrix ι ι ℂ} (h0 : 0 ≤ M) (h1 : M ≤ 1) :
    0 ≤ (1 - M) * f0 M := by
  have hM := isHermitian_of_nonneg h0
  have hC : ((3 : ℂ) • M - 1).IsHermitian := (hM.smul (IsSelfAdjoint.ofNat 3)).sub isHermitian_one
  have e : (1 - M) * f0 M = (4 : ℂ)⁻¹ • (((3 : ℂ) • M - 1) * (1 - M) * ((3 : ℂ) • M - 1)) := by
    unfold f0
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, smul_sub]
    module
  rw [e]
  exact smul_nonneg_complex (conj_nonneg (sub_nonneg.mpr h1) hC) four_inv_nonneg

end

end B0033
