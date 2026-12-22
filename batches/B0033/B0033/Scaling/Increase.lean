module

public import B0033.Scaling.Basic

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {m n : ℕ}

theorem gS_conj (X w u v : Mat n) (h : u * v = 1) :
    gS (w * X * v) = vᴴ * (uᴴ * u + Xᴴ * (wᴴ * w) * X) * v := by
  have e1 : vᴴ * (uᴴ * u) * v = 1 := by
    calc vᴴ * (uᴴ * u) * v = (u * v)ᴴ * (u * v) := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, conjTranspose_one, Matrix.mul_one]
  unfold gS
  rw [Matrix.mul_add, Matrix.add_mul, e1]
  congr 1
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem det_conj (Z v : Mat n) : det (vᴴ * Z * v) = (Complex.normSq (det v) : ℂ) * det Z := by
  rw [det_mul, det_mul, det_conjTranspose, ← star_mul_self_eq_normSq]
  ring

theorem det_inv_of_mul_eq_one {u v : Mat n} (h : u * v = 1) : det v = (det u)⁻¹ := by
  have h' : det u * det v = 1 := by rw [← det_mul, h, det_one]
  exact eq_inv_of_mul_eq_one_right h'

theorem normSq_det_eq (u : Mat n) : Complex.normSq (det u) = (det (uᴴ * u)).re := by
  rw [det_mul, det_conjTranspose, star_mul_self_eq_normSq, Complex.ofReal_re]

theorem re_natCast_mul (k : ℕ) (z : ℂ) : ((k : ℂ) * z).re = k * z.re := by
  simp [Complex.mul_re]

theorem log_ratio_le (X H₁ H₂ : Mat n) (h₁ : H₁.PosDef) (h₂ : 0 ≤ H₂) :
    Real.log (det (H₁ + Xᴴ * H₂ * X)).re - Real.log (det (gS X)).re ≤
      (trace (gA X * H₁)).re + (trace (gC X * H₂)).re - n := by
  have hZ : (H₁ + Xᴴ * H₂ * X).PosDef :=
    h₁.add_posSemidef (conjTranspose_conj_nonneg h₂ X).posSemidef
  have h := log_det_ratio_le (gS_posDef X) hZ
  have e2 : trace ((gS X)⁻¹ * (Xᴴ * H₂ * X)) = trace (gC X * H₂) := by
    rw [show (gS X)⁻¹ * (Xᴴ * H₂ * X) = (gS X)⁻¹ * Xᴴ * H₂ * X by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    unfold gC gA
    simp only [Matrix.mul_assoc]
  have e : trace ((gS X)⁻¹ * (H₁ + Xᴴ * H₂ * X)) = trace (gA X * H₁) + trace (gC X * H₂) := by
    rw [Matrix.mul_add, trace_add, e2]
    rfl
  rw [e, Complex.add_re, Fintype.card_fin] at h
  exact h

def gram (g : GL (Fin n) ℂ) : Mat n := (g : Mat n)ᴴ * (g : Mat n)

theorem logDetTerm_act_sub_ge (F G : Mat n) (hGF : IsUnit (G - F)) (g₁ g₂ : GL (Fin n) ℂ) :
    Real.log (Complex.normSq (det (g₁ : Mat n))) + Real.log (Complex.normSq (det (g₂ : Mat n))) +
        2 * n - ((trace (gA F * gram g₁)).re + (trace (gC F * gram g₂)).re +
          (trace (gA G * gram g₁)).re + (trace (gC G * gram g₂)).re) ≤
      logDetTerm ((g₂ : Mat n) * F * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n))
        ((g₂ : Mat n) * G * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)) - logDetTerm F G := by
  unfold gram
  set u : Mat n := (g₁ : Mat n)
  set v : Mat n := ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)
  set w : Mat n := (g₂ : Mat n)
  have huv : u * v = 1 := Units.mul_inv g₁
  have pu : 0 < Complex.normSq (det u) :=
    Complex.normSq_pos.mpr (det_ne_zero_of_isUnit g₁.isUnit)
  have pw : 0 < Complex.normSq (det w) :=
    Complex.normSq_pos.mpr (det_ne_zero_of_isUnit g₂.isUnit)
  have pd : 0 < Complex.normSq (det (G - F)) :=
    Complex.normSq_pos.mpr (det_ne_zero_of_isUnit hGF)
  have hH₁ : (uᴴ * u).PosDef :=
    PosDef.conjTranspose_mul_self u (mulVec_injective_of_isUnit g₁.isUnit)
  have hH₂ : 0 ≤ wᴴ * w := conjTranspose_mul_self_nonneg w
  have lF := log_ratio_le F _ _ hH₁ hH₂
  have lG := log_ratio_le G _ _ hH₁ hH₂
  have hZF : 0 < (det (uᴴ * u + Fᴴ * (wᴴ * w) * F)).re :=
    det_re_pos (hH₁.add_posSemidef (conjTranspose_conj_nonneg hH₂ F).posSemidef)
  have hZG : 0 < (det (uᴴ * u + Gᴴ * (wᴴ * w) * G)).re :=
    det_re_pos (hH₁.add_posSemidef (conjTranspose_conj_nonneg hH₂ G).posSemidef)
  have eF : (det (gS (w * F * v))).re =
      (Complex.normSq (det u))⁻¹ * (det (uᴴ * u + Fᴴ * (wᴴ * w) * F)).re := by
    rw [gS_conj F w u v huv, det_conj, det_inv_of_mul_eq_one huv, Complex.normSq_inv,
      Complex.re_ofReal_mul]
  have eG : (det (gS (w * G * v))).re =
      (Complex.normSq (det u))⁻¹ * (det (uᴴ * u + Gᴴ * (wᴴ * w) * G)).re := by
    rw [gS_conj G w u v huv, det_conj, det_inv_of_mul_eq_one huv, Complex.normSq_inv,
      Complex.re_ofReal_mul]
  have eD : Complex.normSq (det (w * G * v - w * F * v)) =
      Complex.normSq (det w) * Complex.normSq (det (G - F)) * (Complex.normSq (det u))⁻¹ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, det_mul, det_mul, Complex.normSq_mul,
      Complex.normSq_mul, det_inv_of_mul_eq_one huv, Complex.normSq_inv]
  have lD : Real.log (Complex.normSq (det w) * Complex.normSq (det (G - F)) *
      (Complex.normSq (det u))⁻¹) = Real.log (Complex.normSq (det w)) +
        Real.log (Complex.normSq (det (G - F))) - Real.log (Complex.normSq (det u)) := by
    rw [Real.log_mul (mul_pos pw pd).ne' (inv_pos.mpr pu).ne', Real.log_mul pw.ne' pd.ne',
      Real.log_inv]
    ring
  have lSF : Real.log ((Complex.normSq (det u))⁻¹ * (det (uᴴ * u + Fᴴ * (wᴴ * w) * F)).re) =
      -Real.log (Complex.normSq (det u)) + Real.log (det (uᴴ * u + Fᴴ * (wᴴ * w) * F)).re := by
    rw [Real.log_mul (inv_pos.mpr pu).ne' hZF.ne', Real.log_inv]
  have lSG : Real.log ((Complex.normSq (det u))⁻¹ * (det (uᴴ * u + Gᴴ * (wᴴ * w) * G)).re) =
      -Real.log (Complex.normSq (det u)) + Real.log (det (uᴴ * u + Gᴴ * (wᴴ * w) * G)).re := by
    rw [Real.log_mul (inv_pos.mpr pu).ne' hZG.ne', Real.log_inv]
  unfold logDetTerm
  rw [eD, eF, eG, lD, lSF, lSG]
  linarith

theorem MatrixPairs.logDetSum_act_sub_ge (P : MatrixPairs m n) (hm : 0 < m) (g₁ g₂ : GL (Fin n) ℂ) :
    m * (Real.log (Complex.normSq (det (g₁ : Mat n))) +
        Real.log (Complex.normSq (det (g₂ : Mat n)))) + 2 * m * n -
      m * ((trace (P.meanA * gram g₁)).re + (trace (P.meanC * gram g₂)).re) ≤
      (P.act g₁ g₂).logDetSum - P.logDetSum := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set H₁ := gram g₁
  set H₂ := gram g₂
  have hMh : (m : ℂ) • P.meanA = ∑ i, (gA (P.F i) + gA (P.G i)) := by
    unfold MatrixPairs.meanA
    rw [smul_smul, mul_inv_cancel₀ hm', one_smul]
  have hMv : (m : ℂ) • P.meanC = ∑ i, (gC (P.F i) + gC (P.G i)) := by
    unfold MatrixPairs.meanC
    rw [smul_smul, mul_inv_cancel₀ hm', one_smul]
  have tA : (m : ℝ) * (trace (P.meanA * H₁)).re =
      ∑ i, ((trace (gA (P.F i) * H₁)).re + (trace (gA (P.G i) * H₁)).re) := by
    rw [← re_natCast_mul, ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, hMh, Finset.sum_mul,
      trace_sum, Complex.re_sum]
    simp only [Matrix.add_mul, trace_add, Complex.add_re]
  have tC : (m : ℝ) * (trace (P.meanC * H₂)).re =
      ∑ i, ((trace (gC (P.F i) * H₂)).re + (trace (gC (P.G i) * H₂)).re) := by
    rw [← re_natCast_mul, ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, hMv, Finset.sum_mul,
      trace_sum, Complex.re_sum]
    simp only [Matrix.add_mul, trace_add, Complex.add_re]
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    logDetTerm_act_sub_ge (P.F i) (P.G i) (P.unit i) g₁ g₂
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_sub_distrib] at hle
  have hs : ∑ i, ((trace (gA (P.F i) * H₁)).re + (trace (gC (P.F i) * H₂)).re +
      (trace (gA (P.G i) * H₁)).re + (trace (gC (P.G i) * H₂)).re) =
      ∑ i, ((trace (gA (P.F i) * H₁)).re + (trace (gA (P.G i) * H₁)).re) +
        ∑ i, ((trace (gC (P.F i) * H₂)).re + (trace (gC (P.G i) * H₂)).re) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold MatrixPairs.logDetSum
  simp only [MatrixPairs.act]
  rw [hs, ← tA, ← tC] at hle
  linarith

theorem exists_inv_sqrt {M : Mat n} (hM : M.PosDef) : ∃ R : Mat n, IsUnit R ∧ Rᴴ * R = M⁻¹ := by
  have hMi : M⁻¹.PosDef := hM.inv
  refine ⟨CFC.sqrt M⁻¹, (CFC.isUnit_sqrt_iff M⁻¹ hMi.posSemidef.nonneg).mpr hMi.isUnit, ?_⟩
  rw [(isHermitian_of_nonneg (CFC.sqrt_nonneg M⁻¹)).eq]
  exact CFC.sqrt_mul_sqrt_self _ hMi.posSemidef.nonneg

theorem det_inv_re {M : Mat n} (hM : M.PosDef) : (det M⁻¹).re = ((det M).re)⁻¹ := by
  have e := det_eq_ofReal hM.isHermitian
  rw [det_inv_mul hM]
  conv_lhs => rw [e]
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

theorem log_normSq_det_eq {M R : Mat n} (hM : M.PosDef) (hR : Rᴴ * R = M⁻¹) :
    Real.log (Complex.normSq (det R)) = -Real.log (det M).re := by
  rw [normSq_det_eq, hR, det_inv_re hM, Real.log_inv]

theorem re_trace_mul_inv {M : Mat n} (hM : M.PosDef) : (trace (M * M⁻¹)).re = n := by
  rw [mul_nonsing_inv M ((isUnit_iff_isUnit_det _).mp hM.isUnit), trace_one, Fintype.card_fin]
  simp

theorem re_trace_sub_one_sq {M : Mat n} (hM : M.IsHermitian) :
    (trace ((M - 1) * (M - 1))).re = ∑ i, (hM.eigenvalues i - 1) ^ 2 := by
  have hsa : IsSelfAdjoint M := hM.isSelfAdjoint
  have e : (M - 1) * (M - 1) = cfc (fun t : ℝ => (t - 1) * (t - 1)) M := by
    rw [cfc_mul (fun t : ℝ => t - 1) (fun t : ℝ => t - 1) M (continuousOn_spectrum _ _)
        (continuousOn_spectrum _ _),
      cfc_sub (fun t : ℝ => t) (fun _ : ℝ => (1 : ℝ)) M (continuousOn_spectrum _ _)
        (continuousOn_spectrum _ _),
      cfc_id' ℝ M, cfc_const_one ℝ M]
  rw [e, re_trace_cfc hM]
  simp only [sq]

theorem log_det_eq_sum {M : Mat n} (hM : M.PosDef) :
    Real.log (det M).re = ∑ i, Real.log (hM.isHermitian.eigenvalues i) := by
  rw [det_eq_prod_eig hM.isHermitian, Complex.ofReal_re,
    Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]

theorem eig_le_two {M : Mat n} (hM : M.IsHermitian) (h : M ≤ 2) (i : Fin n) :
    hM.eigenvalues i ≤ 2 :=
  spectrum_le_of_le hM (by rw [map_ofNat]; exact h) _ (hM.eigenvalues_mem_spectrum_real i)

theorem sum_sq_le_neg_log {Mh Mv : Mat n} (hMh : Mh.PosDef) (hMv : Mv.PosDef) (h₁ : Mh ≤ 2)
    (h₂ : Mv ≤ 2) (htr : trace Mh + trace Mv = 2 * n) :
    1 / 6 * ((trace ((Mh - 1) * (Mh - 1))).re + (trace ((Mv - 1) * (Mv - 1))).re) ≤
      -(Real.log (det Mh).re + Real.log (det Mv).re) := by
  have key := sum_neg_log_ge
    (Sum.elim hMh.isHermitian.eigenvalues hMv.isHermitian.eigenvalues) ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at key
    rw [re_trace_sub_one_sq hMh.isHermitian, re_trace_sub_one_sq hMv.isHermitian,
      log_det_eq_sum hMh, log_det_eq_sum hMv]
    linarith
  · rintro (i | i)
    · exact hMh.eigenvalues_pos i
    · exact hMv.eigenvalues_pos i
  · rintro (i | i)
    · exact eig_le_two hMh.isHermitian h₁ i
    · exact eig_le_two hMv.isHermitian h₂ i
  · rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← re_trace_eq_sum hMh.isHermitian, ← re_trace_eq_sum hMv.isHermitian, ← Complex.add_re,
      htr, two_mul, Complex.add_re, Complex.natCast_re]
    push_cast
    ring

theorem MatrixPairs.exists_act_logDetSum_sub_ge (P : MatrixPairs m n) (hm : 0 < m) :
    ∃ h₁ h₂ : GL (Fin n) ℂ,
      m / 6 * ((trace ((P.meanA - 1) * (P.meanA - 1))).re +
        (trace ((P.meanC - 1) * (P.meanC - 1))).re) ≤ (P.act h₁ h₂).logDetSum - P.logDetSum := by
  have hMh := P.meanA_posDef hm
  have hMv := P.meanC_posDef hm
  obtain ⟨R₁, hR₁u, hR₁⟩ := exists_inv_sqrt hMh
  obtain ⟨R₂, hR₂u, hR₂⟩ := exists_inv_sqrt hMv
  refine ⟨hR₁u.unit, hR₂u.unit, ?_⟩
  have h := P.logDetSum_act_sub_ge hm hR₁u.unit hR₂u.unit
  simp only [gram, IsUnit.unit_spec] at h
  rw [hR₁, hR₂, log_normSq_det_eq hMh hR₁, log_normSq_det_eq hMv hR₂, re_trace_mul_inv hMh,
    re_trace_mul_inv hMv] at h
  have key := sum_sq_le_neg_log hMh hMv (P.meanA_le_two hm) (P.meanC_le_two hm)
    (P.trace_meanA_add_meanC hm)
  have hk := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) m)
  have e : (m : ℝ) / 6 *
      ((trace ((P.meanA - 1) * (P.meanA - 1))).re + (trace ((P.meanC - 1) * (P.meanC - 1))).re) =
      m * (1 / 6 * ((trace ((P.meanA - 1) * (P.meanA - 1))).re +
        (trace ((P.meanC - 1) * (P.meanC - 1))).re)) := by ring
  rw [e]
  linarith

end

end B0033
