module

public import SelbergOrthogonality.GapTwo.StdTiltBound

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

theorem rd_one_le (A : Archimedean) (hd : 0 < A.degree) {n : ℕ} (hn : n ≠ 0) : 1 ≤ rd A n := by
  unfold rd
  exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)

def smTerm (a : Coeff) (A : Archimedean) (z s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun n => a n * Complex.exp (-(z * (rd A n : ℂ)))) s n

theorem smTw_eq_tsum (a : Coeff) (A : Archimedean) (z s : ℂ) : smTw a A z s = ∑' n, smTerm a A z s n := rfl

theorem smTerm_dom (a : Coeff) (A : Archimedean) (hd : 0 < A.degree) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s z : ℂ, ‖s‖ ≤ S → η ≤ z.re →
      ‖smTerm a A z s n‖ ≤ C * ‖LSeries.term a 2 n‖ * Real.exp (-z.re/2) := by
  obtain ⟨C,hC,hBd⟩ := poly_le_exp (c:=η/2) (B:=A.degree*(S+2)) (by positivity)
  refine ⟨C,hC,fun n s z hs hz => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [smTerm]
  have hnp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hrd := rd_one_le A hd hn
  have hrdp : 0 < rd A n := by linarith
  have hsre : -s.re ≤ S := by linarith [neg_abs_le s.re,abs_re_le_norm s]
  have hpow : (n:ℝ) ^ (-s.re + 2) ≤ (1+rd A n)^(A.degree*(S+2)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show -s.re+2≤S+2 by linarith)
    have he : (rd A n)^(A.degree*(S+2)) = (n:ℝ)^(S+2) := by
      unfold rd
      rw [← Real.rpow_mul hnp.le]
      congr 1
      field_simp
    exact h.trans (he ▸ Real.rpow_le_rpow hrdp.le (by linarith) (by positivity))
  have hExpo : (-(z*(rd A n:ℂ))).re = -z.re*rd A n := by simp
  unfold smTerm
  rw [LSeries.term_of_ne_zero hn,norm_div,norm_mul,Complex.norm_exp,hExpo,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  norm_num [Complex.add_re]
  have hE : Real.exp (-z.re * rd A n) ≤ Real.exp (-(η/2*rd A n)) * Real.exp (-z.re/2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hz hrdp.le,mul_le_mul_of_nonneg_left hrd (show 0≤z.re by linarith)]
  have hB := hpow.trans (hBd (rd A n) hrdp.le)
  have hF : (n:ℝ)^(-s.re+2)*Real.exp (-z.re*rd A n) ≤ C*Real.exp (-z.re/2) := by
    calc _ ≤ (C*Real.exp (η/2*rd A n))*(Real.exp (-(η/2*rd A n))*Real.exp (-z.re/2)) :=
        mul_le_mul hB hE (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc C,← mul_assoc (Real.exp _),← Real.exp_add]; simp
  calc _ = ‖a n‖ / (n:ℝ)^2 * ((n:ℝ)^(-s.re+2)*Real.exp (-z.re*rd A n)) := by
        rw [Real.rpow_add hnp,Real.rpow_neg hnp.le]
        field_simp
        simp
      _ ≤ _ := by
        calc _ ≤ ‖a n‖ / (n:ℝ)^2*(C*Real.exp (-z.re/2)) := mul_le_mul_of_nonneg_left hF (by positivity)
          _ = _ := by ring

theorem smTw_series_bound {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s z : ℂ, ‖s‖ ≤ S → η ≤ z.re → ‖smTw a A z s‖ ≤ C * Real.exp (-z.re/2) := by
  obtain ⟨C,hC,hBd⟩ := smTerm_dom a A hd hS hη
  have hsum := summable_norm_term h (s:=2) (by norm_num)
  refine ⟨C * ∑' n, ‖LSeries.term a 2 n‖,by positivity,fun s z hs hz => ?_⟩
  have hsum' := (hsum.mul_left C).mul_right (Real.exp (-z.re/2))
  rw [smTw_eq_tsum]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hBd n s z hs hz) hsum')).trans ?_
  rw [← tsum_mul_left,← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun n => hBd n s z hs hz)
    (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hBd n s z hs hz) hsum') hsum'

theorem smTerm_diff_s (a : Coeff) (A : Archimedean) (z : ℂ) (n : ℕ) : Differentiable ℂ (fun s => smTerm a A z s n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [smTerm]
  simp only [smTerm,LSeries.term_of_ne_zero hn]
  refine Differentiable.div (differentiable_const _) (differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))) ?_
  intro s
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  exact Complex.exp_ne_zero _

theorem smTerm_diff_z (a : Coeff) (A : Archimedean) (s : ℂ) (n : ℕ) : Differentiable ℂ (fun z => smTerm a A z s n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [smTerm]
  simp only [smTerm,LSeries.term_of_ne_zero hn]
  fun_prop

theorem smTw_entire_s {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) {z : ℂ} (hz : 0 < z.re) : Differentiable ℂ (smTw a A z) := by
  intro s
  set S := ‖s‖+1 with hS
  obtain ⟨C,hC,hBd⟩ := smTerm_dom a A hd (S:=S) (by positivity) hz
  have hsum := summable_norm_term h (s:=2) (by norm_num)
  have hsum' := hsum.mul_left C
  have hdiff : DifferentiableOn ℂ (smTw a A z) (Metric.ball 0 S) := by
    change DifferentiableOn ℂ (fun s => ∑' n, smTerm a A z s n) (Metric.ball 0 S)
    refine Complex.differentiableOn_tsum_of_summable_norm hsum' (fun n => (smTerm_diff_s a A z n).differentiableOn)
      Metric.isOpen_ball fun n s hs => ?_
    have hs' : ‖s‖ ≤ S := by simpa [dist_zero_right] using (Metric.mem_ball.mp hs).le
    refine (hBd n s z hs' le_rfl).trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [S,dist_zero_right]))

theorem smTw_diff_z {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) (s : ℂ) : DifferentiableOn ℂ (fun z => smTw a A z s) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hzp : 0 < z.re := hz
  set η := z.re/2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C,hC,hBd⟩ := smTerm_dom a A hd (S:=‖s‖+1) (by positivity) hη0
  have hsum := summable_norm_term h (s:=2) (by norm_num)
  have hsum' := hsum.mul_left C
  have hdiff : DifferentiableOn ℂ (fun z => smTw a A z s) (Metric.ball z η) := by
    simp_rw [smTw_eq_tsum]
    refine Complex.differentiableOn_tsum_of_summable_norm hsum' (fun n => (smTerm_diff_z a A s n).differentiableOn)
      Metric.isOpen_ball fun n w hw => ?_
    have hw' : η ≤ w.re := by
      have ht := (Metric.mem_ball.mp hw)
      rw [dist_eq_norm] at ht
      have h := abs_re_le_norm (w-z)
      rw [sub_re] at h
      linarith [neg_abs_le (w.re-z.re)]
    refine (hBd n s w (by linarith) hw').trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  exact (hdiff.differentiableAt (Metric.ball_mem_nhds z hη0)).differentiableWithinAt

end Selberg.GapTwo.Std
