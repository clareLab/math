module

public import SelbergOrthogonality.TwistGammaKernels

@[expose] public section

noncomputable section
open Filter MeasureTheory Real Set
open scoped Classical Convolution

namespace Selberg

def twistKernelWeight (h b : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (exp (b*exp (u/h)) : ℂ) * f u

private theorem kernel_rpow_exp_bound {u a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 < b) :
    u ^ a * exp (-b * u) ≤ exp (a ^ 2 / b) := by
  rw [rpow_def_of_pos hu, ← exp_add, exp_le_exp, le_div_iff₀ hb]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hu)
  rw [log_sqrt hu.le] at hlog
  have h := mul_le_mul_of_nonneg_right (show log u ≤ 2 * √u by linarith)
    (mul_nonneg ha hb.le)
  nlinarith [sq_nonneg (a - b * √u),
    congrArg (fun x : ℝ => b^2 * x) (sq_sqrt hu.le)]

structure TwistKernelBound (h b : ℝ) (f : ℝ → ℂ) : Prop where
  continuous : Continuous f
  shape_pos : 0 < h
  rate_pos : 0 < b
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖twistKernelWeight h b f u‖ ≤ C

private theorem twistKernelWeight_continuous {h b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (twistKernelWeight h b f) := by unfold twistKernelWeight; fun_prop

private theorem twistKernelWeight_norm_ge {h b : ℝ} {f : ℝ → ℂ} (hb : 0 ≤ b) (u : ℝ) :
    ‖f u‖ ≤ ‖twistKernelWeight h b f u‖ := by
  rw [twistKernelWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (mul_nonneg hb (exp_pos _).le))

private theorem twistExp_convolution_bound {h₁ h₂ b₁ b₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (x u : ℝ) :
    min b₁ b₂ * exp (x/(h₁+h₂)) ≤ b₁*exp (u/h₁)+b₂*exp ((x-u)/h₂) := by
  have hb : 0 ≤ min b₁ b₂ := le_min hb₁.le hb₂.le
  by_cases h : x/(h₁+h₂) ≤ u/h₁
  · exact (mul_le_mul (min_le_left ..) (exp_le_exp.mpr h) (exp_pos _).le hb₁.le).trans
      (le_add_of_nonneg_right (by positivity))
  · have h' : x/(h₁+h₂) ≤ (x-u)/h₂ := by
      by_contra! hn
      have h₁' := (div_lt_iff₀ hh₁).mp (lt_of_not_ge h)
      have h₂' := (div_lt_iff₀ hh₂).mp hn
      have hx : x/(h₁+h₂)*(h₁+h₂) = x := div_mul_cancel₀ _ (add_pos hh₁ hh₂).ne'
      rw [mul_add] at hx
      linarith
    exact (mul_le_mul (min_le_right ..) (exp_le_exp.mpr h') (exp_pos _).le hb₂.le).trans
      (le_add_of_nonneg_left (by positivity))

theorem twistLogConvolution_kernelBound {h₁ h₂ b₁ b₂ : ℝ} {f g : ℝ → ℂ}
    (hf : TwistKernelBound h₁ b₁ f) (hg : TwistKernelBound h₂ b₂ g)
    (hi : Integrable (twistKernelWeight h₁ b₁ f)) :
    TwistKernelBound (h₁+h₂) (min b₁ b₂) (twistLogConvolution f g) ∧
      (Integrable (twistKernelWeight h₂ b₂ g) →
        Integrable (twistKernelWeight (h₁+h₂) (min b₁ b₂) (twistLogConvolution f g))) := by
  let F := twistKernelWeight h₁ b₁ f
  let G := twistKernelWeight h₂ b₂ g
  let H := twistKernelWeight (h₁+h₂) (min b₁ b₂) (twistLogConvolution f g)
  obtain ⟨C, hC, hGc⟩ := hg.bounded
  have hFi : Integrable f := hi.norm.mono' hf.continuous.aestronglyMeasurable
    (Eventually.of_forall (twistKernelWeight_norm_ge hf.rate_pos.le))
  have hgb : BddAbove (range fun x => ‖g x‖) :=
    ⟨C, fun _ hy => by obtain ⟨x,rfl⟩ := hy; exact (twistKernelWeight_norm_ge hg.rate_pos.le x).trans (hGc x)⟩
  have hcont : Continuous (twistLogConvolution f g) :=
    hgb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℂ) hFi hg.continuous
  have hem (x u : ℝ) :
      ‖(exp (min b₁ b₂ * exp (x/(h₁+h₂))) : ℂ)*(f u * g (x-u))‖ ≤ ‖F u‖*‖G (x-u)‖ := by
    simp only [F, G, twistKernelWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_exp]
    have he := exp_le_exp.mpr (twistExp_convolution_bound hf.shape_pos hg.shape_pos hf.rate_pos hg.rate_pos x u)
    rw [exp_add] at he
    calc
      _ ≤ (exp (b₁*exp (u/h₁))*exp (b₂*exp ((x-u)/h₂)))*(‖f u‖*‖g (x-u)‖) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hemi (x : ℝ) : Integrable (fun u => ‖F u‖*‖G (x-u)‖) := by
    refine (hi.norm.mul_const C).mono' ?_ (Eventually.of_forall fun u => ?_)
    · have hF : Continuous F := twistKernelWeight_continuous hf.continuous
      have hG : Continuous G := twistKernelWeight_continuous hg.continuous
      exact (hF.norm.mul (hG.norm.comp (by fun_prop : Continuous (fun u : ℝ => x-u)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hGc _) (norm_nonneg _)
  have hH (x : ℝ) : ‖H x‖ ≤ ∫ u, ‖F u‖*‖G (x-u)‖ := by
    unfold H twistKernelWeight twistLogConvolution
    rw [convolution_def, ← integral_const_mul]
    simp only [ContinuousLinearMap.mul_apply']
    exact norm_integral_le_of_norm_le (hemi x) (Eventually.of_forall (hem x))
  refine ⟨⟨hcont, add_pos hf.shape_pos hg.shape_pos, lt_min hf.rate_pos hg.rate_pos, ?_⟩, fun hGi => ?_⟩
  · refine ⟨(∫ u, ‖F u‖) * C, mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hC, fun x => ?_⟩
    refine (hH x).trans (le_trans (integral_mono (hemi x) (hi.norm.mul_const C) (fun u => ?_)) ?_)
    · exact mul_le_mul_of_nonneg_left (hGc _) (norm_nonneg _)
    · rw [integral_mul_const]
  · have hI := hi.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hGi.norm
    change Integrable (fun x => ∫ u, ‖F u‖*‖G (x-u)‖) at hI
    exact hI.mono' (twistKernelWeight_continuous hcont).aestronglyMeasurable (Eventually.of_forall hH)

private theorem twistGammaKernel_log_half (c k μ u : ℝ) :
    twistKernelWeight k⁻¹ (c/2) (fun v => twistGammaKernel c k μ (exp v)) u =
      twistGammaKernel (c/2) k μ (exp u) := by
  have he : exp u ^ k = exp (k*u) := by rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm u k]
  rw [twistKernelWeight, twistGammaKernel, twistGammaKernel, div_inv_eq_mul, mul_comm u k, ← Complex.ofReal_mul]
  simp only [he]
  congr 1
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem twistGammaKernel_log_bound {c k μ : ℝ} (hc : 0 < c) (hk : 0 < k) (hμ : 0 ≤ μ) :
    TwistKernelBound k⁻¹ (c/2) (fun u => twistGammaKernel c k μ (exp u)) ∧
      (0 < μ → Integrable (twistKernelWeight k⁻¹ (c/2) (fun u => twistGammaKernel c k μ (exp u)))) := by
  have hcont : Continuous (fun u => twistGammaKernel c k μ (exp u)) := by
    unfold twistGammaKernel
    simp_rw [rpow_def_of_pos (exp_pos _), log_exp]
    fun_prop
  refine ⟨⟨hcont, inv_pos.mpr hk, half_pos hc, ?_⟩, fun hμ' => ?_⟩
  · refine ⟨2 * exp ((μ/k)^2/(c/2)), by positivity, fun u => ?_⟩
    rw [twistGammaKernel_log_half, twistGammaKernel, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := kernel_rpow_exp_bound (rpow_pos_of_pos (exp_pos u) k) (div_nonneg hμ hk.le) (half_pos hc)
    rw [← rpow_mul (exp_pos u).le, mul_div_cancel₀ _ hk.ne'] at h
    exact h
  · rw [show twistKernelWeight k⁻¹ (c/2) (fun u => twistGammaKernel c k μ (exp u)) =
      fun u => twistGammaKernel (c/2) k μ (exp u) from funext (twistGammaKernel_log_half c k μ)]
    have h := (twistGammaKernel_hasMellin (half_pos hc) hk (s := 0) (by simpa using hμ')).1
    have he (u : ℝ) : exp u • ((exp u : ℂ) ^ ((0:ℂ)-1) • twistGammaKernel (c/2) k μ (exp u)) =
        twistGammaKernel (c/2) k μ (exp u) := by
      simp only [zero_sub, Complex.cpow_neg_one, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'), one_mul]
    unfold MellinConvergent at h
    rw [← integrable_comp_exp] at h
    simpa only [he] using h

private theorem twistComplexKernel_log_bound {d L j : ℕ} (hj : j < d/2) :
    TwistKernelBound 1 π (fun u => twistComplexKernelFamily d L j (exp u)) ∧
      Integrable (twistKernelWeight 1 π (fun u => twistComplexKernelFamily d L j (exp u))) := by
  have hshift : 0 < twistDiscreteShift d L ⟨j,hj⟩ := by
    have h : 1 < twistDiscreteWeight d L ⟨j,hj⟩ := by unfold twistDiscreteWeight; omega
    exact div_pos (sub_pos.mpr (by exact_mod_cast h)) (by norm_num)
  obtain ⟨hb,hi⟩ := twistGammaKernel_log_bound (c := 2*π) (k := 1) (by positivity) zero_lt_one hshift.le
  have h : 2*π/2 = π := by ring
  simpa only [twistComplexKernelFamily, dite_eq_left hj, inv_one, h] using And.intro hb (hi hshift)

private theorem twistComplexProduct_log_bound {d L n : ℕ} (hn : n < d/2) :
    TwistKernelBound ((n:ℝ)+1) π (fun u => twistMellinKernelProduct (twistComplexKernelFamily d L) n (exp u)) ∧
      Integrable (twistKernelWeight ((n:ℝ)+1) π
        (fun u => twistMellinKernelProduct (twistComplexKernelFamily d L) n (exp u))) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_add, twistMellinKernelProduct] using
      (twistComplexKernel_log_bound (d := d) (L := L) (j := 0) hn)
  | succ n ih =>
      obtain ⟨h₀, h₀i⟩ := ih ((Nat.lt_succ_self n).trans hn)
      obtain ⟨h₁, h₁i⟩ := twistComplexKernel_log_bound (d := d) (L := L) hn
      obtain ⟨h, hi⟩ := twistLogConvolution_kernelBound h₀ h₁ h₀i
      simp only [twistMellinKernelProduct, twistMellinConvolution, log_exp, Nat.cast_succ]
      simpa only [min_self] using And.intro h (hi h₁i)

private theorem twistInverseMellinKernel_log_bound {d : ℕ} (hd : 2 ≤ d) (L e : ℕ) :
    ∃ b : ℝ, TwistKernelBound ((d:ℝ)/2) b (fun u => twistInverseMellinKernel d L e (exp u)) := by
  have hd' : 0 < d/2 := by omega
  have hn : d/2-1 < d/2 := by omega
  obtain ⟨h,hi⟩ := twistComplexProduct_log_bound (L := L) hn
  have hsum : ((d/2-1:ℕ):ℝ)+1 = ((d/2:ℕ):ℝ) := by exact_mod_cast Nat.sub_add_cancel hd'
  rw [hsum] at h hi
  have hd'': (2:ℝ)*((d/2:ℕ):ℝ) + ((d%2:ℕ):ℝ) = d := by
    exact_mod_cast (show 2*(d/2)+d%2=d by omega)
  rcases Nat.mod_two_eq_zero_or_one d with hδ | hδ
  · have hshape : (d:ℝ)/2 = ((d/2:ℕ):ℝ) := by
      rw [hδ, Nat.cast_zero] at hd''
      linarith
    exact ⟨π, by simpa only [twistInverseMellinKernel, hδ, ite_true, hshape] using h⟩
  · have hshape : (d:ℝ)/2 = ((d/2:ℕ):ℝ)+(2:ℝ)⁻¹ := by
      rw [hδ, Nat.cast_one] at hd''
      linarith
    have hR := (twistGammaKernel_log_bound pi_pos (by norm_num : (0:ℝ) < 2) (Nat.cast_nonneg e)).1
    have hbound := (twistLogConvolution_kernelBound h hR hi).1
    exact ⟨min π (π/2), by simpa only [twistInverseMellinKernel, hδ, one_ne_zero, ite_false,
      twistMellinConvolution, log_exp, hshape] using hbound⟩

theorem twistGammaProfile_decay {d : ℕ} (hd : 2 ≤ d) (L e : ℕ) :
    ContinuousOn (twistGammaProfile d L e) (Ioi 0) ∧
      ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ x > 0,
        ‖twistGammaProfile d L e x‖ ≤ C * exp (-b*x^((d:ℝ)/2)⁻¹) := by
  obtain ⟨b,h⟩ := twistInverseMellinKernel_log_bound hd L e
  obtain ⟨C,hC,hb⟩ := h.bounded
  refine ⟨?_, ⟨b,C,h.rate_pos,hC, fun x hx => ?_⟩⟩
  · have hlog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
      Real.continuousOn_log.mono (fun _ hx => mem_compl_singleton_iff.mpr (ne_of_gt hx))
    have hc := (Complex.continuous_re.comp h.continuous).continuousOn.comp hlog (mapsTo_univ _ _)
    refine hc.congr ?_
    intro x hx
    simp only [Function.comp_apply, exp_log hx, twistGammaProfile]
  · have h' := hb (log x)
    have hx' : exp (log x / ((d:ℝ)/2)) = x^((d:ℝ)/2)⁻¹ := by rw [rpow_def_of_pos hx, div_eq_mul_inv]
    rw [twistKernelWeight, exp_log hx, hx', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_exp] at h'
    have hnorm : ‖twistInverseMellinKernel d L e x‖ = ‖twistGammaProfile d L e x‖ := by
      have he : (twistGammaProfile d L e x:ℂ) = twistInverseMellinKernel d L e x := by
        apply Complex.ext <;> simp [twistGammaProfile, (twistInverseMellinKernel_real d L e hx).1]
      rw [← he, Complex.norm_real]
    rw [hnorm, mul_comm] at h'
    rw [neg_mul, exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (exp_pos _)).mpr h'

end Selberg
