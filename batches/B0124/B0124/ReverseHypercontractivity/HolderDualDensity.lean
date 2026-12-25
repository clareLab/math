module

public import B0124.ReverseHypercontractivity.Inequality
public import B0124.Partition.Borell
public import B0124.Gaussian.Decomposition
public import B0124.OrnsteinUhlenbeck.FrechetDerivative

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def holderDualDensity (q s δ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  ornsteinUhlenbeck s fun x ↦ (ornsteinUhlenbeck s h x + δ) ^ q /
    ∫ z, (ornsteinUhlenbeck s h z + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem abs_le_of_mem_Icc' {x c₁ c₂ : ℝ} (hx : x ∈ Icc c₁ c₂) : |x| ≤ |c₁| + |c₂| :=
  abs_le.2 ⟨by linarith [neg_abs_le c₁, abs_nonneg c₂, hx.1],
    by linarith [le_abs_self c₂, abs_nonneg c₁, hx.2]⟩

theorem linearGrowth_of_mem_Icc {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    {c₁ c₂ : ℝ} (hfc : ∀ z, f z ∈ Icc c₁ c₂) : LinearGrowth f :=
  linearGrowth_of_abs_le hf fun z ↦ abs_le_of_mem_Icc' (hfc z)

theorem integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hF : Measurable F) {c₁ c₂ : ℝ}
    (hFc : ∀ z, F z ∈ Icc c₁ c₂) : Integrable F μ :=
  integrable_of_abs_le_of_measurable hF fun z ↦ abs_le_of_mem_Icc' (hFc z)

theorem integrable_mul_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hfA : ∀ x, |f x| ≤ A) (hgB : ∀ x, |g x| ≤ B) : Integrable (fun x ↦ f x * g x) μ :=
  integrable_of_abs_le_of_measurable (hf.mul hg) fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (hfA x) (hgB x) (abs_nonneg _) ((abs_nonneg _).trans (hfA x))

theorem integral_mem_Icc_of_forall_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Measurable F) {c₁ c₂ : ℝ}
    (hFc : ∀ z, F z ∈ Icc c₁ c₂) : ∫ z, F z ∂μ ∈ Icc c₁ c₂ := by
  have hi : Integrable F μ := integrable_of_mem_Icc hF hFc
  refine ⟨?_, ?_⟩
  · have := integral_mono (integrable_const c₁) hi (fun z ↦ (hFc z).1)
    simpa using this
  · have := integral_mono hi (integrable_const c₂) (fun z ↦ (hFc z).2)
    simpa using this

theorem ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) {c₁ c₂ : ℝ} (hfc : ∀ z, f z ∈ Icc c₁ c₂) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ornsteinUhlenbeck s f x ∈ Icc c₁ c₂ := by
  have hlin := linearGrowth_of_mem_Icc hf hfc
  refine ⟨?_, ?_⟩
  · have := ornsteinUhlenbeck_mono (linearGrowth_const c₁) hlin (fun z ↦ (hfc z).1) s x
    rwa [ornsteinUhlenbeck_const] at this
  · have := ornsteinUhlenbeck_mono hlin (linearGrowth_const c₂) (fun z ↦ (hfc z).2) s x
    rwa [ornsteinUhlenbeck_const] at this

theorem mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

theorem add_mul_sub_le_rpow{x m e : ℝ} (hx : 0 < x) (hm : 0 < m) (he : e ≤ 0) :
    m ^ e + e * m ^ (e - 1) * (x - m) ≤ x ^ e := by
  have h1 : log x ≤ log m + (x / m - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hx hm)
    rw [Real.log_div hx.ne' hm.ne'] at this
    linarith
  have h2 : log m * e + e * (x / m - 1) ≤ log x * e := by nlinarith
  have h3 : exp (log m * e) * (1 + e * (x / m - 1)) ≤ exp (log x * e) := by
    calc exp (log m * e) * (1 + e * (x / m - 1))
        ≤ exp (log m * e) * exp (e * (x / m - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (e * (x / m - 1))])
            (exp_pos _).le
      _ = exp (log m * e + e * (x / m - 1)) := (exp_add _ _).symm
      _ ≤ exp (log x * e) := exp_le_exp.2 h2
  rw [rpow_sub hm, rpow_one, rpow_def_of_pos hx, rpow_def_of_pos hm]
  have h4 : exp (log m * e) + e * (exp (log m * e) / m) * (x - m) =
      exp (log m * e) * (1 + e * (x / m - 1)) := by
    field_simp
  linarith

theorem ornsteinUhlenbeck_rpow_le {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Measurable w)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hwc : ∀ z, w z ∈ Icc c₁ c₂) {e : ℝ} (he : e ≤ 0) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s w x ^ e ≤ ornsteinUhlenbeck s (fun z ↦ w z ^ e) x := by
  have hm := ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hw hwc s x
  have hm0 : 0 < ornsteinUhlenbeck s w x := lt_of_lt_of_le hc₁ hm.1
  set m := ornsteinUhlenbeck s w x with hm_def
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w (s • x + √(1 - s ^ 2) • y)
  have hFm : Measurable F := hw.comp (by fun_prop)
  have hFc : ∀ y, F y ∈ Icc c₁ c₂ := fun y ↦ hwc _
  have hFi : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin n))) := integrable_of_mem_Icc hFm hFc
  have hFe : Integrable (fun y ↦ F y ^ e) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine integrable_of_mem_Icc (c₁ := 0) (c₂ := c₁ ^ e) (hFm.pow_const e) fun y ↦ ?_
    exact ⟨rpow_nonneg (hc₁.le.trans (hFc y).1) _, rpow_le_rpow_of_nonpos hc₁ (hFc y).1 he⟩
  have hint : ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = m := rfl
  have key : ∀ y, m ^ e + e * m ^ (e - 1) * (F y - m) ≤ F y ^ e := fun y ↦
    add_mul_sub_le_rpow (lt_of_lt_of_le hc₁ (hFc y).1) hm0 he
  have hsub : Integrable (fun y ↦ F y - m) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hFi.sub (integrable_const m)
  have hsub' : Integrable (fun y ↦ e * m ^ (e - 1) * (F y - m))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := hsub.const_mul _
  have hli : Integrable (fun y ↦ m ^ e + e * m ^ (e - 1) * (F y - m))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := (integrable_const _).add hsub'
  have h := integral_mono hli hFe key
  rw [integral_add (integrable_const _) hsub', integral_const, integral_const_mul,
    integral_sub hFi (integrable_const m), integral_const, hint] at h
  simp only [probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero] at h
  exact h

theorem rpow_div_integral_rpow_mem_Icc {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G)
    {δ M q : ℝ} (hδ : 0 < δ) (hGc : ∀ z, G z ∈ Icc δ M) (hq : 0 ≤ q)
    (z : EuclideanSpace ℝ (Fin n)) :
    G z ^ q / ∫ y, G y ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∈
      Icc ((δ / M) ^ q) ((M / δ) ^ q) := by
  have hM : 0 < M := lt_of_lt_of_le hδ ((hGc z).1.trans (hGc z).2)
  have hp : ∀ y, G y ^ q ∈ Icc (δ ^ q) (M ^ q) := fun y ↦
    ⟨rpow_le_rpow hδ.le (hGc y).1 hq, rpow_le_rpow (hδ.le.trans (hGc y).1) (hGc y).2 hq⟩
  have hZ := integral_mem_Icc_of_forall_mem_Icc (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hG.pow_const q) hp
  have hδq : 0 < δ ^ q := rpow_pos_of_pos hδ q
  have hZ0 : 0 < ∫ y, G y ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := lt_of_lt_of_le hδq hZ.1
  have hMq : 0 < M ^ q := rpow_pos_of_pos hM q
  rw [div_rpow hδ.le hM.le, div_rpow hM.le hδ.le]
  constructor
  · rw [div_le_div_iff₀ hMq hZ0]
    exact mul_le_mul (hp z).1 hZ.2 hZ0.le ((rpow_nonneg (hδ.le.trans (hGc z).1) _))
  · rw [div_le_div_iff₀ hZ0 hδq]
    exact mul_le_mul (hp z).2 hZ.1 hδq.le hMq.le

theorem measurable_holderDualDensity_integrand {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) (q s δ : ℝ) :
    Measurable fun x ↦ (ornsteinUhlenbeck s h x + δ) ^ q /
      ∫ z, (ornsteinUhlenbeck s h z + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  (((measurable_ornsteinUhlenbeck hh s).add_const δ).pow_const q).div_const _

theorem ornsteinUhlenbeck_add_mem_Icc {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {δ : ℝ} (hδ : δ ≤ 1) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ornsteinUhlenbeck s h x + δ ∈ Icc δ (H + 1) := by
  have := ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hh hhH s x
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem holderDualDensity_integrand_mem_Icc {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ornsteinUhlenbeck s h x + δ) ^ q /
      ∫ z, (ornsteinUhlenbeck s h z + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∈
      Icc ((δ / (H + 1)) ^ q) (((H + 1) / δ) ^ q) :=
  rpow_div_integral_rpow_mem_Icc (G := fun x ↦ ornsteinUhlenbeck s h x + δ)
    ((measurable_ornsteinUhlenbeck hh s).add_const δ) hδ.1
    (ornsteinUhlenbeck_add_mem_Icc hh hhH hδ.2 s) hq x

theorem holderDualDensity_mem_Icc {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    holderDualDensity q s δ h x ∈ Icc ((δ / (H + 1)) ^ q) (((H + 1) / δ) ^ q) :=
  ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc (measurable_holderDualDensity_integrand hh q s δ)
    (holderDualDensity_integrand_mem_Icc hh hhH hq hδ) s x

theorem integral_holderDualDensity {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∫ x, holderDualDensity q s δ h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  unfold holderDualDensity
  rw [integral_ornsteinUhlenbeck (linearGrowth_of_mem_Icc
    (measurable_holderDualDensity_integrand hh q s δ)
      (holderDualDensity_integrand_mem_Icc hh hhH hq hδ)) hs,
    integral_div]
  have hp : ∀ y, (ornsteinUhlenbeck s h y + δ) ^ q ∈ Icc (δ ^ q) ((H + 1) ^ q) := fun y ↦
    ⟨rpow_le_rpow hδ.1.le (ornsteinUhlenbeck_add_mem_Icc hh hhH hδ.2 s y).1 hq,
      rpow_le_rpow (hδ.1.le.trans (ornsteinUhlenbeck_add_mem_Icc hh hhH hδ.2 s y).1)
        (ornsteinUhlenbeck_add_mem_Icc hh hhH hδ.2 s y).2 hq⟩
  have hZ := integral_mem_Icc_of_forall_mem_Icc (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (((measurable_ornsteinUhlenbeck hh s).add_const δ).pow_const q) hp
  exact div_self (lt_of_lt_of_le (rpow_pos_of_pos hδ.1 q) hZ.1).ne'

theorem holderDualDensity_eq_mul {h : EuclideanSpace ℝ (Fin n) → ℝ} {q s δ c : ℝ} (hc : c ≠ 0) :
    holderDualDensity q s δ h = fun x ↦ c * ornsteinUhlenbeck s (fun z ↦
      (ornsteinUhlenbeck s h z + δ) ^ q /
        (∫ y, (ornsteinUhlenbeck s h y + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / c)
      x := by
  funext x
  unfold holderDualDensity
  rw [← ornsteinUhlenbeck_const_mul]
  congr 1
  funext z
  field_simp

theorem hasFDerivAt_holderDualDensity {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (holderDualDensity q s δ h) ((((H + 1) / δ) ^ q) • ornsteinUhlenbeckFDeriv s
      (fun z ↦ (ornsteinUhlenbeck s h z + δ) ^ q /
        (∫ y, (ornsteinUhlenbeck s h y + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) /
          ((H + 1) / δ) ^ q) x) x := by
  have hH : 0 ≤ H := (hhH x).1.trans (hhH x).2
  have hc : 0 < ((H + 1) / δ) ^ q := rpow_pos_of_pos (div_pos (by linarith) hδ.1) q
  rw [holderDualDensity_eq_mul hc.ne']
  refine HasFDerivAt.const_mul (hasFDerivAt_ornsteinUhlenbeck_of_abs_le_one
    ((measurable_holderDualDensity_integrand hh q s δ).div_const _) (fun z ↦ ?_) hs x) _
  have hz := holderDualDensity_integrand_mem_Icc hh hhH hq hδ z (s := s)
  have h0 : 0 ≤ (δ / (H + 1)) ^ q := rpow_nonneg (div_nonneg hδ.1.le (by linarith)) q
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hc]
    linarith [hz.1]
  · rw [div_le_iff₀ hc]
    linarith [hz.2]

theorem differentiable_holderDualDensity {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) : Differentiable ℝ (holderDualDensity q s δ h) := fun x ↦
  (hasFDerivAt_holderDualDensity hh hhH hq hs hδ x).differentiableAt

theorem norm_fderiv_holderDualDensity_le {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h)
    {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq : 0 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (holderDualDensity q s δ h) x‖ ≤ ((H + 1) / δ) ^ q * (|s| / √(1 - s ^ 2)) := by
  have hH : 0 ≤ H := (hhH x).1.trans (hhH x).2
  have hc : 0 < ((H + 1) / δ) ^ q := rpow_pos_of_pos (div_pos (by linarith) hδ.1) q
  rw [(hasFDerivAt_holderDualDensity hh hhH hq hs hδ x).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left (norm_ornsteinUhlenbeckFDeriv_le
    ((measurable_holderDualDensity_integrand hh q s δ).div_const _) (fun z ↦ ?_) hs x) hc.le
  have hz := holderDualDensity_integrand_mem_Icc hh hhH hq hδ z (s := s)
  have h0 : 0 ≤ (δ / (H + 1)) ^ q := rpow_nonneg (div_nonneg hδ.1.le (by linarith)) q
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hc]
    linarith [hz.1]
  · rw [div_le_iff₀ hc]
    linarith [hz.2]

theorem holderDualDensity_add_smul {h : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ x (τ : ℝ), h (x + τ • u) = h x) (q s δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) : holderDualDensity q s δ h (x + τ • u) = holderDualDensity q s δ h x := by
  unfold holderDualDensity
  refine ornsteinUhlenbeck_add_smul (fun y τ' ↦ ?_) s x τ
  simp only [ornsteinUhlenbeck_add_smul hu s y τ']


theorem integral_mul_rpow_holderDualDensity_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) {H : ℝ} (hhH : ∀ x, h x ∈ Icc 0 H) {q s δ : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hs : s ∈ Icc (-1 : ℝ) 1) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∫ x, h x * holderDualDensity q s δ h x ^ (1 - 1 / q) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      (∫ x, (ornsteinUhlenbeck s h x + δ) ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^
        (1 / q) := by
  have hH : 0 ≤ H := (hhH 0).1.trans (hhH 0).2
  have he : 1 - 1 / q ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hq0, one_mul]
    exact hq1
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ornsteinUhlenbeck s h x + δ with hG_def
  have hGm : Measurable G := (measurable_ornsteinUhlenbeck hh s).add_const δ
  have hGc : ∀ x, G x ∈ Icc δ (H + 1) := ornsteinUhlenbeck_add_mem_Icc hh hhH hδ.2 s
  have hp : ∀ y, G y ^ q ∈ Icc (δ ^ q) ((H + 1) ^ q) := fun y ↦
    ⟨rpow_le_rpow hδ.1.le (hGc y).1 hq0.le,
      rpow_le_rpow (hδ.1.le.trans (hGc y).1) (hGc y).2 hq0.le⟩
  have hZ := integral_mem_Icc_of_forall_mem_Icc (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hGm.pow_const q) hp
  set Z := ∫ x, G x ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with hZ_def
  have hZ0 : 0 < Z := lt_of_lt_of_le (rpow_pos_of_pos hδ.1 q) hZ.1
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ G x ^ q / Z with hw_def
  have hwm : Measurable w := (hGm.pow_const q).div_const Z
  have hwc : ∀ x, w x ∈ Icc ((δ / (H + 1)) ^ q) (((H + 1) / δ) ^ q) :=
    rpow_div_integral_rpow_mem_Icc hGm hδ.1 hGc hq0.le
  have hm0 : 0 < (δ / (H + 1)) ^ q := rpow_pos_of_pos (div_pos hδ.1 (by linarith)) q
  have hW : holderDualDensity q s δ h = ornsteinUhlenbeck s w := rfl
  rw [hW]
  have hTw : ∀ x, ornsteinUhlenbeck s w x ∈ Icc ((δ / (H + 1)) ^ q) (((H + 1) / δ) ^ q) :=
    ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hwm hwc s
  have hg : ∀ x, ornsteinUhlenbeck s h x ∈ Icc 0 H :=
    ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hh hhH s
  have hpow : ∀ {x : ℝ}, (δ / (H + 1)) ^ q ≤ x →
      x ^ (1 - 1 / q) ∈ Icc 0 (((δ / (H + 1)) ^ q) ^ (1 - 1 / q)) := fun hx ↦
    ⟨rpow_nonneg (hm0.le.trans hx) _, rpow_le_rpow_of_nonpos hm0 hx he⟩
  have hwe : ∀ x, w x ^ (1 - 1 / q) ∈ Icc 0 (((δ / (H + 1)) ^ q) ^ (1 - 1 / q)) :=
    fun x ↦ hpow (hwc x).1
  have hTwe : ∀ x, ornsteinUhlenbeck s w x ^ (1 - 1 / q) ∈
      Icc 0 (((δ / (H + 1)) ^ q) ^ (1 - 1 / q)) := fun x ↦ hpow (hTw x).1
  have hwem : Measurable fun x ↦ w x ^ (1 - 1 / q) := hwm.pow_const _
  have hTwe' : ∀ x, ornsteinUhlenbeck s (fun z ↦ w z ^ (1 - 1 / q)) x ∈
      Icc 0 (((δ / (H + 1)) ^ q) ^ (1 - 1 / q)) :=
    ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hwem hwe s
  have h2 : ∫ x, h x * ornsteinUhlenbeck s w x ^ (1 - 1 / q)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x, h x * ornsteinUhlenbeck s (fun z ↦ w z ^ (1 - 1 / q)) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_mono (integrable_mul_of_abs_le hh ((measurable_ornsteinUhlenbeck hwm s).pow_const _)
        (fun x ↦ abs_le_of_mem_Icc' (hhH x)) (fun x ↦ abs_le_of_mem_Icc' (hTwe x)))
      (integrable_mul_of_abs_le hh (measurable_ornsteinUhlenbeck hwem s)
        (fun x ↦ abs_le_of_mem_Icc' (hhH x)) (fun x ↦ abs_le_of_mem_Icc' (hTwe' x)))
      (fun x ↦ mul_le_mul_of_nonneg_left (ornsteinUhlenbeck_rpow_le hwm hm0 hwc he s x)
        (hhH x).1)
  have h3 : ∫ x, h x * ornsteinUhlenbeck s (fun z ↦ w z ^ (1 - 1 / q)) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, w x ^ (1 - 1 / q) * ornsteinUhlenbeck s h x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_mul_ornsteinUhlenbeck_comm (linearGrowth_of_mem_Icc hh hhH)
      (linearGrowth_of_mem_Icc hwem hwe) hs
  have h4 : ∫ x, w x ^ (1 - 1 / q) * ornsteinUhlenbeck s h x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x, w x ^ (1 - 1 / q) * G x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_mono (integrable_mul_of_abs_le hwem (measurable_ornsteinUhlenbeck hh s)
        (fun x ↦ abs_le_of_mem_Icc' (hwe x)) (fun x ↦ abs_le_of_mem_Icc' (hg x)))
      (integrable_mul_of_abs_le hwem hGm (fun x ↦ abs_le_of_mem_Icc' (hwe x))
        (fun x ↦ abs_le_of_mem_Icc' (hGc x)))
      (fun x ↦ mul_le_mul_of_nonneg_left (by simp only [hG_def]; linarith [hδ.1]) (hwe x).1)
  have hqe : q * (1 - 1 / q) + 1 = q := by
    rw [mul_sub, mul_one, mul_one_div_cancel hq0.ne']
    ring
  have hpt : ∀ x, w x ^ (1 - 1 / q) * G x = Z ^ (-(1 - 1 / q)) * G x ^ q := by
    intro x
    have hGx : 0 < G x := lt_of_lt_of_le hδ.1 (hGc x).1
    have hw1 : w x ^ (1 - 1 / q) = G x ^ (q * (1 - 1 / q)) * Z ^ (-(1 - 1 / q)) := by
      simp only [hw_def]
      rw [div_rpow (rpow_nonneg hGx.le q) hZ0.le, ← rpow_mul hGx.le, rpow_neg hZ0.le,
        div_eq_mul_inv]
    rw [hw1, mul_comm (G x ^ (q * (1 - 1 / q))) _, mul_assoc, ← rpow_add_one hGx.ne', hqe]
  have h5 : ∫ x, w x ^ (1 - 1 / q) * G x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      Z ^ (1 / q) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
    change Z ^ (-(1 - 1 / q)) * Z = Z ^ (1 / q)
    rw [← rpow_add_one hZ0.ne']
    congr 1
    ring
  calc ∫ x, h x * ornsteinUhlenbeck s w x ^ (1 - 1 / q) ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ x, h x * ornsteinUhlenbeck s (fun z ↦ w z ^ (1 - 1 / q)) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := h2
    _ = ∫ x, w x ^ (1 - 1 / q) * ornsteinUhlenbeck s h x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := h3
    _ ≤ ∫ x, w x ^ (1 - 1 / q) * G x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := h4
    _ = Z ^ (1 / q) := h5

theorem integral_rpow_rpow_le {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G) {δ M : ℝ}
    (hδ : 0 < δ) (hGc : ∀ z, G z ∈ Icc δ M) {q κ : ℝ} (hq : 0 < q) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    (∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) ≤
      (M / δ) ^ κ * (∫ z, G z ^ (q * (1 - κ)) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^
        (1 / (q * (1 - κ))) := by
  have hM : 0 < M := lt_of_lt_of_le hδ ((hGc 0).1.trans (hGc 0).2)
  have h1κ : 0 < 1 - κ := by linarith
  have hq' : 0 < q * (1 - κ) := mul_pos hq h1κ
  have hp : ∀ y, G y ^ (q * (1 - κ)) ∈ Icc (δ ^ (q * (1 - κ))) (M ^ (q * (1 - κ))) := fun y ↦
    ⟨rpow_le_rpow hδ.le (hGc y).1 hq'.le,
      rpow_le_rpow (hδ.le.trans (hGc y).1) (hGc y).2 hq'.le⟩
  have hZ' := integral_mem_Icc_of_forall_mem_Icc (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hG.pow_const _) hp
  set Z' := ∫ z, G z ^ (q * (1 - κ)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with hZ'_def
  have hZ'0 : 0 < Z' := lt_of_lt_of_le (rpow_pos_of_pos hδ _) hZ'.1
  have hpt : ∀ z, G z ^ q ≤ M ^ (q * κ) * G z ^ (q * (1 - κ)) := by
    intro z
    have hGz : 0 < G z := lt_of_lt_of_le hδ (hGc z).1
    have : G z ^ q = G z ^ (q * κ) * G z ^ (q * (1 - κ)) := by
      rw [← rpow_add hGz]
      congr 1
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hGz.le (hGc z).2 (mul_nonneg hq.le hκ0))
      (rpow_nonneg hGz.le _)
  have hq0 : ∀ z, G z ^ q ∈ Icc (δ ^ q) (M ^ q) := fun y ↦
    ⟨rpow_le_rpow hδ.le (hGc y).1 hq.le, rpow_le_rpow (hδ.le.trans (hGc y).1) (hGc y).2 hq.le⟩
  have hZ : ∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ M ^ (q * κ) * Z' := by
    rw [hZ'_def, ← integral_const_mul]
    exact integral_mono (integrable_of_mem_Icc (hG.pow_const q) hq0)
      ((integrable_of_mem_Icc (hG.pow_const _) hp).const_mul _) hpt
  have hZ0 : 0 ≤ ∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_nonneg fun z ↦ rpow_nonneg (hδ.le.trans (hGc z).1) _
  have hy : δ ≤ Z' ^ (1 / (q * (1 - κ))) := by
    have := rpow_le_rpow (rpow_nonneg hδ.le _) hZ'.1 (one_div_nonneg.2 hq'.le)
    rwa [← rpow_mul hδ.le, mul_one_div_cancel hq'.ne', rpow_one] at this
  have hy0 : 0 < Z' ^ (1 / (q * (1 - κ))) := lt_of_lt_of_le hδ hy
  have e1 : q * κ * (1 / q) = κ := by
    rw [mul_comm q κ, mul_assoc, mul_one_div_cancel hq.ne', mul_one]
  have e2 : 1 / (q * (1 - κ)) * (1 - κ) = 1 / q := by
    rw [div_mul_eq_mul_div, one_mul, mul_comm q, ← div_div, div_self h1κ.ne']
  have hk : Z' ^ (1 / (q * (1 - κ))) / (Z' ^ (1 / (q * (1 - κ)))) ^ κ ≤
      Z' ^ (1 / (q * (1 - κ))) / δ ^ κ := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos hy0 _) (rpow_pos_of_pos hδ _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hδ.le hy hκ0) hy0.le
  calc (∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q)
      ≤ (M ^ (q * κ) * Z') ^ (1 / q) := rpow_le_rpow hZ0 hZ (one_div_nonneg.2 hq.le)
    _ = M ^ κ * (Z' ^ (1 / (q * (1 - κ)))) ^ (1 - κ) := by
        rw [mul_rpow (rpow_nonneg hM.le _) hZ'0.le, ← rpow_mul hM.le, ← rpow_mul hZ'0.le, e1,
          e2]
    _ = M ^ κ * (Z' ^ (1 / (q * (1 - κ))) / (Z' ^ (1 / (q * (1 - κ)))) ^ κ) := by
        rw [rpow_sub hy0, rpow_one]
    _ ≤ M ^ κ * (Z' ^ (1 / (q * (1 - κ))) / δ ^ κ) :=
        mul_le_mul_of_nonneg_left hk (rpow_nonneg hM.le _)
    _ = (M / δ) ^ κ * Z' ^ (1 / (q * (1 - κ))) := by
        rw [div_rpow hM.le hδ.le]
        ring

theorem sq_rpow_integral_rpow_le {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G)
    {δ M : ℝ} (hδ : 0 < δ) (hGc : ∀ z, G z ∈ Icc δ M) {q s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    ((∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q)) ^ 2 ≤
      ∫ y, G y * ornsteinUhlenbeck (-(s * ((1 - q) * s))) G y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hM : 0 < M := lt_of_lt_of_le hδ ((hGc 0).1.trans (hGc 0).2)
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (G z / M) ^ q with hF_def
  have hFm : Measurable F := (hG.div_const M).pow_const q
  have hc : 0 < (δ / M) ^ q := rpow_pos_of_pos (div_pos hδ hM) q
  have hFc : ∀ z, F z ∈ Icc ((δ / M) ^ q) 1 := fun z ↦
    ⟨rpow_le_rpow (div_nonneg hδ.le hM.le) ((div_le_div_iff_of_pos_right hM).2 (hGc z).1)
        hq0.le,
      rpow_le_one (div_nonneg (hδ.le.trans (hGc z).1) hM.le) ((div_le_one hM).2 (hGc z).2)
        hq0.le⟩
  have hF1m : Measurable fun z ↦ F (-z) := hFm.comp measurable_neg
  have hF1c : ∀ z, F (-z) ∈ Icc ((δ / M) ^ q) 1 := fun z ↦ hFc (-z)
  have hα : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).2 hq1
  have hr : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hαr : q⁻¹ * (1 - q) ≤ q⁻¹ - 1 := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hq0.ne']
  have hM0 : M ≠ 0 := hM.ne'
  have key := reverse_hypercontractivity_of_mem_Icc hFm hF1m hc hFc hF1c hα hr hαr hs
  rw [integral_comp_neg_stdGaussian hFm] at key
  have hint : ∫ z, F z ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (∫ z, G z ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / M ^ q := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact div_rpow (hδ.le.trans (hGc z).1) hM.le q
  have hFα : ∀ z, F z ^ q⁻¹ = G z / M := fun z ↦
    rpow_rpow_inv (div_nonneg (hδ.le.trans (hGc z).1) hM.le) hq0.ne'
  have hR : ∀ y, F y ^ q⁻¹ * ornsteinUhlenbeck (s * ((1 - q) * s)) (fun x ↦ F (-x) ^ q⁻¹) y =
      G y * ornsteinUhlenbeck (-(s * ((1 - q) * s))) G y / M ^ 2 := by
    intro y
    have e : (fun x ↦ F (-x) ^ q⁻¹) = fun x ↦ M⁻¹ * G (-x) := by
      funext x
      rw [hFα, div_eq_inv_mul]
    rw [e, ornsteinUhlenbeck_const_mul, ← ornsteinUhlenbeck_neg hG, hFα]
    field_simp
  rw [integral_congr_ae (ae_of_all _ hR), integral_div, hint,
    div_rpow (integral_nonneg fun z ↦ rpow_nonneg (hδ.le.trans (hGc z).1) _)
      (rpow_nonneg hM.le q), rpow_rpow_inv hM.le hq0.ne', div_mul_div_comm, ← pow_two,
    ← pow_two, div_le_div_iff_of_pos_right (by positivity)] at key
  rwa [one_div]

theorem integral_add_mul_ornsteinUhlenbeck_add_le {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Measurable g) {H : ℝ} (hgH : ∀ z, g z ∈ Icc 0 H) {δ : ℝ} (hδ : 0 ≤ δ) {r : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    ∫ y, (g y + δ) * ornsteinUhlenbeck r (fun z ↦ g z + δ) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ y, g y * ornsteinUhlenbeck r g y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        2 * δ * H + δ ^ 2 := by
  have hlin := linearGrowth_of_mem_Icc hg hgH
  have hT : ∀ y, ornsteinUhlenbeck r (fun z ↦ g z + δ) y = ornsteinUhlenbeck r g y + δ :=
    fun y ↦ by rw [ornsteinUhlenbeck_add hlin (linearGrowth_const δ), ornsteinUhlenbeck_const]
  have hTg : ∀ y, ornsteinUhlenbeck r g y ∈ Icc 0 H :=
    ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hg hgH r
  have hTm : Measurable (ornsteinUhlenbeck r g) := measurable_ornsteinUhlenbeck hg r
  have hpt : ∀ y, (g y + δ) * ornsteinUhlenbeck r (fun z ↦ g z + δ) y =
      g y * ornsteinUhlenbeck r g y + (δ * ornsteinUhlenbeck r g y + δ * g y + δ ^ 2) :=
    fun y ↦ by rw [hT]; ring
  have i1 : Integrable (fun y ↦ g y * ornsteinUhlenbeck r g y)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_mul_of_abs_le hg hTm (fun z ↦ abs_le_of_mem_Icc' (hgH z))
      (fun z ↦ abs_le_of_mem_Icc' (hTg z))
  have i2 : Integrable (ornsteinUhlenbeck r g) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_of_mem_Icc hTm hTg
  have i3 : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin n))) := integrable_of_mem_Icc hg hgH
  have i5 : Integrable (fun y ↦ δ * ornsteinUhlenbeck r g y + δ * g y)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := (i2.const_mul δ).add (i3.const_mul δ)
  have i4 : Integrable (fun y ↦ δ * ornsteinUhlenbeck r g y + δ * g y + δ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := i5.add (integrable_const _)
  have hgi : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ H :=
    (integral_mem_Icc_of_forall_mem_Icc hg hgH).2
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add i1 i4, integral_add i5 (integrable_const _),
    integral_add (i2.const_mul δ) (i3.const_mul δ), integral_const_mul, integral_const_mul,
    integral_const, integral_ornsteinUhlenbeck hlin hr]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hgi hδ]

theorem ornsteinUhlenbeck_comp_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (fun z ↦ f (-z)) x = ornsteinUhlenbeck s f (-x) := by
  rw [← ornsteinUhlenbeck_neg hf s x]
  unfold ornsteinUhlenbeck
  simp only [neg_sq, neg_smul, smul_neg]

theorem integral_mul_ornsteinUhlenbeck_neg_eq {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ y, h y * ornsteinUhlenbeck (-(s * (t * s))) h y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, ornsteinUhlenbeck s h y * ornsteinUhlenbeck (-t) (ornsteinUhlenbeck s h) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hlin : LinearGrowth h := linearGrowth_of_abs_le hh hC
  have hlin' : LinearGrowth (fun z ↦ h (-z)) :=
    linearGrowth_of_abs_le (hh.comp measurable_neg) (fun z ↦ hC _)
  have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one_of_le_one ht.2 hs.1 hs.2⟩
  have e1 : ornsteinUhlenbeck (-(s * (t * s))) h =
      ornsteinUhlenbeck s (ornsteinUhlenbeck (-t) (ornsteinUhlenbeck s h)) := by
    funext y
    rw [ornsteinUhlenbeck_neg hh, ← ornsteinUhlenbeck_comp hlin' hs hts,
      ← ornsteinUhlenbeck_comp hlin' ht hs]
    congr 1
    funext z
    rw [ornsteinUhlenbeck_neg (measurable_ornsteinUhlenbeck hh s)]
    congr 1
    funext w
    exact ornsteinUhlenbeck_comp_neg hh s w
  have hΦ : LinearGrowth (ornsteinUhlenbeck (-t) (ornsteinUhlenbeck s h)) :=
    linearGrowth_ornsteinUhlenbeck (linearGrowth_ornsteinUhlenbeck hlin
      (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [e1, integral_mul_ornsteinUhlenbeck_comm hlin hΦ ⟨by linarith [hs.1], hs.2⟩]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring


theorem exists_holderDualDensity_bound {ρ H ε : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hH : 0 < H)
    (hε : 0 < ε) :
    ∃ s δ : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioc (0 : ℝ) 1 ∧ ∀ (n : ℕ)
      (h : EuclideanSpace ℝ (Fin n) → ℝ), Measurable h → (∀ x, h x ∈ Icc 0 H) →
      ∫ x, h x * holderDualDensity (1 + ρ) s δ h x ^ (ρ / (1 + ρ))
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        √(∫ x, h x * ornsteinUhlenbeck ρ h x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) + ε := by
  have hq0 : 0 < 1 + ρ := by linarith
  have hq1 : 1 + ρ < 1 := by linarith
  have hM : 0 < H + 1 := by linarith
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min 1 (ε ^ 2 / (4 * (2 * H + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; exact lt_min one_pos (div_pos (pow_pos hε 2) (by linarith))
  have hδ1 : δ ≤ 1 := by rw [hδ_def]; exact min_le_left _ _
  have hδε : 2 * δ * H + δ ^ 2 ≤ ε ^ 2 / 4 := by
    have h1 : δ ≤ ε ^ 2 / (4 * (2 * H + 1)) := by rw [hδ_def]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  have hMδ : 1 ≤ (H + 1) / δ := (one_le_div hδ0).2 (by linarith)
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.continuousAt_iff.1
    (continuousAt_const_rpow (a := (H + 1) / δ) (b := 0) (div_pos hM hδ0).ne') (ε / (2 * (H + 1)))
    (div_pos hε (by linarith))
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = min (r₀ / 2) (1 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ_def]; exact lt_min (by linarith) (by norm_num)
  have hκ1 : κ < 1 := by rw [hκ_def]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hκε : ((H + 1) / δ) ^ κ - 1 ≤ ε / (2 * (H + 1)) := by
    have hd : dist κ 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hκ0, hκ_def]
      exact (min_le_left _ _).trans_lt (by linarith)
    have := hr₀' hd
    simp only [Real.dist_eq, rpow_zero] at this
    linarith [(abs_lt.1 this).2]
  have hq'0 : 0 < (1 + ρ) * (1 - κ) := mul_pos hq0 (by linarith)
  have hq'q : (1 + ρ) * (1 - κ) < 1 + ρ := by nlinarith
  have hr0 : -ρ < 1 - (1 + ρ) * (1 - κ) := by linarith
  have hrpos : 0 < 1 - (1 + ρ) * (1 - κ) := by linarith
  have hfrac : 0 < -ρ / (1 - (1 + ρ) * (1 - κ)) := div_pos (by linarith) hrpos
  have hfrac1 : -ρ / (1 - (1 + ρ) * (1 - κ)) < 1 := (div_lt_one hrpos).2 hr0
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = √(√(-ρ / (1 - (1 + ρ) * (1 - κ)))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hfrac)
  have hs1 : s < 1 := by
    have h1 : √(-ρ / (1 - (1 + ρ) * (1 - κ))) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact hfrac1
    rw [hs_def, Real.sqrt_lt' one_pos, one_pow]
    exact h1
  have hs4 : -(s * (s * ((1 - (1 + ρ) * (1 - κ)) * s) * s)) = ρ := by
    have h1 : s ^ 2 = √(-ρ / (1 - (1 + ρ) * (1 - κ))) := by
      rw [hs_def]
      exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (√(-ρ / (1 - (1 + ρ) * (1 - κ)))) ^ 2 = -ρ / (1 - (1 + ρ) * (1 - κ)) :=
      Real.sq_sqrt hfrac.le
    have : s * (s * ((1 - (1 + ρ) * (1 - κ)) * s) * s) =
        (1 - (1 + ρ) * (1 - κ)) * (s ^ 2) ^ 2 := by ring
    rw [this, h1, h2, mul_div_assoc', mul_div_cancel_left₀ _ hrpos.ne']
    ring
  have ht : s * ((1 - (1 + ρ) * (1 - κ)) * s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs0.le (mul_nonneg hrpos.le hs0.le),
      mul_le_one_of_le_one hs1.le (mul_nonneg hrpos.le hs0.le)
      (mul_le_one_of_le_one (by linarith) hs0.le hs1.le)⟩
  refine ⟨s, δ, ⟨hs0, hs1⟩, ⟨hδ0, hδ1⟩, fun n h hh hhH ↦ ?_⟩
  have hexp : ρ / (1 + ρ) = 1 - 1 / (1 + ρ) := by
    rw [one_sub_div hq0.ne']
    ring
  rw [hexp]
  have hg : ∀ x, ornsteinUhlenbeck s h x ∈ Icc 0 H :=
    ornsteinUhlenbeck_mem_Icc_of_forall_mem_Icc hh hhH s
  have hgm : Measurable (ornsteinUhlenbeck s h) := measurable_ornsteinUhlenbeck hh s
  have hGm : Measurable fun x ↦ ornsteinUhlenbeck s h x + δ := hgm.add_const δ
  have hGc : ∀ x, ornsteinUhlenbeck s h x + δ ∈ Icc δ (H + 1) :=
    ornsteinUhlenbeck_add_mem_Icc hh hhH hδ1 s
  have hA := integral_mul_rpow_holderDualDensity_le hh hhH hq0 hq1.le (s := s) ⟨by linarith, hs1.le⟩
    ⟨hδ0, hδ1⟩
  have hB := integral_rpow_rpow_le hGm hδ0 hGc hq0 hκ0.le hκ1
  have hC := sq_rpow_integral_rpow_le hGm hδ0 hGc hq'0 (by linarith) ⟨hs0.le, hs1⟩
  have hD := integral_add_mul_ornsteinUhlenbeck_add_le hgm hg hδ0.le
    (r := -(s * ((1 - (1 + ρ) * (1 - κ)) * s))) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hE := integral_mul_ornsteinUhlenbeck_neg_eq hh (C := |0| + |H|)
    (fun z ↦ abs_le_of_mem_Icc' (hhH z)) ⟨hs0.le, hs1.le⟩ ht
  rw [hs4] at hE
  have ha : 0 ≤ ∫ x, h x * ornsteinUhlenbeck ρ h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_nonneg fun x ↦ mul_nonneg (hhH x).1 (ornsteinUhlenbeck_nonneg (fun z ↦ (hhH z).1) ρ x)
  set a := ∫ x, h x * ornsteinUhlenbeck ρ h x ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  set Y := (∫ z, (ornsteinUhlenbeck s h z + δ) ^ ((1 + ρ) * (1 - κ))
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / ((1 + ρ) * (1 - κ))) with hY_def
  have hY0 : 0 ≤ Y := rpow_nonneg (integral_nonneg fun z ↦
    rpow_nonneg (hδ0.le.trans (hGc z).1) _) _
  have hYM : Y ≤ H + 1 := by
    have hp : ∀ z, (ornsteinUhlenbeck s h z + δ) ^ ((1 + ρ) * (1 - κ)) ∈
        Icc 0 ((H + 1) ^ ((1 + ρ) * (1 - κ))) := fun z ↦
      ⟨rpow_nonneg (hδ0.le.trans (hGc z).1) _,
        rpow_le_rpow (hδ0.le.trans (hGc z).1) (hGc z).2 hq'0.le⟩
    have hZ := integral_mem_Icc_of_forall_mem_Icc (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
      ((hGm.pow_const _)) hp
    have := rpow_le_rpow hZ.1 hZ.2 (one_div_nonneg.2 hq'0.le)
    rwa [← rpow_mul hM.le, mul_one_div_cancel hq'0.ne', rpow_one] at this
  have hYa : Y ≤ √a + ε / 2 := by
    have h1 : Y ^ 2 ≤ a + ε ^ 2 / 4 := by linarith [hC, hD, hE, hδε]
    have hc : (0 : ℝ) ≤ √a + ε / 2 := add_nonneg (Real.sqrt_nonneg a) (by linarith)
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, mul_nonneg (Real.sqrt_nonneg a) hε.le]
  have hR1 : 1 ≤ ((H + 1) / δ) ^ κ := one_le_rpow hMδ hκ0.le
  have hRY : ((H + 1) / δ) ^ κ * Y ≤ Y + ε / 2 := by
    have h1 : (((H + 1) / δ) ^ κ - 1) * Y ≤ (((H + 1) / δ) ^ κ - 1) * (H + 1) :=
      mul_le_mul_of_nonneg_left hYM (by linarith)
    have h2 : (((H + 1) / δ) ^ κ - 1) * (H + 1) ≤ ε / (2 * (H + 1)) * (H + 1) :=
      mul_le_mul_of_nonneg_right hκε hM.le
    have h3 : ε / (2 * (H + 1)) * (H + 1) = ε / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
    nlinarith
  calc ∫ x, h x * holderDualDensity (1 + ρ) s δ h x ^ (1 - 1 / (1 + ρ))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ (∫ x, (ornsteinUhlenbeck s h x + δ) ^ (1 + ρ) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^
          (1 / (1 + ρ)) := hA
    _ ≤ ((H + 1) / δ) ^ κ * Y := hB
    _ ≤ Y + ε / 2 := hRY
    _ ≤ √a + ε := by linarith

end B0124
