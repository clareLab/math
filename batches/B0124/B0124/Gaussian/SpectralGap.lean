module

public import B0124.Partition.Borell
public import B0124.OrnsteinUhlenbeck.FrechetDerivative
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem le_sqrt_mul_sqrt_of_forall {a A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → 2 * a ≤ t * A + B / t) : a ≤ √A * √B := by
  set x := √A
  set y := √B
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxA : x ^ 2 = A := Real.sq_sqrt hA
  have hyB : y ^ 2 = B := Real.sq_sqrt hB
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (x + y + 1)
  have hδ : 0 < δ := by positivity
  have hxδ : 0 < x + δ := by positivity
  have hyδ : 0 < y + δ := by positivity
  have h1 := h ((y + δ) / (x + δ)) (by positivity)
  have h2 : (y + δ) / (x + δ) * A ≤ (y + δ) * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hxδ, ← hxA]
    nlinarith [mul_nonneg hyδ.le (mul_nonneg hx hδ.le)]
  have h3 : B / ((y + δ) / (x + δ)) ≤ y * (x + δ) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hyδ, ← hyB]
    nlinarith [mul_nonneg hxδ.le (mul_nonneg hy hδ.le)]
  have h4 : δ * (x + y + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith

theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  refine le_sqrt_mul_sqrt_of_forall (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) fun t ht ↦ ?_
  have hp : ∀ x, 2 * (f x * g x) ≤ t * f x ^ 2 + g x ^ 2 / t := by
    intro x
    have : t * f x ^ 2 + g x ^ 2 / t - 2 * (f x * g x) = (t * f x - g x) ^ 2 / t := by
      field_simp
      ring
    have : 0 ≤ (t * f x - g x) ^ 2 / t := by positivity
    linarith
  rw [← integral_const_mul, ← integral_const_mul, ← integral_div]
  rw [← integral_add (hf.const_mul t) (hg.div_const t)]
  exact integral_mono (hfg.const_mul 2) ((hf.const_mul t).add (hg.div_const t)) hp

theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  rw [abs_le]
  refine ⟨?_, integral_mul_le_sqrt_mul_sqrt hf hg hfg⟩
  have h := integral_mul_le_sqrt_mul_sqrt (f := fun x ↦ -f x) (by simpa using hf) hg
    (by simpa using hfg.neg)
  simp only [neg_mul, integral_neg, neg_sq] at h
  linarith

theorem linearGrowth_of_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) : LinearGrowth f := by
  refine ⟨hf, |M|, fun x ↦ ?_⟩
  have := norm_nonneg x
  have := abs_nonneg M
  nlinarith [hM x, le_abs_self M]

theorem abs_ornsteinUhlenbeck_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeck ρ f x| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (f := fun y ↦ f (ρ • x + √(1 - ρ ^ 2) • y)) (C := M)
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM _)
  unfold ornsteinUhlenbeck
  simpa [Real.norm_eq_abs] using h

theorem abs_ornsteinUhlenbeck_sub_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeck s f y - ornsteinUhlenbeck s f x| ≤ |s| / √(1 - s ^ 2) * ‖y - x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := ornsteinUhlenbeck s f)
    (f' := ornsteinUhlenbeckFDeriv s f) (s := univ)
    (fun z _ ↦ (hasFDerivAt_ornsteinUhlenbeck_of_abs_le_one hf hf1 hs z).hasFDerivWithinAt)
    (fun z _ ↦ norm_ornsteinUhlenbeckFDeriv_le hf hf1 hs z) convex_univ (mem_univ x) (mem_univ y)
  simpa [Real.norm_eq_abs] using h

theorem integral_mul_ornsteinUhlenbeck_le_mul_integral_norm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    (h0 : ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 2)) :
    ∫ x, f x * ornsteinUhlenbeck θ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      2 * θ * ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hθ' : θ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hlin := linearGrowth_of_abs_le hf hf1
  have hT := linearGrowth_of_abs_le (measurable_ornsteinUhlenbeck hf θ)
    (abs_ornsteinUhlenbeck_le hf1 θ)
  set c := ornsteinUhlenbeck θ f 0
  have hnorm : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) γ :=
    IsGaussian.integrable_id.norm
  have hsq : 1 / 2 ≤ √(1 - θ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith [hθ.1, hθ.2])]
    nlinarith [hθ.1, hθ.2]
  have hL : |θ| / √(1 - θ ^ 2) ≤ 2 * θ := by
    rw [abs_of_nonneg hθ.1, div_le_iff₀ (show 0 < √(1 - θ ^ 2) by linarith)]
    nlinarith [hθ.1]
  have hsplit : ∫ x, f x * ornsteinUhlenbeck θ f x ∂γ =
      ∫ x, f x * (ornsteinUhlenbeck θ f x - c) ∂γ := by
    have hc : ∫ x, f x * c ∂γ = 0 := by rw [integral_mul_const, h0, zero_mul]
    have hs : ∫ x, f x * (ornsteinUhlenbeck θ f x - c) ∂γ =
        ∫ x, f x * ornsteinUhlenbeck θ f x ∂γ - ∫ x, f x * c ∂γ := by
      simp_rw [mul_sub]
      exact integral_sub (hlin.integrable_mul hT) (hlin.integrable.mul_const c)
    rw [hs, hc, sub_zero]
  rw [hsplit, ← integral_const_mul]
  refine integral_mono ((hlin.integrable_mul (hT.sub (linearGrowth_const c)))) (hnorm.const_mul _)
    fun x ↦ ?_
  have h1 := abs_ornsteinUhlenbeck_sub_le hf hf1 hθ' 0 x
  rw [sub_zero] at h1
  calc f x * (ornsteinUhlenbeck θ f x - c) ≤ |f x| * |ornsteinUhlenbeck θ f x - c| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ 1 * (2 * θ * ‖x‖) := by
        refine mul_le_mul (hf1 x) (h1.trans ?_) (abs_nonneg _) zero_le_one
        exact mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    _ = 2 * θ * ‖x‖ := one_mul _

theorem sq_integral_mul_ornsteinUhlenbeck_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x * ornsteinUhlenbeck θ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      (∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
        ∫ x, f x * ornsteinUhlenbeck (θ * θ) f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hθ' : |θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
  have hT := linearGrowth_ornsteinUhlenbeck hf hθ'
  have h := integral_mul_le_sqrt_mul_sqrt (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (by simpa [sq] using hf.integrable_mul hf) (by simpa [sq] using hT.integrable_mul hT)
    (hf.integrable_mul hT)
  have h0 := integral_mul_ornsteinUhlenbeck_nonneg hf hθ
  rw [integral_mul_ornsteinUhlenbeck_eq_integral_sq hf hθ]
  calc _ ≤ (√(∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
        √(∫ x, ornsteinUhlenbeck θ f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)))) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem integral_mul_ornsteinUhlenbeck_le_of_abs_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    (h0 : ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ x, f x * ornsteinUhlenbeck θ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      θ * ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hlin := linearGrowth_of_abs_le hf hf1
  set κ : ℝ → ℝ := fun t ↦ ∫ x, f x * ornsteinUhlenbeck t f x ∂γ
  set K := ∫ x, f x ^ 2 ∂γ
  set E := ∫ x, ‖x‖ ∂γ
  have hE : 0 ≤ E := integral_nonneg fun _ ↦ norm_nonneg _
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ sq_nonneg _
  have hκ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ κ t := fun t ht ↦
    integral_mul_ornsteinUhlenbeck_nonneg hlin ht
  have hCS : ∀ t ∈ Icc (0 : ℝ) 1, κ t ^ 2 ≤ K * κ (t ^ 2) := by
    intro t ht
    rw [sq t]
    exact sq_integral_mul_ornsteinUhlenbeck_le hlin ht
  have hdec : ∀ t ∈ Icc (0 : ℝ) (1 / 2), κ t ≤ 2 * t * E := fun t ht ↦
    integral_mul_ornsteinUhlenbeck_le_mul_integral_norm hf hf1 h0 ht
  change κ θ ≤ θ * K
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · have h1 := hCS θ hθ
    rw [← hK0, zero_mul] at h1
    have : κ θ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    rw [this, ← hK0, mul_zero] at hcon
    exact lt_irrefl _ hcon
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h] at hcon
      have := hdec 0 ⟨le_rfl, by norm_num⟩
      simp only [zero_mul, mul_zero] at hcon this
      linarith
    · exact h
  have hθ1 : θ < 1 := by
    rcases eq_or_lt_of_le hθ.2 with h | h
    · rw [h] at hcon
      have : κ 1 = K := by
        simp only [κ, K, ornsteinUhlenbeck_one, sq]
      rw [this, one_mul] at hcon
      exact absurd hcon (lt_irrefl _)
    · exact h
  have hpow : ∀ k : ℕ, (κ θ / K) ^ (2 ^ k) ≤ κ (θ ^ (2 ^ k)) / K := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : θ ^ (2 ^ k) ∈ Icc (0 : ℝ) 1 :=
        ⟨pow_nonneg hθ.1 _, pow_le_one₀ hθ.1 hθ.2⟩
      have h1 := hCS _ hmem
      rw [← pow_mul, ← pow_succ] at h1
      have h2 : (κ (θ ^ 2 ^ k) / K) ^ 2 ≤ κ (θ ^ 2 ^ (k + 1)) / K := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hKpos]
        nlinarith
      calc (κ θ / K) ^ 2 ^ (k + 1) = ((κ θ / K) ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (κ (θ ^ 2 ^ k) / K) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (div_nonneg (hκ0 θ hθ) hK) _) ih 2
        _ ≤ _ := h2
  set q := κ θ / K / θ
  have hq : 1 < q := by
    rw [lt_div_iff₀ hθ0, one_mul, lt_div_iff₀ hKpos]
    linarith
  have hN : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev1 : ∀ᶠ k : ℕ in atTop, θ ^ (2 ^ k) ≤ 1 / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ1).comp hN).eventually
      (ge_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k : ℕ in atTop, 2 * E / K < q ^ (2 ^ k) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).comp hN).eventually (eventually_gt_atTop _)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hmem : θ ^ (2 ^ k) ∈ Icc (0 : ℝ) (1 / 2) := ⟨pow_nonneg hθ.1 _, hk1⟩
  have h3 := (hpow k).trans (div_le_div_of_nonneg_right (hdec _ hmem) hKpos.le)
  have h4 : κ θ / K = q * θ := by
    simp only [q]
    field_simp
  rw [h4, mul_pow] at h3
  have hθk : 0 < θ ^ 2 ^ k := pow_pos hθ0 _
  have h5 : q ^ 2 ^ k ≤ 2 * E / K := by
    rw [le_div_iff₀ hKpos]
    rw [le_div_iff₀ hKpos] at h3
    nlinarith
  linarith

theorem integral_mul_ornsteinUhlenbeck_le_of_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (h0 : ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ x, f x * ornsteinUhlenbeck θ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      θ * ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set c := |M| + 1
  have hc : 0 < c := by positivity
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c⁻¹ * f z
  have hg1 : ∀ z, |g z| ≤ 1 := by
    intro z
    simp only [g, abs_mul, abs_inv, abs_of_pos hc]
    rw [inv_mul_le_iff₀ hc, mul_one]
    linarith [hM z, le_abs_self M]
  have hg0 : ∫ x, g x ∂γ = 0 := by simp only [g, integral_const_mul, h0, mul_zero]
  have h : ∫ x, g x * ornsteinUhlenbeck θ g x ∂γ ≤ θ * ∫ x, g x ^ 2 ∂γ :=
    integral_mul_ornsteinUhlenbeck_le_of_abs_le_one (hf.const_mul _) hg1 hg0 hθ
  have hTg : ∀ x, ornsteinUhlenbeck θ g x = c⁻¹ * ornsteinUhlenbeck θ f x := fun x ↦
    ornsteinUhlenbeck_const_mul f θ c⁻¹ x
  simp_rw [hTg] at h
  have e1 : ∫ x, g x * (c⁻¹ * ornsteinUhlenbeck θ f x) ∂γ =
      c⁻¹ ^ 2 * ∫ x, f x * ornsteinUhlenbeck θ f x ∂γ := by
    rw [← integral_const_mul]
    congr 1
    ext x
    simp only [g]
    ring
  have e2 : ∫ x, g x ^ 2 ∂γ = c⁻¹ ^ 2 * ∫ x, f x ^ 2 ∂γ := by
    rw [← integral_const_mul]
    congr 1
    ext x
    simp only [g]
    ring
  rw [e1, e2, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem integral_mul_ornsteinUhlenbeck_le_abs_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (h0 : ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, f x * ornsteinUhlenbeck ρ f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      |ρ| * ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · rw [abs_of_nonneg hρ0]
    exact integral_mul_ornsteinUhlenbeck_le_of_abs_le hf hM h0 ⟨hρ0, hρ.2⟩
  set r := -ρ
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hρ.1]⟩
  set fn : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (-z)
  have hfn : Measurable fn := hf.comp measurable_neg
  have hMn : ∀ z, |fn z| ≤ M := fun z ↦ hM (-z)
  have hfn0 : ∫ x, fn x ∂γ = 0 := by rw [integral_comp_neg_stdGaussian hf, h0]
  have hfn2 : ∫ x, fn x ^ 2 ∂γ = ∫ x, f x ^ 2 ∂γ :=
    integral_comp_neg_stdGaussian (g := fun z ↦ f z ^ 2) (hf.pow_const 2)
  set s := √r
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hr.2⟩
  have hss : s * s = r := Real.mul_self_sqrt hr.1
  have hs' : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hlin := linearGrowth_of_abs_le hf hM
  have hlinn := linearGrowth_of_abs_le hfn hMn
  have hTf := linearGrowth_ornsteinUhlenbeck hlin hs'
  have hTfn := linearGrowth_ornsteinUhlenbeck hlinn hs'
  have hρr : ρ = -r := by simp [r]
  have e1 : ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ =
      ∫ x, ornsteinUhlenbeck s fn x * ornsteinUhlenbeck s f x ∂γ := by
    have : ∀ x, ornsteinUhlenbeck ρ f x = ornsteinUhlenbeck s (ornsteinUhlenbeck s fn) x := by
      intro x
      rw [hρr, ornsteinUhlenbeck_neg hf, ornsteinUhlenbeck_comp hlinn hs hs, hss]
    simp_rw [this]
    exact integral_mul_ornsteinUhlenbeck_comm hlin hTfn ⟨by linarith [hs.1], hs.2⟩
  have hCS := integral_mul_le_sqrt_mul_sqrt (μ := γ)
    (by simpa [sq] using hTfn.integrable_mul hTfn) (by simpa [sq] using hTf.integrable_mul hTf)
    (hTfn.integrable_mul hTf)
  have k1 : ∫ x, ornsteinUhlenbeck s fn x ^ 2 ∂γ ≤ r * ∫ x, f x ^ 2 ∂γ := by
    rw [← integral_mul_ornsteinUhlenbeck_eq_integral_sq hlinn hs, hss, ← hfn2]
    exact integral_mul_ornsteinUhlenbeck_le_of_abs_le hfn hMn hfn0 hr
  have k2 : ∫ x, ornsteinUhlenbeck s f x ^ 2 ∂γ ≤ r * ∫ x, f x ^ 2 ∂γ := by
    rw [← integral_mul_ornsteinUhlenbeck_eq_integral_sq hlin hs, hss]
    exact integral_mul_ornsteinUhlenbeck_le_of_abs_le hf hM h0 hr
  have hF : 0 ≤ r * ∫ x, f x ^ 2 ∂γ := mul_nonneg hr.1 (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [e1, abs_of_neg hρ0]
  calc _ ≤ _ := hCS
    _ ≤ √(r * ∫ x, f x ^ 2 ∂γ) * √(r * ∫ x, f x ^ 2 ∂γ) :=
        mul_le_mul (Real.sqrt_le_sqrt k1) (Real.sqrt_le_sqrt k2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = -ρ * ∫ x, f x ^ 2 ∂γ := Real.mul_self_sqrt hF

theorem map_fst_prod_stdGaussian :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))).map Prod.fst =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [Measure.map_fst_prod]
  simp

theorem integrable_comp_fst_stdGaussian {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ g p.1)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  rw [← map_fst_prod_stdGaussian] at hg
  exact hg.comp_measurable measurable_fst

theorem integral_comp_fst_stdGaussian {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) :
    ∫ p, g p.1 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ x, g x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  conv_rhs => rw [← map_fst_prod_stdGaussian]
  rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]

theorem integrable_comp_correlated {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin n)))) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have h := hg
  rw [← map_prod_add_stdGaussian hρ] at h
  exact h.comp_measurable (by fun_prop)

theorem integral_comp_correlated {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ x, g x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  conv_rhs => rw [← map_prod_add_stdGaussian (n := n) hρ]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

theorem integrable_mul_comp_correlated {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hgm : Measurable g)
    (hhm : Measurable h)
    (hg : Integrable (fun x ↦ g x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hh : Integrable (fun x ↦ h x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g p.1 * h (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have h1 := integrable_comp_fst_stdGaussian hg
  have h2 := integrable_comp_correlated hh hρ
  refine ((h1.add h2).div_const 2).mono'
    ((hgm.comp measurable_fst).mul (hhm.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|g p.1| - |h (ρ • p.1 + √(1 - ρ ^ 2) • p.2)|), sq_abs (g p.1),
    sq_abs (h (ρ • p.1 + √(1 - ρ ^ 2) • p.2))]

theorem abs_integral_mul_comp_correlated_le {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgm : Measurable g) (hhm : Measurable h)
    (hg : Integrable (fun x ↦ g x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hh : Integrable (fun x ↦ h x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    |∫ p, g p.1 * h (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))| ≤
      √(∫ x, g x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
        √(∫ x, h x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := abs_integral_mul_le_sqrt_mul_sqrt
    (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ g p.1)
    (g := fun p ↦ h (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (integrable_comp_fst_stdGaussian hg)
    (integrable_comp_correlated hh hρ)
    (integrable_mul_comp_correlated hgm hhm hg hh hρ)
  rwa [integral_comp_fst_stdGaussian (g := fun x ↦ g x ^ 2) (hgm.pow_const 2),
    integral_comp_correlated (g := fun x ↦ h x ^ 2) (hhm.pow_const 2) hρ] at h1

theorem abs_clamp_le {N a : ℝ} (hN : 0 ≤ N) :
    |max (-N) (min N a)| ≤ |a| ∧ |a - max (-N) (min N a)| ≤ |a| ∧ |max (-N) (min N a)| ≤ N := by
  rcases le_total 0 a with ha | ha
  · have h1 : min N a ≤ a := min_le_right _ _
    have h2 : 0 ≤ min N a := le_min hN ha
    have h4 : min N a ≤ N := min_le_left _ _
    rw [max_eq_right (by linarith), abs_of_nonneg ha, abs_of_nonneg h2]
    exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩, h4⟩
  · rw [min_eq_right (by linarith), abs_of_nonpos ha]
    have h2 : a ≤ max (-N) a := le_max_right _ _
    have h3 : max (-N) a ≤ 0 := max_le (by linarith) ha
    have h5 : -N ≤ max (-N) a := le_max_left _ _
    rw [abs_of_nonpos h3]
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

theorem eventually_clamp_eq (a : ℝ) :
    ∀ᶠ N : ℕ in atTop, max (-(N : ℝ)) (min (N : ℝ) a) = a := by
  filter_upwards [eventually_ge_atTop ⌈|a|⌉₊] with N hN
  have h : |a| ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
  rw [min_eq_right (le_trans (le_abs_self a) h), max_eq_right (by linarith [neg_abs_le a])]

theorem integral_mul_comp_correlated_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f)
    (hf : Integrable (fun x ↦ f x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (h0 : ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, f p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      |ρ| * ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set F := ∫ x, f x ^ 2 ∂γ
  have hF0 : 0 ≤ F := integral_nonneg fun _ ↦ sq_nonneg _
  have hf1 : Integrable f γ := ((integrable_const 1).add hf).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      nlinarith [sq_abs (f x), abs_nonneg (f x), sq_nonneg (|f x| - 1)])
  set cl : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x ↦ max (-(N : ℝ)) (min (N : ℝ) (f x))
  have hclm : ∀ N, Measurable (cl N) := fun N ↦ measurable_const.max (measurable_const.min hfm)
  have hclb : ∀ N x, |cl N x| ≤ |f x| ∧ |f x - cl N x| ≤ |f x| ∧ |cl N x| ≤ N :=
    fun N x ↦ abs_clamp_le (Nat.cast_nonneg N)
  set c : ℕ → ℝ := fun N ↦ ∫ x, cl N x ∂γ
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x ↦ cl N x - c N
  set e : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x ↦ f x - g N x
  have hgm : ∀ N, Measurable (g N) := fun N ↦ (hclm N).sub_const _
  have hem : ∀ N, Measurable (e N) := fun N ↦ hfm.sub (hgm N)
  have hgb : ∀ N x, |g N x| ≤ N + |c N| := fun N x ↦
    (abs_sub _ _).trans (by linarith [(hclb N x).2.2])
  have hcl1 : ∀ N, Integrable (cl N) γ := fun N ↦
    (linearGrowth_of_abs_le (hclm N) (fun x ↦ (hclb N x).2.2)).integrable
  have hg2 : ∀ N, Integrable (fun x ↦ g N x ^ 2) γ := fun N ↦ by
    have h := linearGrowth_of_abs_le (hgm N) (hgb N)
    simpa [sq] using h.integrable_mul h
  have hg0 : ∀ N, ∫ x, g N x ∂γ = 0 := fun N ↦ by
    simp only [g]
    rw [integral_sub (hcl1 N) (integrable_const _), integral_const]
    simp [c]
  have hgF : ∀ N, ∫ x, g N x ^ 2 ∂γ ≤ F := by
    intro N
    have hcl2 : Integrable (fun x ↦ cl N x ^ 2) γ := by
      have h := linearGrowth_of_abs_le (hclm N) (fun x ↦ (hclb N x).2.2)
      simpa [sq] using h.integrable_mul h
    have e1 : ∫ x, g N x ^ 2 ∂γ = ∫ x, cl N x ^ 2 ∂γ - c N ^ 2 := by
      have : ∀ x, g N x ^ 2 = cl N x ^ 2 - 2 * c N * cl N x + c N ^ 2 := fun x ↦ by
        simp only [g]
        ring
      simp_rw [this]
      rw [integral_add (f := fun x ↦ cl N x ^ 2 - 2 * c N * cl N x)
          (hcl2.sub ((hcl1 N).const_mul _)) (integrable_const _),
        integral_sub (f := fun x ↦ cl N x ^ 2) hcl2 ((hcl1 N).const_mul _), integral_const_mul,
        integral_const]
      simp only [c, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [e1]
    have : ∫ x, cl N x ^ 2 ∂γ ≤ F := integral_mono hcl2 hf fun x ↦ by
      have := (hclb N x).1
      nlinarith [sq_abs (cl N x), sq_abs (f x), abs_nonneg (cl N x)]
    nlinarith [sq_nonneg (c N)]
  have he2 : ∀ N, Integrable (fun x ↦ e N x ^ 2) γ := fun N ↦
    ((hf.const_mul 2).add ((hg2 N).const_mul 2)).mono' ((hem N).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [e, Pi.add_apply]
        nlinarith [sq_nonneg (f x + g N x)])
  set Ee : ℕ → ℝ := fun N ↦ ∫ x, e N x ^ 2 ∂γ
  have hEe0 : ∀ N, 0 ≤ Ee N := fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hlim1 : Tendsto (fun N ↦ ∫ x, (f x - cl N x) ^ 2 ∂γ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := γ)
      (F := fun N x ↦ (f x - cl N x) ^ 2) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ f x ^ 2)
      (fun N ↦ (hfm.sub (hclm N)).pow_const 2 |>.aestronglyMeasurable) hf
      (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := (hclb N x).2.1
        nlinarith [sq_abs (f x - cl N x), sq_abs (f x), abs_nonneg (f x - cl N x)])
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_clamp_eq (f x)] with N hN
        simp only [cl, hN, sub_self]
        norm_num))
    simpa using h
  have hlim2 : Tendsto c atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := γ) (F := cl) (f := f)
      (fun x ↦ |f x|) (fun N ↦ (hclm N).aestronglyMeasurable) hf1.abs
      (fun N ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hclb N x).1)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_clamp_eq (f x)] with N hN
        simp only [cl, hN]))
    rwa [h0] at h
  have hEe : Tendsto Ee atTop (𝓝 0) := by
    have hu : Tendsto (fun N ↦ 2 * ∫ x, (f x - cl N x) ^ 2 ∂γ + 2 * c N ^ 2) atTop (𝓝 0) := by
      have := (hlim1.const_mul 2).add ((hlim2.pow 2).const_mul 2)
      simpa using this
    refine squeeze_zero hEe0 (fun N ↦ ?_) hu
    have hd : Integrable (fun x ↦ (f x - cl N x) ^ 2) γ :=
      (hf.const_mul 2 |>.add ((linearGrowth_of_abs_le (hclm N)
        (fun x ↦ (hclb N x).2.2)).integrable_mul (linearGrowth_of_abs_le (hclm N)
        (fun x ↦ (hclb N x).2.2)) |>.const_mul 2)).mono'
        ((hfm.sub (hclm N)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (f x + cl N x)])
    have : ∀ x, e N x ^ 2 ≤ 2 * (f x - cl N x) ^ 2 + 2 * c N ^ 2 := fun x ↦ by
      simp only [e, g]
      nlinarith [sq_nonneg (f x - cl N x - c N)]
    calc Ee N ≤ ∫ x, (2 * (f x - cl N x) ^ 2 + 2 * c N ^ 2) ∂γ :=
          integral_mono (he2 N) ((hd.const_mul 2).add (integrable_const _)) this
      _ = _ := by
          rw [integral_add (hd.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const]
          simp
  have hbound : ∀ N, ∫ p, f p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ ≤
      |ρ| * F + (2 * (√(Ee N) * √F) + Ee N) := by
    intro N
    have hpt : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        f p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) =
        g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) +
        f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) +
        e N p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        e N p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) := fun p ↦ by
      simp only [e]
      ring
    have i1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (γ.prod γ) :=
      integrable_mul_comp_correlated (hgm N) (hgm N) (hg2 N) (hg2 N) hρ
    have i2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (γ.prod γ) :=
      integrable_mul_comp_correlated hfm (hem N) hf (he2 N) hρ
    have i3 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        e N p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (γ.prod γ) :=
      integrable_mul_comp_correlated (hem N) hfm (he2 N) hf hρ
    have i4 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        e N p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (γ.prod γ) :=
      integrable_mul_comp_correlated (hem N) (hem N) (he2 N) (he2 N) hρ
    have s : ∫ p, f p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ =
        ∫ p, g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ +
        ∫ p, f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ +
        ∫ p, e N p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ -
        ∫ p, e N p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ := by
      simp_rw [hpt]
      rw [integral_sub (f := fun p ↦ g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) +
          f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) +
          e N p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) ((i1.add i2).add i3) i4,
        integral_add (f := fun p ↦ g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) +
          f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (i1.add i2) i3, integral_add i1 i2]
    have b1 : ∫ p, g N p.1 * g N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ ≤ |ρ| * F := by
      have hl := linearGrowth_of_abs_le (hgm N) (hgb N)
      rw [← integral_mul_ornsteinUhlenbeck_eq hl hl hρ]
      exact (integral_mul_ornsteinUhlenbeck_le_abs_mul (hgm N) (hgb N) (hg0 N) hρ).trans
        (mul_le_mul_of_nonneg_left (hgF N) (abs_nonneg ρ))
    have b2 : |∫ p, f p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ| ≤ √F * √(Ee N) :=
      abs_integral_mul_comp_correlated_le hfm (hem N) hf (he2 N) hρ
    have b3 : |∫ p, e N p.1 * f (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ| ≤ √(Ee N) * √F :=
      abs_integral_mul_comp_correlated_le (hem N) hfm (he2 N) hf hρ
    have b4 : |∫ p, e N p.1 * e N (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂γ.prod γ| ≤
        √(Ee N) * √(Ee N) :=
      abs_integral_mul_comp_correlated_le (hem N) (hem N) (he2 N) (he2 N) hρ
    rw [Real.mul_self_sqrt (hEe0 N)] at b4
    rw [s]
    have := abs_le.1 b2
    have := abs_le.1 b3
    have := abs_le.1 b4
    nlinarith
  have hu : Tendsto (fun N ↦ |ρ| * F + (2 * (√(Ee N) * √F) + Ee N)) atTop
      (𝓝 (|ρ| * F + (2 * (√0 * √F) + 0))) :=
    tendsto_const_nhds.add (((((Real.continuous_sqrt.tendsto 0).comp hEe).mul
      tendsto_const_nhds).const_mul 2).add hEe)
  rw [Real.sqrt_zero, zero_mul, mul_zero, add_zero, add_zero] at hu
  exact ge_of_tendsto' hu hbound

end B0124
