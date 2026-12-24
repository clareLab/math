module

public import B0049.Comparison.Mem
public import B0049.Gaussian.Radial
public import B0049.Cone.General
public import B0049.OneDim.TruncNormal
public import B0049.OneDim.Constants
public import B0049.OneDim.Jensen

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

theorem mul_moment_two_le {g : ℝ → ℝ} (hg : LogConcaveOn univ g) (hg1 : ∀ t, g t ≤ 1)
    (hZ : 0 < ∫ t, phi t * g t) :
    (∫ t, phi t * g t) * ∫ t, t ^ 2 * (phi t * g t) ≤
      (∫ t, t * (phi t * g t)) ^ 2 + (∫ t, phi t * g t) ^ 2 := by
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hint := integrable_pow_mul_phi_mul hg.measurable hg0 hg1
  have i0 : Integrable (fun t ↦ phi t * g t) := by simpa using hint 0
  have i1 : Integrable (fun t ↦ t * (phi t * g t)) := by simpa using hint 1
  have h := variance_le_of_logConcave hg hg1 hZ
  set Z := ∫ t, phi t * g t
  set m1 := ∫ t, t * (phi t * g t)
  set m2 := ∫ t, t ^ 2 * (phi t * g t)
  set μ := m1 / Z
  have hμ : μ * Z = m1 := div_mul_cancel₀ m1 hZ.ne'
  have hexp : ∫ t, (t - μ) ^ 2 * (phi t * g t) = m2 - 2 * μ * m1 + μ ^ 2 * Z := by
    calc ∫ t, (t - μ) ^ 2 * (phi t * g t)
        = ∫ t, (t ^ 2 * (phi t * g t) - 2 * μ * (t * (phi t * g t)) +
            μ ^ 2 * (phi t * g t)) :=
          integral_congr_ae (ae_of_all _ fun t ↦ by beta_reduce; ring)
      _ = m2 - 2 * μ * m1 + μ ^ 2 * Z := by
          have hAB : Integrable (fun t ↦ t ^ 2 * (phi t * g t) - 2 * μ * (t * (phi t * g t))) :=
            (hint 2).sub (i1.const_mul _)
          have hC : Integrable (fun t ↦ μ ^ 2 * (phi t * g t)) := i0.const_mul _
          rw [integral_add hAB hC, integral_sub (hint 2) (i1.const_mul _), integral_const_mul,
            integral_const_mul]
  rw [hexp] at h
  have e : Z * (m2 - 2 * μ * m1 + μ ^ 2 * Z) = Z * m2 - m1 ^ 2 := by
    linear_combination (μ * Z - m1) * hμ
  have h' := mul_le_mul_of_nonneg_left h hZ.le
  rw [e] at h'
  nlinarith [h']

theorem mul_moment_two_le_of_neg {g : ℝ → ℝ} (hg : LogConcaveOn univ g) (hg1 : ∀ t, g t ≤ 1)
    (hgneg : ∀ t, t < 0 → g t = 0) (hZ : 0 < ∫ t, phi t * g t) :
    (∫ t, phi t * g t) * ∫ t, t ^ 2 * (phi t * g t) ≤ 2 * (∫ t, t * (phi t * g t)) ^ 2 := by
  have h := (second_moment_le_of_logConcave hg hg1 hgneg hZ).2
  set Z := ∫ t, phi t * g t
  set m1 := ∫ t, t * (phi t * g t)
  set m2 := ∫ t, t ^ 2 * (phi t * g t)
  have hμ : m1 / Z * Z = m1 := div_mul_cancel₀ m1 hZ.ne'
  have e : Z * (2 * (m1 / Z) ^ 2 * Z) = 2 * m1 ^ 2 := by
    linear_combination (2 * (m1 / Z * Z + m1)) * hμ
  calc Z * m2 ≤ Z * (2 * (m1 / Z) ^ 2 * Z) := mul_le_mul_of_nonneg_left h hZ.le
    _ = 2 * m1 ^ 2 := e

theorem integrable_pow_mul_phi_comp (k : ℕ) {β : ℝ} (hβ : β ≠ 0) (l : ℝ) :
    Integrable (fun t ↦ t ^ k * phi (β⁻¹ * t - l)) := by
  have h0 : Integrable (fun u ↦ (β * (u + l)) ^ k * phi u) := by
    refine (integrable_finsetSum (Finset.range (k + 1)) fun m _ ↦
      (integrable_pow_mul_phi m).const_mul (β ^ k * (l ^ (k - m) * (k.choose m : ℝ)))).congr
      (ae_of_all _ fun u ↦ ?_)
    simp only
    rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have h1 := (h0.comp_sub_right l).comp_mul_left' (inv_ne_zero hβ)
  refine h1.congr (ae_of_all _ fun t ↦ ?_)
  simp only [sub_add_cancel, mul_inv_cancel_left₀ hβ]

theorem integral_Ioi_pow_mul_phi_comp (k : ℕ) {β : ℝ} (hβ : 0 < β) (l : ℝ) :
    ∫ t in Ioi 0, t ^ k * phi (β⁻¹ * t - l) =
      β ^ (k + 1) * ∫ s in Ioi 0, s ^ k * phi (s - l) := by
  have h := integral_comp_mul_left_Ioi (fun s ↦ (β * s) ^ k * phi (s - l)) 0 (inv_pos.2 hβ)
  simp only [mul_inv_cancel_left₀ hβ.ne', mul_zero, inv_inv, smul_eq_mul] at h
  rw [h]
  simp_rw [mul_pow, mul_assoc]
  rw [integral_const_mul]
  ring

theorem moment_two_le_truncMean {g : ℝ → ℝ} (hg : LogConcaveOn univ g) (hg1 : ∀ t, g t ≤ 1)
    (hgneg : ∀ t, t < 0 → g t = 0) {Z β l : ℝ} (hZ0 : 0 < Z) (hZ : ∫ t, phi t * g t = Z)
    (hβ : 1 ≤ β) (hm1 : ∫ t, t * (phi t * g t) = β * Z) (hl : truncMean l = 1) :
    ∫ t, t ^ 2 * (phi t * g t) ≤ β ^ 2 * (1 + l) * Z := by
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hint := integrable_pow_mul_phi_mul hg.measurable hg0 hg1
  have hR := integral_eq_Ioi_of_neg hgneg
  have hR0 : ∫ t in Ioi 0, phi t * g t = Z := by
    have h := hR (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [← h, hZ]
  have hR1 : ∫ t in Ioi 0, t * (phi t * g t) = β * Z := by
    rw [← hR (fun t ↦ t), hm1]
  have hR2 : ∫ t, t ^ 2 * (phi t * g t) = ∫ t in Ioi 0, t ^ 2 * (phi t * g t) :=
    hR (fun t ↦ t ^ 2)
  have hβ0 : 0 < β := by linarith
  have hT := tail_pos (-l)
  have hβT : 0 < β * tail (-l) := mul_pos hβ0 hT
  have hβne := hβ0.ne'
  have hTne := hT.ne'
  have hZne := hZ0.ne'
  set ρ : ℝ → ℝ := fun t ↦ phi (β⁻¹ * t - l) / (β * tail (-l)) with hρdef
  set ψ : ℝ → ℝ := fun t ↦ -(1 - β⁻¹ ^ 2) * t ^ 2 / 2 - l * β⁻¹ * t + l ^ 2 / 2 with hψdef
  set q : ℝ → ℝ := fun t ↦ β * tail (-l) / Z * (exp (ψ t) * g t) with hqdef
  have hqρ : ∀ t, q t * ρ t = phi t * g t / Z := by
    intro t
    have e : exp (ψ t) * phi (β⁻¹ * t - l) = phi t := by
      simp only [phi]
      rw [mul_left_comm, ← exp_add]
      congr 2
      simp only [hψdef]
      ring
    simp only [hqdef, hρdef]
    rw [← e]
    field_simp
  have hρpos : ∀ t ∈ Ioi (0 : ℝ), 0 < ρ t := fun t _ ↦ div_pos (phi_pos _) hβT
  have hbinv : 0 ≤ 1 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
    have h2 : 0 ≤ β⁻¹ := inv_nonneg.2 hβ0.le
    have h3 : β⁻¹ ^ 2 ≤ 1 := pow_le_one₀ h2 h1
    linarith
  have hψc : LogConcaveOn univ (fun t ↦ exp (ψ t)) := by
    refine logConcaveOn_exp fun x _ y _ a ha0 ha1 ↦ ?_
    simp only [hψdef, smul_eq_mul]
    have h1 : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by
      have := mul_pos ha0 (sub_pos.2 ha1)
      positivity
    nlinarith [mul_nonneg hbinv h1]
  have hqlc : LogConcaveOn (Ioi 0) q :=
    ((hψc.mul hg).const_mul (div_nonneg hβT.le hZ0.le)).mono (subset_univ _)
  have hρk : ∀ k : ℕ, IntegrableOn (fun t ↦ t ^ k * ρ t) (Ioi 0) := fun k ↦
    IntegrableOn.congr_fun
      (((integrable_pow_mul_phi_comp k hβne l).div_const (β * tail (-l))).integrableOn)
      (fun t _ ↦ by simp only [hρdef]; ring) measurableSet_Ioi
  have hρm : ∀ k : ℕ, ∫ t in Ioi 0, t ^ k * ρ t =
      β ^ (k + 1) / (β * tail (-l)) * ∫ s in Ioi 0, s ^ k * phi (s - l) := by
    intro k
    have e : ∀ t, t ^ k * ρ t = t ^ k * phi (β⁻¹ * t - l) / (β * tail (-l)) := fun t ↦ by
      simp only [hρdef]
      ring
    simp_rw [e]
    rw [integral_div, integral_Ioi_pow_mul_phi_comp k hβ0 l]
    ring
  have hρ0 : ∫ t in Ioi 0, ρ t = 1 := by
    have h := hρm 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h
    rw [h, integral_Ioi_shift_phi, div_mul_eq_mul_div, div_eq_one_iff_eq hβT.ne']
  have hρ1 : ∫ t in Ioi 0, t * ρ t = β := by
    have h := hρm 1
    simp only [pow_one] at h
    rw [h, integral_Ioi_mul_shift_phi, hl, mul_one, div_mul_eq_mul_div, div_eq_iff hβT.ne']
    ring
  have hρ2 : ∫ t in Ioi 0, t ^ 2 * ρ t = β ^ 2 * (1 + l) := by
    rw [hρm 2, integral_Ioi_sq_shift_phi, hl, mul_one, div_mul_eq_mul_div, div_eq_iff hβT.ne']
    ring
  have hcr := single_crossing_of_logConcave (I := Ioi 0) ordConnected_Ioi (ρ := ρ) (q := q)
    (H := fun t ↦ t ^ 2) hρpos hqlc
    ((convexOn_pow 2).subset Ioi_subset_Ici_self (convex_Ioi 0))
    (IntegrableOn.congr_fun (hρk 0) (fun t _ ↦ by simp) measurableSet_Ioi)
    (IntegrableOn.congr_fun ((hint 0).div_const Z).integrableOn
      (fun t _ ↦ by simp only [hqρ, pow_zero, one_mul]) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hρk 1) (fun t _ ↦ by simp) measurableSet_Ioi)
    (IntegrableOn.congr_fun ((hint 1).div_const Z).integrableOn
      (fun t _ ↦ by simp only [hqρ, pow_one]; ring) measurableSet_Ioi)
    (hρk 2)
    (IntegrableOn.congr_fun ((hint 2).div_const Z).integrableOn
      (fun t _ ↦ by simp only [hqρ]; ring) measurableSet_Ioi)
    (by rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hqρ t), integral_div, hR0,
      div_self hZne, hρ0])
    (Or.inl (by
      rw [hρ1, setIntegral_congr_fun measurableSet_Ioi
        (g := fun t ↦ t * (phi t * g t) / Z) (fun t _ ↦ by simp only [hqρ]; ring),
        integral_div, hR1, mul_div_assoc, div_self hZne, mul_one]))
  beta_reduce at hcr
  have e2 : ∫ t in Ioi 0, t ^ 2 * (q t * ρ t) = (∫ t, t ^ 2 * (phi t * g t)) / Z := by
    rw [hR2, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [hqρ]; ring
  rw [e2, hρ2, div_le_iff₀ hZ0] at hcr
  exact hcr

theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hz : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hf).1 hA0.symm
    have hB : ∫ x, f x * g x ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hz.mono fun x hx ↦ ?_)
      have : f x = 0 := by simpa using hx
      simp [this]
    rw [hB, ← hA0]
    simp
  · set A := ∫ x, f x ^ 2 ∂μ
    set B := ∫ x, f x * g x ∂μ
    set C := ∫ x, g x ^ 2 ∂μ
    have h0 : 0 ≤ ∫ x, (A * g x - B * f x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∫ x, (A * g x - B * f x) ^ 2 ∂μ = A ^ 2 * C - 2 * A * B * B + B ^ 2 * A := by
      calc ∫ x, (A * g x - B * f x) ^ 2 ∂μ
          = ∫ x, (A ^ 2 * g x ^ 2 - 2 * A * B * (f x * g x) + B ^ 2 * f x ^ 2) ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by beta_reduce; ring)
        _ = A ^ 2 * C - 2 * A * B * B + B ^ 2 * A := by
            rw [integral_add (show Integrable (fun x ↦ A ^ 2 * g x ^ 2 -
                2 * A * B * (f x * g x)) μ from (hg.const_mul _).sub (hfg.const_mul _))
                (hf.const_mul _),
              integral_sub (hg.const_mul _) (hfg.const_mul _), integral_const_mul,
              integral_const_mul, integral_const_mul]
    rw [hexp] at h0
    have h1 : 0 ≤ A * (A * C - B ^ 2) := by nlinarith
    nlinarith [(mul_nonneg_iff_of_pos_left hApos).1 h1]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem integrable_inner_stdGaussian (a : H) :
    Integrable (fun y ↦ ⟪a, y⟫) (stdGaussian H) := by
  simpa using integrable_inner_pow a 1

theorem integrable_inner_mul_inner (a b : H) :
    Integrable (fun y ↦ ⟪a, y⟫ * ⟪b, y⟫) (stdGaussian H) := by
  refine ((integrable_inner_pow a 2).add (integrable_inner_pow b 2)).mono'
    ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|⟪a, y⟫| - |⟪b, y⟫|), sq_abs ⟪a, y⟫, sq_abs ⟪b, y⟫]

theorem measure_le_norm_setIntegral {F : Set H} (hFc : IsClosed F) (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) (ha : 0 < stdGaussian H F) {e₁ e₂ : H}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) (hp₁ : ∀ y ∈ F, 0 ≤ ⟪e₁, y⟫)
    (hp₂ : ∀ y ∈ F, 0 ≤ ⟪e₂, y⟫) :
    (stdGaussian H F).toReal ≤ ‖∫ y in F, y ∂stdGaussian H‖ := by
  classical
  have hFm : MeasurableSet F := hFc.measurableSet
  have hM0' : 0 < (stdGaussian H F).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hcone : ∀ y ∈ F, ∀ t : ℝ, 0 < t → t • y ∈ F := fun y hy t ht ↦ hFcone y hy t ht.le
  have hrad := setIntegral_norm_sq_cone hFm hcone
  have hid : Integrable (fun y : H ↦ y) ((stdGaussian H).restrict F) :=
    (IsGaussian.integrable_id (μ := stdGaussian H)).integrableOn
  obtain ⟨M0, hM0def⟩ : ∃ M0, (stdGaussian H F).toReal = M0 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, ∫ y in F, y ∂stdGaussian H = b := ⟨_, rfl⟩
  rw [hM0def] at hM0' hrad ⊢
  rw [hbdef]
  have hinner : ∀ x : H, ∫ y in F, ⟪x, y⟫ ∂stdGaussian H = ⟪x, b⟫ := fun x ↦ by
    rw [integral_inner hid x, hbdef]
  have hgen : ∀ x : H, ‖x‖ = 1 →
      M0 = ∫ t, phi t * sectionMass F x t ∧
      ⟪x, b⟫ = ∫ t, t * (phi t * sectionMass F x t) ∧
      ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H = ∫ t, t ^ 2 * (phi t * sectionMass F x t) := by
    intro x hx
    refine ⟨?_, ?_, section_moments hFc hx 2⟩
    · rw [← hM0def]
      exact section_mass hFc hx
    · rw [← hinner]
      have h := section_moments hFc hx 1
      simp only [pow_one] at h
      exact h
  have hvar : ∀ x : H, ‖x‖ = 1 →
      M0 * ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H ≤ ⟪x, b⟫ ^ 2 + M0 ^ 2 := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := hgen x hx
    have hpos := hM0'
    rw [h2, h1, h0]
    rw [h0] at hpos
    exact mul_moment_two_le (logConcave_sectionMass hFconv hFc x) (sectionMass_le_one F x) hpos
  have hspec : ∀ x : H, ‖x‖ = 1 → (∀ y ∈ F, 0 ≤ ⟪x, y⟫) →
      M0 * ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H ≤ 2 * ⟪x, b⟫ ^ 2 := by
    intro x hx hpos
    obtain ⟨h0, h1, h2⟩ := hgen x hx
    have hZ := hM0'
    rw [h2, h1, h0]
    rw [h0] at hZ
    exact mul_moment_two_le_of_neg (logConcave_sectionMass hFconv hFc x)
      (sectionMass_le_one F x) (fun t ht ↦ sectionMass_neg hx hpos ht) hZ
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq, h₁] at h₁₂
    norm_num at h₁₂
  have hon : Orthonormal ℝ ((↑) : ({e₁, e₂} : Set H) → H) := by
    rw [orthonormal_subtype_iff_ite]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [h₁]
    · simp [hne, h₁₂]
    · rw [real_inner_comm, h₁₂]
      simp [hne.symm]
    · simp [h₂]
  obtain ⟨u, B, hsub, hB⟩ := hon.exists_orthonormalBasis_extension
  have hunit : ∀ x ∈ u, ‖x‖ = 1 := fun x hx ↦ by
    have := B.orthonormal.1 ⟨x, hx⟩
    rwa [hB] at this
  have hsum : ∀ y : H, ∑ x ∈ u, ⟪x, y⟫ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    rw [← B.sum_sq_inner_right y, hB]
    exact (Finset.sum_coe_sort u (fun x ↦ ⟪x, y⟫ ^ 2)).symm
  have hk : (Module.finrank ℝ H : ℝ) = u.card := by
    rw [Module.finrank_eq_card_basis B.toBasis, Fintype.card_coe]
  have hA : ∑ x ∈ u, ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H = u.card * M0 := by
    rw [← integral_finsetSum u fun x _ ↦ (integrable_inner_pow x 2).integrableOn]
    simp_rw [hsum]
    rw [hrad, hk]
  have hS : ({e₁, e₂} : Finset H) ⊆ u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_coe.1 (hsub ?_)
    rcases hx with rfl | rfl <;> simp
  have hsplit : ∀ f : H → ℝ, ∑ x ∈ u, f x = ∑ x ∈ u \ {e₁, e₂}, f x + (f e₁ + f e₂) :=
    fun f ↦ by rw [← Finset.sum_sdiff hS, Finset.sum_pair hne]
  have hcard : (((u \ {e₁, e₂}).card : ℕ) : ℝ) + 2 = u.card := by
    have := Finset.card_sdiff_add_card_eq_card hS
    rw [Finset.card_pair_eq_two_iff.2 hne] at this
    exact_mod_cast this
  have hrest : M0 * ∑ x ∈ u \ {e₁, e₂}, ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H ≤
      ∑ x ∈ u \ {e₁, e₂}, ⟪x, b⟫ ^ 2 + ((u \ {e₁, e₂}).card : ℝ) * M0 ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ u \ {e₁, e₂}, M0 * ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H
        ≤ ∑ x ∈ u \ {e₁, e₂}, (⟪x, b⟫ ^ 2 + M0 ^ 2) :=
          Finset.sum_le_sum fun x hx ↦ hvar x (hunit x (Finset.mem_sdiff.1 hx).1)
      _ = ∑ x ∈ u \ {e₁, e₂}, ⟪x, b⟫ ^ 2 + ((u \ {e₁, e₂}).card : ℝ) * M0 ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hs₁ := hspec e₁ h₁ hp₁
  have hs₂ := hspec e₂ h₂ hp₂
  have htot : M0 * (u.card * M0) = M0 * ∑ x ∈ u, ∫ y in F, ⟪x, y⟫ ^ 2 ∂stdGaussian H := by
    rw [hA]
  rw [hsplit, ← hcard] at htot
  have hbsum := hsum b
  rw [hsplit] at hbsum
  have hrest0 : 0 ≤ ∑ x ∈ u \ {e₁, e₂}, ⟪x, b⟫ ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hfin : M0 ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg b]

theorem mills_comparison_of_notMem {F : Set H} (hFc : IsClosed F)
    (hFconv : Convex ℝ F) (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < √(π / 2)) (ha : 0 < stdGaussian H F) (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫)
    (hb' : stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0) (hvF : v ∉ F)
    (hfoc : ∀ z : H, ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H = 0) :
    ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H ≤
      (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
  have hFm : MeasurableSet F := hFc.measurableSet
  have hall0 : ¬ ∀ y ∈ F, ⟪v, y⟫ = 0 := by
    intro hall
    have hset : {y ∈ F | ⟪v, y⟫ = 0} = F := by
      ext y
      simp only [mem_sep_iff, and_iff_left_iff_imp]
      exact hall y
    rw [hset] at hb'
    exact ha.ne' hb'
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hall0 fun y _ ↦ inner_zero_left y
  have hL : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set e := ‖v‖⁻¹ • v with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
  have hepos : ∀ y ∈ F, 0 ≤ ⟪e, y⟫ := fun y hy ↦ by
    rw [hedef, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hL.le) (hb y hy)
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero ha.ne'
  have h0F : (0 : H) ∈ F := by simpa using hFcone y₀ hy₀ 0 le_rfl
  obtain ⟨w, -, hwv, hwF⟩ := exists_separating hFc hFconv h0F hFcone hvF
  set r := ⟪w, v⟫ / ‖v‖ ^ 2 with hr
  have hr0 : r < 0 := div_neg_of_neg_of_pos hwv (by positivity)
  set w' := w - r • v with hw'
  have hw'v : ⟪v, w'⟫ = 0 := by
    have h : ⟪v, w'⟫ = ⟪w, v⟫ - r * ‖v‖ ^ 2 := by
      rw [hw', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
    rw [h, hr, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne'), sub_self]
  have hw'F : ∀ y ∈ F, 0 ≤ ⟪w', y⟫ := by
    intro y hy
    rw [hw', inner_sub_left, real_inner_smul_left]
    nlinarith [mul_nonneg (neg_nonneg.2 hr0.le) (hb y hy), hwF y hy]
  have hw'0 : w' ≠ 0 := by
    intro h0
    refine hall0 fun y hy ↦ ?_
    have h1 := hwF y hy
    rw [hw'] at h0
    have hw : w = r • v := sub_eq_zero.1 h0
    rw [hw, real_inner_smul_left] at h1
    exact le_antisymm (by nlinarith [hb y hy]) (hb y hy)
  have hw'n : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
  set e₂ := ‖w'‖⁻¹ • w' with he₂def
  have he₂ : ‖e₂‖ = 1 := by
    rw [he₂def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'n.ne']
  have he₂F : ∀ y ∈ F, 0 ≤ ⟪e₂, y⟫ := fun y hy ↦ by
    rw [he₂def, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hw'n.le) (hw'F y hy)
  have hee₂ : ⟪e, e₂⟫ = 0 := by
    rw [hedef, he₂def, real_inner_smul_left, real_inner_smul_right, hw'v, mul_zero, mul_zero]
  have hbF := measure_le_norm_setIntegral hFc hFconv hFcone ha he he₂ hee₂ hepos he₂F
  have hM0 : 0 < (stdGaussian H F).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hid : Integrable (fun y : H ↦ y) ((stdGaussian H).restrict F) :=
    (IsGaussian.integrable_id (μ := stdGaussian H)).integrableOn
  obtain ⟨M0, hM0def⟩ : ∃ M0, (stdGaussian H F).toReal = M0 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, ∫ y in F, y ∂stdGaussian H = b := ⟨_, rfl⟩
  rw [hM0def] at hM0 hbF ⊢
  rw [hbdef] at hbF
  have hinner_b : ∀ z : H, ∫ y in F, ⟪z, y⟫ ∂stdGaussian H = ⟪z, b⟫ := fun z ↦ by
    rw [integral_inner hid z, hbdef]
  have hb0 : 0 < ‖b‖ := lt_of_lt_of_le hM0 hbF
  obtain ⟨β, hβdef⟩ : ∃ β, ‖b‖ / M0 = β := ⟨_, rfl⟩
  have hβ : 1 ≤ β := by
    rw [← hβdef]
    exact (one_le_div hM0).2 hbF
  have hβ0 : 0 < β := by linarith
  have hbβ : ‖b‖ = β * M0 := by rw [← hβdef, div_mul_cancel₀ _ hM0.ne']
  set ê := ‖b‖⁻¹ • b with hêdef
  have hê : ‖ê‖ = 1 := by
    rw [hêdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
  have hêF : ∀ y ∈ F, 0 ≤ ⟪ê, y⟫ := fun y hy ↦ by
    have h := inner_moment_nonneg hFc hFconv hFcone hy
    rw [hbdef] at h
    rw [hêdef, real_inner_smul_left, real_inner_comm]
    exact mul_nonneg (inv_nonneg.2 hb0.le) h
  have hêb : ⟪ê, b⟫ = ‖b‖ := by
    rw [hêdef, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hb0.ne', one_mul]
  have hZ : ∫ t, phi t * sectionMass F ê t = M0 := by
    rw [← hM0def]
    exact (section_mass hFc hê).symm
  have hm1 : ∫ t, t * (phi t * sectionMass F ê t) = β * M0 := by
    have h := section_moments hFc hê 1
    simp only [pow_one] at h
    rw [← h, hinner_b, hêb, hbβ]
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ : ∃ l ∈ Icc (0 : ℝ) 0.482, truncMean l = 1 := by
    have hκ := sqrt_pi_div_two_bounds
    have h0 : truncMean 0 ≤ 1 := by
      rw [truncMean_zero, div_le_one sqrt_pi_div_two_pos]
      linarith [hκ.1]
    exact intermediate_value_Icc (by norm_num) continuous_truncMean.continuousOn
      ⟨h0, one_lt_truncMean.le⟩
  have hm2 := moment_two_le_truncMean (logConcave_sectionMass hFconv hFc ê) (sectionMass_le_one F ê)
    (fun t ht ↦ sectionMass_neg hê hêF ht) hM0 hZ hβ hm1 hl
  have hA : ∫ y in F, ⟪ê, y⟫ ^ 2 ∂stdGaussian H ≤ β ^ 2 * (1 + l) * M0 := by
    rw [section_moments hFc hê 2]
    exact hm2
  have hI : ∀ z : H, ∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H = c * ⟪z, b⟫ := by
    intro z
    have h := hfoc z
    have e : ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H =
        (∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H) - c * ∫ y in F, ⟪z, y⟫ ∂stdGaussian H := by
      calc ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H
          = ∫ y in F, (⟪v, y⟫ * ⟪z, y⟫ - c * ⟪z, y⟫) ∂stdGaussian H :=
            integral_congr_ae (ae_of_all _ fun y ↦ by beta_reduce; ring)
        _ = (∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H) -
            c * ∫ y in F, ⟪z, y⟫ ∂stdGaussian H := by
            rw [integral_sub (integrable_inner_mul_inner v z).integrableOn
              ((integrable_inner_stdGaussian z).integrableOn.const_mul c), integral_const_mul]
    rw [e, hinner_b] at h
    linarith
  have hTT : ∫ y in F, ⟪v, y⟫ ^ 2 ∂stdGaussian H = c * ⟪v, b⟫ := by
    rw [← hI v]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by beta_reduce; ring)
  have hTê : ∫ y in F, ⟪v, y⟫ * ⟪ê, y⟫ ∂stdGaussian H = c * ‖b‖ := by
    rw [hI ê, hêb]
  have hX : 0 ≤ ⟪v, b⟫ := by
    rw [← hinner_b v]
    exact setIntegral_nonneg hFm fun y hy ↦ hb y hy
  have hcs := sq_integral_mul_le (μ := (stdGaussian H).restrict F) (f := fun y ↦ ⟪v, y⟫)
    (g := fun y ↦ ⟪ê, y⟫) (integrable_inner_pow v 2).integrableOn
    (integrable_inner_pow ê 2).integrableOn (integrable_inner_mul_inner v ê).integrableOn
  beta_reduce at hcs
  rw [hTê, hTT] at hcs
  have hkey : c * M0 ≤ (1 + l) * ⟪v, b⟫ := by
    have h1 : (c * ‖b‖) ^ 2 ≤ c * ⟪v, b⟫ * (β ^ 2 * (1 + l) * M0) :=
      hcs.trans (mul_le_mul_of_nonneg_left hA (mul_nonneg hc0.le hX))
    rw [hbβ] at h1
    have hpos : 0 < c * β ^ 2 * M0 := mul_pos (mul_pos hc0 (pow_pos hβ0 2)) hM0
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [h1]
  have hTpos : ∀ᵐ y ∂(stdGaussian H).restrict F, 0 < ⟪v, y⟫ := by
    have h1 : ∀ᵐ y ∂stdGaussian H, y ∈ F → ⟪v, y⟫ ≠ 0 := by
      rw [ae_iff]
      convert hb' using 2
      ext y
      simp
    filter_upwards [(ae_restrict_iff' hFm).2 h1, ae_restrict_mem hFm] with y h1 h2
    exact lt_of_le_of_ne (hb y h2) (Ne.symm h1)
  have hψm : Measurable (fun t : ℝ ↦ mills (max t 0)) :=
    antitone_mills.measurable.comp (measurable_id.max measurable_const)
  have hmills : Integrable (fun y ↦ mills (max ⟪v, y⟫ 0)) (stdGaussian H) := by
    refine Integrable.of_bound
      (hψm.comp (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (√(π / 2)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mills_pos _).le]
    exact mills_le (le_max_right _ _)
  have hjen_int : Integrable (fun y ↦ ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫))
      ((stdGaussian H).restrict F) := by
    refine ((integrable_const (√(π / 2))).sub hmills.integrableOn).congr ?_
    filter_upwards [hTpos] with y hy
    have := hy.ne'
    simp only [Pi.sub_apply]
    rw [max_eq_left hy.le]
    field_simp
  have hmom : ∫ y in F, ⟪v, y⟫ ^ 2 ∂stdGaussian H = c * ∫ y in F, ⟪v, y⟫ ∂stdGaussian H := by
    rw [hTT, hinner_b v]
  have hjen := sizeBiased_jensen (ν := (stdGaussian H).restrict F) (T := fun y ↦ ⟪v, y⟫)
    convexOn_sqrt_pi_div_two_sub_mills_div hc0 hTpos (integrable_inner_stdGaussian v).integrableOn
    (integrable_inner_pow v 2).integrableOn hjen_int hmom
  beta_reduce at hjen
  have hR : ∫ y in F, ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫) ∂stdGaussian H =
      √(π / 2) * M0 - ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H := by
    have e1 : ∫ y in F, ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫) ∂stdGaussian H =
        ∫ y in F, (√(π / 2) - mills (max ⟪v, y⟫ 0)) ∂stdGaussian H := by
      refine integral_congr_ae ?_
      filter_upwards [hTpos] with y hy
      have := hy.ne'
      rw [max_eq_left hy.le]
      field_simp
    have e2 : ∫ y in F, mills (max ⟪v, y⟫ 0) ∂stdGaussian H =
        ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H :=
      setIntegral_congr_fun hFm fun y hy ↦ by simp only [max_eq_left (hb y hy)]
    rw [e1, integral_sub (integrable_const _) hmills.integrableOn, e2, setIntegral_const,
      smul_eq_mul, measureReal_def, hM0def]
    ring
  rw [hinner_b v, hR] at hjen
  have hQ : millsDiffRatio c < 1 / 1.482 :=
    (millsDiffRatio_le hc0 hc1.le).trans_lt millsDiffRatio_sqrt_pi_div_two_lt
  have hD : 0 < √(π / 2) - mills c := sub_pos.2 (mills_lt_of_pos hc0)
  have hQD : millsDiffRatio c * (√(π / 2) - mills c) =
      √(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
    rw [millsDiffRatio, div_mul_cancel₀ _ hD.ne']
  have h4 : (√(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1) * M0 ≤
      1 / 1.482 * (√(π / 2) - mills c) * M0 := by
    rw [← hQD]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ.le hD.le) hM0.le
  have h3 : (√(π / 2) - mills c) * M0 ≤ (√(π / 2) - mills c) / c * (1.482 * ⟪v, b⟫) := by
    have e : (√(π / 2) - mills c) * M0 = (√(π / 2) - mills c) / c * (c * M0) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hc0.ne']
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hD.le hc0.le)
    nlinarith [mul_le_mul_of_nonneg_right (show 1 + l ≤ 1.482 by linarith) hX]
  linarith [hjen, h3, h4]

theorem mills_comparison {F : Set H} (hFc : IsClosed F) (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < √(π / 2)) (ha : 0 < stdGaussian H F) (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫)
    (hb' : stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0)
    (hfoc : ∀ z : H, ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H = 0) :
    ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H ≤
      (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h : {y ∈ F | ⟪(0 : H), y⟫ = 0} = F := by
      ext y
      simp
    rw [h] at hb'
    exact ha.ne' hb'
  by_cases hvF : v ∈ F
  · exact mills_comparison_of_mem hFc hFconv hFcone hc0 ha hb hv0 hvF (hfoc v)
  · exact mills_comparison_of_notMem hFc hFconv hFcone hc0 hc1 ha hb hb' hvF hfoc

end B0049
