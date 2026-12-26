module

public import B0070.OrnsteinUhlenbeck.Basic

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem map_prod_reflection_stdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ((γ[n]).prod (γ[n])).map
      (fun p ↦ (ρ • p.1 + √(1 - ρ ^ 2) • p.2, √(1 - ρ ^ 2) • p.1 - ρ • p.2)) =
      (γ[n]).prod (γ[n]) := by
  set G := γ[n]
  have hrot := IsGaussian.map_rotation_eq_self (μ := G)
    (by simp only [id_eq]; exact integral_id_stdGaussian) (arccos ρ)
  have hneg : (G.prod G).map (Prod.map id (fun x ↦ -x)) = G.prod G := by
    rw [← Measure.map_prod_map G G measurable_id measurable_neg, Measure.map_id,
      stdGaussian_map_neg]
  have hcomp : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ρ • p.1 + √(1 - ρ ^ 2) • p.2, √(1 - ρ ^ 2) • p.1 - ρ • p.2)) =
      Prod.map id (fun x ↦ -x) ∘ ContinuousLinearMap.rotation (arccos ρ) := by
    ext p
    · simp [ContinuousLinearMap.rotation_apply, cos_arccos hρ.1 hρ.2, sin_arccos]
    · simp [ContinuousLinearMap.rotation_apply, cos_arccos hρ.1 hρ.2, sin_arccos]
      abel
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hrot, hneg]

theorem map_prod_add_stdGaussian {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ((γ[n]).prod (γ[n])).map
      (fun p ↦ ρ • p.1 + √(1 - ρ ^ 2) • p.2) = γ[n] := by
  have h := congrArg (Measure.map Prod.fst) (map_prod_reflection_stdGaussian (n := n) hρ)
  have h2 : (Prod.fst ∘ fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ρ • p.1 + √(1 - ρ ^ 2) • p.2, √(1 - ρ ^ 2) • p.1 - ρ • p.2)) =
      fun p ↦ ρ • p.1 + √(1 - ρ ^ 2) • p.2 := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod, h2] at h
  simpa using h

theorem integrable_comp_prod_add {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((γ[n]).prod (γ[n])) := by
  have h := hg.integrable
  rw [← map_prod_add_stdGaussian hρ] at h
  exact h.comp_measurable (by fun_prop)

theorem integral_ornsteinUhlenbeck {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, ornsteinUhlenbeck ρ g x ∂γ[n] =
      ∫ x, g x ∂γ[n] := by
  unfold ornsteinUhlenbeck
  rw [← integral_prod _ (integrable_comp_prod_add hg hρ)]
  conv_rhs => rw [← map_prod_add_stdGaussian (n := n) hρ]
  rw [integral_map (by fun_prop) hg.1.aestronglyMeasurable]

theorem integrable_mul_comp_prod_add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((γ[n]).prod (γ[n])) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  have hc : √(1 - ρ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ρ]
  have hc0 : 0 ≤ √(1 - ρ ^ 2) := Real.sqrt_nonneg _
  have hρ' : |ρ| ≤ 1 := abs_le.2 hρ
  refine ((integrable_prod_one_add_norm_pow 2).const_mul (|C| * |D|)).mono'
    ((hfm.comp measurable_fst).mul (hgm.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f p.1| ≤ |C| * (1 + ‖p.1‖) :=
    (hC p.1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h2n : ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    calc ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ ‖ρ • p.1‖ + ‖√(1 - ρ ^ 2) • p.2‖ := norm_add_le _ _
      _ = |ρ| * ‖p.1‖ + √(1 - ρ ^ 2) * ‖p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0]
      _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by gcongr
      _ = ‖p.1‖ + ‖p.2‖ := by ring
  have h2 : |g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)| ≤ |D| * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
    have := hD (ρ • p.1 + √(1 - ρ ^ 2) • p.2)
    have h3 : 0 ≤ 1 + ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by positivity
    have h4 : 1 + ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      nlinarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    calc |g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)| ≤ |D| * (1 + ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖) :=
          this.trans (mul_le_mul_of_nonneg_right (le_abs_self D) h3)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg D)
  have hp1 := norm_nonneg p.1
  have hp2 := norm_nonneg p.2
  calc |f p.1| * |g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)|
      ≤ (|C| * (1 + ‖p.1‖)) * (|D| * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ |C| * |D| * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := by
        have : 0 ≤ |C| * |D| := by positivity
        have : (1 + ‖p.1‖) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
          have : (1 : ℝ) ≤ 1 + ‖p.2‖ := by linarith
          have : 0 ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) := by positivity
          nlinarith
        nlinarith

theorem integral_mul_ornsteinUhlenbeck_eq {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, f x * ornsteinUhlenbeck ρ g x ∂γ[n] =
      ∫ p, f p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)
        ∂(γ[n]).prod
          (γ[n]) := by
  rw [integral_prod _ (integrable_mul_comp_prod_add hf hg hρ)]
  unfold ornsteinUhlenbeck
  simp_rw [integral_const_mul]

theorem integral_mul_ornsteinUhlenbeck_comm {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, f x * ornsteinUhlenbeck ρ g x ∂γ[n] =
      ∫ x, g x * ornsteinUhlenbeck ρ f x ∂γ[n] := by
  rw [integral_mul_ornsteinUhlenbeck_eq hf hg hρ, integral_mul_ornsteinUhlenbeck_eq hg hf hρ]
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) :=
    (hf.1.comp measurable_fst).mul (hg.1.comp (by fun_prop))
  have hc2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have key : ∀ x y : EuclideanSpace ℝ (Fin n), ρ • (ρ • x + √(1 - ρ ^ 2) • y) +
      √(1 - ρ ^ 2) • (√(1 - ρ ^ 2) • x - ρ • y) = x := by
    intro x y
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ρ (√(1 - ρ ^ 2))]
    rw [show (ρ * ρ) • x + (√(1 - ρ ^ 2) * ρ) • y + ((√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) • x -
      (√(1 - ρ ^ 2) * ρ) • y) = (ρ * ρ + √(1 - ρ ^ 2) * √(1 - ρ ^ 2)) • x by rw [add_smul]; abel]
    rw [← sq, ← sq, hc2]
    simp
  conv_lhs => rw [← map_prod_reflection_stdGaussian (n := n) hρ]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
  congr 1
  ext p
  dsimp only
  rw [key, mul_comm]

theorem map_prod_add_stdGaussian' {β γ κ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (h : β ^ 2 + γ ^ 2 = κ ^ 2) :
    ((γ[n]).prod (γ[n])).map
      (fun p ↦ β • p.1 + γ • p.2) = (γ[n]).map (κ • ·) := by
  rcases eq_or_lt_of_le hκ with h0 | h0
  · subst h0
    have hb : β = 0 := by nlinarith
    have hg : γ = 0 := by nlinarith
    subst hb hg
    simp only [zero_smul, add_zero]
    rw [Measure.map_const, Measure.map_const]
    simp
  · set ρ := β / κ
    have hρ0 : 0 ≤ ρ := div_nonneg hβ h0.le
    have hρ2 : ρ ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith
    have hρ1 : ρ ≤ 1 := by nlinarith
    have hc : √(1 - ρ ^ 2) = γ / κ := by
      have : 1 - ρ ^ 2 = (γ / κ) ^ 2 := by
        simp only [ρ]
        field_simp
        linarith
      rw [this, Real.sqrt_sq (div_nonneg hγ h0.le)]
    have hf : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ β • p.1 + γ • p.2) =
        (κ • ·) ∘ fun p ↦ ρ • p.1 + √(1 - ρ ^ 2) • p.2 := by
      ext p
      simp only [Function.comp, hc, smul_add, smul_smul, ρ]
      rw [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_prod_add_stdGaussian ⟨by linarith, hρ1⟩]

theorem ornsteinUhlenbeck_comp {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LinearGrowth g) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ornsteinUhlenbeck a (ornsteinUhlenbeck b g) = ornsteinUhlenbeck (a * b) g := by
  ext x
  set ca := √(1 - a ^ 2)
  set cb := √(1 - b ^ 2)
  set κ := √(1 - (a * b) ^ 2)
  have hca : ca ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [ha.1, ha.2])
  have hcb : cb ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith [hb.1, hb.2])
  have hab : a * b ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hκ : κ ^ 2 = 1 - (a * b) ^ 2 := Real.sq_sqrt (by nlinarith [mul_nonneg ha.1 hb.1])
  have hmap := map_prod_add_stdGaussian' (n := n) (β := b * ca) (γ := cb) (κ := κ)
    (mul_nonneg hb.1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [mul_pow, hca, hcb, hκ]; ring)
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ g ((a * b) • x + v)
  have hm : Measurable h := hg.1.comp (by fun_prop)
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g (b • (a • x + ca • p.1) + cb • p.2)) = fun p ↦ h ((b * ca) • p.1 + cb • p.2) := by
    ext p
    simp only [h]
    congr 1
    rw [smul_add, smul_smul, smul_smul, mul_comm b a]
    abel
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      h ((b * ca) • p.1 + cb • p.2))
      ((γ[n]).prod (γ[n])) := by
    have h1 : Integrable h ((γ[n]).map (κ • ·)) := by
      rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
      exact (hg.comp_affine (a * b) κ x).integrable
    rw [← hmap] at h1
    exact h1.comp_measurable (by fun_prop)
  have h2 : ∫ y, ∫ w, g (b • (a • x + ca • y) + cb • w) ∂γ[n]
      ∂γ[n] =
      ∫ p, h ((b * ca) • p.1 + cb • p.2) ∂(γ[n]).prod
        (γ[n]) := by
    rw [← heq, integral_prod _ (heq ▸ hint)]
  change ∫ y, ∫ w, g (b • (a • x + ca • y) + cb • w) ∂γ[n]
      ∂γ[n] = _
  rw [h2, ← integral_map (φ := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (b * ca) • p.1 + cb • p.2) (by fun_prop) hm.aestronglyMeasurable, hmap,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  rfl

theorem integral_mul_ornsteinUhlenbeck_eq_integral_sq {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LinearGrowth g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ x, g x * ornsteinUhlenbeck (s * s) g x ∂γ[n] =
      ∫ x, ornsteinUhlenbeck s g x ^ 2 ∂γ[n] := by
  have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hT := linearGrowth_ornsteinUhlenbeck hg (abs_le.2 hs')
  rw [← ornsteinUhlenbeck_comp hg hs hs, ← integral_mul_ornsteinUhlenbeck_comm hT hg hs']
  simp_rw [sq]

theorem integral_mul_ornsteinUhlenbeck_nonneg {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LinearGrowth g) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∫ x, g x * ornsteinUhlenbeck ρ g x ∂γ[n] := by
  have hs : √ρ ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hρ.2⟩
  rw [show ρ = √ρ * √ρ from (Real.mul_self_sqrt hρ.1).symm,
    integral_mul_ornsteinUhlenbeck_eq_integral_sq hg hs]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end B0070
