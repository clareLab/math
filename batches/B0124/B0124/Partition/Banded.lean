module

public import B0124.Concentration.NormalBand
public import B0124.Simplex.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem noiseStability_mono {ρ : ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    noiseStability ρ A ≤ noiseStability ρ B := by
  unfold noiseStability
  have hT : ∀ (C : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet C → ∀ x,
      ornsteinUhlenbeck ρ (C.indicator 1) x ∈ Icc 0 1 := fun C hC x ↦
    ornsteinUhlenbeck_indicator_mem_Icc hC ρ x
  have hint : ∀ (C : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet C →
      Integrable (fun x ↦ C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        ornsteinUhlenbeck ρ (C.indicator 1) x) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun C hC ↦ integrable_mul_of_abs_le (measurable_one.indicator hC)
      (measurable_ornsteinUhlenbeck (measurable_one.indicator hC) ρ) (A := 1) (B := 1)
      (fun x ↦ abs_indicator_one_le C x) (fun x ↦ abs_le_of_mem_Icc' (hT C hC x) |>.trans
        (by norm_num))
  refine integral_mono (hint A hA) (hint B hB) fun x ↦ ?_
  have h1 : A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ B.indicator 1 x :=
    indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) x
  have h2 : ornsteinUhlenbeck ρ (A.indicator 1) x ≤ ornsteinUhlenbeck ρ (B.indicator 1) x :=
    ornsteinUhlenbeck_mono (linearGrowth_indicator hA) (linearGrowth_indicator hB)
      (fun z ↦ indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) z) ρ x
  exact mul_le_mul h1 h2 (hT A hA x).1 (indicator_nonneg (fun _ _ ↦ zero_le_one) x)

theorem sum_sub_mul_ite_le {y : ℕ → ℝ} (hy : Monotone y) (hy0 : 0 ≤ y 0) {V : ℝ} (hV : 0 ≤ V)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (if y (j + 1) ≤ V then 1 else 0) ≤ V := by
  induction J with
  | zero => simpa using hV
  | succ J ih =>
    by_cases h : y (J + 1) ≤ V
    · have e : ∑ j ∈ Finset.range (J + 1), (y (j + 1) - y j) * (if y (j + 1) ≤ V then 1 else 0) =
          ∑ j ∈ Finset.range (J + 1), (y (j + 1) - y j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have : y (j + 1) ≤ V :=
          (hy (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hj)).trans h
        simp only [this, ↓reduceIte, mul_one]
      rw [e, Finset.sum_range_sub]
      linarith
    · rw [Finset.sum_range_succ]
      simp only [h, ↓reduceIte, mul_zero, add_zero]
      exact ih

theorem exists_sum_rpow_sub_mul_exp_ge {p η : ℝ} (hp : 0 < p) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∃ J : ℕ, 0 < J ∧ (1 - η) * Gamma (p + 1) ≤
      ∑ j ∈ Finset.range J, (((j + 1 : ℕ) * B / J) ^ p - ((j : ℕ) * B / J) ^ p) *
        exp (-((j + 1 : ℕ) * B / J)) := by
  set f : ℝ → ℝ := fun c ↦ p * (exp (-c) * c ^ (p - 1)) with hf
  have hfi : IntegrableOn f (Ioi 0) := (GammaIntegral_convergent hp).const_mul p
  have hΓ : ∫ c in Ioi 0, f c = Gamma (p + 1) := by
    rw [hf, integral_const_mul, Gamma_add_one hp.ne', Gamma_eq_integral hp]
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id
  rw [hΓ] at hlim
  have hΓ0 : 0 < Gamma (p + 1) := Gamma_pos_of_pos (by linarith)
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((hlim.eventually (eventually_ge_nhds (show
    (1 - η / 2) * Gamma (p + 1) < Gamma (p + 1) by nlinarith))).and (eventually_gt_atTop 0))
  obtain ⟨hIB, hB0⟩ := hB B le_rfl
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * B / η)
  have hJ0 : (0 : ℝ) < J := lt_trans (div_pos (by linarith) hη) hJ
  refine ⟨B, hB0, J, by exact_mod_cast hJ0, ?_⟩
  set δ := B / J with hδ
  have hδ0 : 0 < δ := div_pos hB0 hJ0
  have hδη : δ ≤ η / 2 := by
    rw [hδ, div_le_iff₀ hJ0]
    rw [div_lt_iff₀ hη] at hJ
    linarith
  have hc : ∀ j : ℕ, ((j : ℕ) : ℝ) * B / J = j * δ := fun j ↦ by rw [hδ]; ring
  simp only [hc]
  have hpiece : ∀ j : ℕ, exp (-δ) * ∫ c in (j * δ)..((j + 1 : ℕ) * δ), f c ≤
      (((j + 1 : ℕ) * δ) ^ p - (j * δ) ^ p) * exp (-((j + 1 : ℕ) * δ)) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j * δ := mul_nonneg (Nat.cast_nonneg j) hδ0.le
    have hj1 : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ0.le
    have hfi' : IntervalIntegrable f volume (j * δ) ((j + 1 : ℕ) * δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hj1).2
        (hfi.mono_set fun c hc ↦ lt_of_le_of_lt hj0 hc.1)
    have hgi : IntervalIntegrable (fun c ↦ exp (-(j * δ)) * (p * c ^ (p - 1))) volume (j * δ)
        ((j + 1 : ℕ) * δ) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul
        p).const_mul _
    have hmono : ∫ c in (j * δ)..((j + 1 : ℕ) * δ), f c ≤
        ∫ c in (j * δ)..((j + 1 : ℕ) * δ), exp (-(j * δ)) * (p * c ^ (p - 1)) :=
      intervalIntegral.integral_mono_on hj1 hfi' hgi fun c hc ↦ by
      have hc0 : 0 ≤ c := hj0.trans hc.1
      simp only [hf]
      have : exp (-c) ≤ exp (-(j * δ)) := exp_le_exp.2 (by linarith [hc.1])
      have hcp : 0 ≤ c ^ (p - 1) := rpow_nonneg hc0 _
      nlinarith [mul_le_mul_of_nonneg_right this hcp]
    have hR : ∫ c in (j * δ)..((j + 1 : ℕ) * δ), exp (-(j * δ)) * (p * c ^ (p - 1)) =
        exp (-(j * δ)) * (p * ((((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p) / p) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel]
      ring
    rw [hR] at hmono
    have e : exp (-(j * δ)) = exp δ * exp (-((j + 1 : ℕ) * δ)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [e] at hmono
    have e2 : p * ((((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p) / p =
        (((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p := by
      field_simp
    have hexp : exp (-δ) * exp δ = 1 := by rw [← exp_add]; simp
    calc exp (-δ) * ∫ c in (j * δ)..((j + 1 : ℕ) * δ), f c
        ≤ exp (-δ) * (exp δ * exp (-((j + 1 : ℕ) * δ)) *
          (p * ((((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p) / p)) :=
          mul_le_mul_of_nonneg_left hmono (exp_pos _).le
      _ = (((j + 1 : ℕ) * δ) ^ p - (j * δ) ^ p) * exp (-((j + 1 : ℕ) * δ)) := by
          rw [e2]
          linear_combination (((((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p) *
            exp (-((j + 1 : ℕ) * δ))) * hexp
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) ↦ hpiece j
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦
    (j : ℝ) * δ) fun k _ ↦ ?_] at hsum
  · have hJδ : ((J : ℕ) : ℝ) * δ = B := by
      rw [hδ]
      field_simp
    simp only [Nat.cast_zero, zero_mul, hJδ] at hsum
    have h1 : 1 - η / 2 ≤ exp (-δ) := by linarith [add_one_le_exp (-δ)]
    have h2 : (1 - η) * Gamma (p + 1) ≤ (1 - η / 2) * ((1 - η / 2) * Gamma (p + 1)) := by
      nlinarith [sq_nonneg η]
    have hI0 : 0 ≤ (1 - η / 2) * Gamma (p + 1) ∨ (1 - η / 2) < 0 := by
      rcases le_or_gt 0 (1 - η / 2) with h | h
      · exact Or.inl (mul_nonneg h hΓ0.le)
      · exact Or.inr h
    rcases hI0 with hI0 | hneg
    · calc (1 - η) * Gamma (p + 1) ≤ (1 - η / 2) * ((1 - η / 2) * Gamma (p + 1)) := h2
        _ ≤ exp (-δ) * ∫ c in (0 : ℝ)..B, f c :=
            mul_le_mul h1 hIB hI0 (exp_pos _).le
        _ ≤ _ := hsum
    · have hs0 : 0 ≤ ∑ j ∈ Finset.range J, ((((j + 1 : ℕ) : ℝ) * δ) ^ p - (j * δ) ^ p) *
          exp (-((j + 1 : ℕ) * δ)) := Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.2
            (rpow_le_rpow (mul_nonneg (Nat.cast_nonneg j) hδ0.le) (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ j) hδ0.le) hp.le)) (exp_pos _).le
      have : (1 - η) * Gamma (p + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hΓ0.le
      linarith
  · have hk0 : (0 : ℝ) ≤ k * δ := mul_nonneg (Nat.cast_nonneg k) hδ0.le
    have hk1 : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ0.le
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk1).2
      (hfi.mono_set fun c hc ↦ lt_of_le_of_lt hk0 hc.1)

theorem rpow_neg_le_exp_mul_rpow {lam b t c W : ℝ} (hlam : lam < 0) (hb : 0 < b) (hc : 0 < c)
    (hW : 0 < W) (ht : t ≤ b - log (c * W) / b) :
    c ^ (-lam) ≤ exp (lam * (b * (t - b))) * W ^ lam := by
  rw [rpow_def_of_pos hc, rpow_def_of_pos hW, ← exp_add]
  refine exp_le_exp.2 ?_
  have h0 : log (c * W) / b ≤ b - t := by linarith
  rw [div_le_iff₀ hb, log_mul hc.ne' hW.ne'] at h0
  have h1 : b * (t - b) ≤ -log c - log W := by linarith
  have := mul_le_mul_of_nonpos_left h1 hlam.le
  linarith

theorem sum_mul_indicator_sub_le {α : Type*} {k J : ℕ} {A₀ : Fin k → Set α}
    (hdis : Pairwise fun i j ↦ Disjoint (A₀ i) (A₀ j)) {V : Fin k → α → ℝ}
    (hV : ∀ i x, 0 ≤ V i x) {y : ℕ → ℝ} (hy : Monotone y) (hy0 : y 0 = 0) {Lev : ℕ → Set α}
    (hLev : ∀ j i x, x ∈ A₀ i → x ∈ Lev j → y (j + 1) ≤ V i x) (x : α) :
    ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (Lev j).indicator 1 x -
        y J * {x | ∀ i, x ∉ A₀ i}.indicator 1 x ≤
      ∑ i, (A₀ i).indicator 1 x * V i x := by
  have hΔ : ∀ j, 0 ≤ y (j + 1) - y j := fun j ↦ sub_nonneg.2 (hy (Nat.le_succ j))
  have hind : ∀ j, (Lev j).indicator (1 : α → ℝ) x ≤ 1 := fun j ↦ by
    by_cases hxj : x ∈ Lev j
    · rw [indicator_of_mem hxj, Pi.one_apply]
    · rw [indicator_of_notMem hxj]
      exact zero_le_one
  by_cases hx : ∀ i, x ∉ A₀ i
  · rw [indicator_of_mem (show x ∈ {x | ∀ i, x ∉ A₀ i} from hx), Pi.one_apply, mul_one]
    have hR : ∑ i, (A₀ i).indicator (1 : α → ℝ) x * V i x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [indicator_of_notMem (hx i), zero_mul]
    rw [hR]
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) ↦
      mul_le_of_le_one_right (hΔ j) (hind j)
    rw [Finset.sum_range_sub, hy0, sub_zero] at h
    linarith
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x ∈ A₀ i := by simpa using hx
    rw [indicator_of_notMem (show x ∉ {x | ∀ i, x ∉ A₀ i} from hx), mul_zero, sub_zero]
    have hR : ∑ i, (A₀ i).indicator (1 : α → ℝ) x * V i x = V i₀ x := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        rw [indicator_of_notMem (fun hxi ↦ Set.disjoint_left.1 (hdis hi) hxi hi₀), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i₀) h), indicator_of_mem hi₀, Pi.one_apply, one_mul]
    rw [hR]
    calc ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (Lev j).indicator 1 x
        ≤ ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (if y (j + 1) ≤ V i₀ x then 1 else 0) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
            by_cases hxj : x ∈ Lev j
            · rw [indicator_of_mem hxj, Pi.one_apply]
              simp only [hLev j i₀ x hi₀ hxj, ↓reduceIte, le_refl]
            · rw [indicator_of_notMem hxj]
              split_ifs <;> norm_num) (hΔ j)
      _ ≤ V i₀ x := sum_sub_mul_ite_le hy hy0.ge (hV i₀ x) J

theorem measureReal_forall_notMem_inter_le {k : ℕ} {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (B : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ∀ i, x ∉ A i ∩ B i} ≤
      ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i \ B i) := by
  have hsub : {x | ∀ i, x ∉ A i ∩ B i} ⊆ ⋃ i, (A i \ B i) := by
    intro x hx
    have hxU : x ∈ ⋃ i, A i := hA.2.2 ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
    exact mem_iUnion.2 ⟨i, hi, fun hb ↦ hx i ⟨hi, hb⟩⟩
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

theorem abs_log_le_of_mem_Icc {x a b : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    |log x| ≤ |log a| + |log b| := by
  have h1 := log_le_log ha hx.1
  have h2 := log_le_log (ha.trans_le hx.1) hx.2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (log a), le_abs_self (log b), abs_nonneg (log a),
    abs_nonneg (log b)]

theorem log_mul_weight_bounds {W : EuclideanSpace ℝ (Fin n) → ℝ} (hWd : Differentiable ℝ W)
    {m₁ m₂ C₁ : ℝ} (hm₁ : 0 < m₁) (hWc : ∀ x, W x ∈ Icc m₁ m₂)
    (hWD : ∀ x, ‖fderiv ℝ W x‖ ≤ C₁) {c c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c ∈ Icc c₁ c₂) :
    Differentiable ℝ (fun x ↦ log (c * W x)) ∧
      (∀ x, |log (c * W x)| ≤ |log c₁| + |log c₂| + (|log m₁| + |log m₂|)) ∧
      ∀ x, ‖fderiv ℝ (fun x ↦ log (c * W x)) x‖ ≤ C₁ / m₁ := by
  have hc0 : 0 < c := hc₁.trans_le hc.1
  have hW0 : ∀ x, 0 < W x := fun x ↦ hm₁.trans_le (hWc x).1
  refine ⟨(differentiable_const c |>.mul hWd).log fun x ↦ (mul_pos hc0 (hW0 x)).ne', fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [log_mul hc0.ne' (hW0 x).ne']
    exact (abs_add_le _ _).trans (add_le_add (abs_log_le_of_mem_Icc hc₁ hc)
      (abs_log_le_of_mem_Icc hm₁ (hWc x)))
  · have hd : HasFDerivAt (fun x ↦ log (c * W x)) ((c * W x)⁻¹ • (c • fderiv ℝ W x)) x :=
      ((hWd x).hasFDerivAt.const_mul c).log (mul_pos hc0 (hW0 x)).ne'
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (mul_pos hc0 (hW0 x))), abs_of_pos hc0]
    have e : (c * W x)⁻¹ * (c * ‖fderiv ℝ W x‖) = ‖fderiv ℝ W x‖ / W x := by
      field_simp
    rw [e]
    have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hWD x)
    exact (div_le_div_of_nonneg_right (hWD x) (hW0 x).le).trans
      (div_le_div_of_nonneg_left hC₁ hm₁ (hWc x).1)

theorem strictAnti_gaussianTail : StrictAnti gaussianTail :=
  strictAnti_of_hasDerivAt_neg hasDerivAt_gaussianTail fun x ↦ neg_neg_of_pos (phi_pos x)

theorem measurableSet_normalBand (u : EuclideanSpace ℝ (Fin n)) (b L : ℝ) :
    MeasurableSet (normalBand u b L) :=
  measurableSet_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
    |b * (⟪u, x⟫ - b)|).measurable measurable_const

theorem noiseStability_nonneg_of_measurableSet {ρ : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) : 0 ≤ noiseStability ρ A :=
  integral_nonneg fun x ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (ornsteinUhlenbeck_indicator_mem_Icc hA ρ x).1

theorem simplexConstant_pos {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {k : ℕ} (hk : 2 ≤ k) :
    0 < simplexConstant ρ k := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  unfold simplexConstant
  have h1 : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (one_div_pos.2 (by linarith))
  have h2 : 0 < 4 * π * log k := mul_pos (by positivity) (log_pos hk1)
  have h3 : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  exact div_pos (mul_pos (mul_pos (pow_pos h1 2) (rpow_pos_of_pos (by linarith) _))
    (rpow_pos_of_pos h2 _)) h3

theorem sum_mul_measureReal_sub_le {k J : ℕ} {A₀ : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA₀ : ∀ i, MeasurableSet (A₀ i)) (hdis : Pairwise fun i j ↦ Disjoint (A₀ i) (A₀ j))
    {V : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hVm : ∀ i, Measurable (V i))
    (hV : ∀ i x, 0 ≤ V i x) {C : ℝ}
    (hVC : ∀ i x, (A₀ i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * V i x ≤ C)
    {y : ℕ → ℝ} (hy : Monotone y)
    (hy0 : y 0 = 0) {Lev : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hLevm : ∀ j, MeasurableSet (Lev j))
    (hLev : ∀ j i x, x ∈ A₀ i → x ∈ Lev j → y (j + 1) ≤ V i x) :
    ∑ j ∈ Finset.range J, (y (j + 1) - y j) *
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Lev j) -
        y J * (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ∀ i, x ∉ A₀ i} ≤
      ∑ i, ∫ x, (A₀ i).indicator 1 x * V i x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hEcm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x ∉ A₀ i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (hA₀ i).compl
  have hIi : ∀ j, Integrable ((Lev j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hLevm j)
  have hEi : Integrable ({x | ∀ i, x ∉ A₀ i}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := (integrable_const (1 : ℝ)).indicator hEcm
  have hVi : ∀ i, Integrable (fun x ↦ (A₀ i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      V i x) (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦
    integrable_of_abs_le_of_measurable ((measurable_one.indicator (hA₀ i)).mul (hVm i)) fun x ↦
      (abs_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        (hV i x))).trans_le (hVC i x)
  have hS : Integrable (fun x ↦ ∑ j ∈ Finset.range J,
      (y (j + 1) - y j) * (Lev j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_finsetSum _ fun j _ ↦ (hIi j).const_mul _
  have hL : ∫ x, (∑ j ∈ Finset.range J, (y (j + 1) - y j) *
        (Lev j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        y J * {x | ∀ i, x ∉ A₀ i}.indicator 1 x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∑ j ∈ Finset.range J, (y (j + 1) - y j) *
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Lev j) -
        y J * (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ∀ i, x ∉ A₀ i} := by
    rw [integral_sub (f := fun x ↦ ∑ j ∈ Finset.range J, (y (j + 1) - y j) *
        (Lev j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (g := fun x ↦ y J * {x | ∀ i, x ∉ A₀ i}.indicator 1 x) hS (hEi.const_mul _),
      integral_finsetSum _ fun j _ ↦ (hIi j).const_mul _, integral_const_mul,
      integral_indicator_one hEcm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one (hLevm j)]
  rw [← hL, ← integral_finsetSum _ fun i _ ↦ hVi i]
  exact integral_mono (hS.sub (hEi.const_mul _)) (integrable_finsetSum _ fun i _ ↦ hVi i)
    fun x ↦ sum_mul_indicator_sub_le hdis hV hy hy0 hLev x

theorem mul_sq_le_sq_of_le {e G X : ℝ} (h0 : 0 ≤ (1 - 5 * e / 16) * G)
    (h : (1 - 5 * e / 16) * G ≤ X) : (1 - 5 * e / 8) * G ^ 2 ≤ X ^ 2 := by
  have h1 := pow_le_pow_left₀ h0 h 2
  have h2 : (1 - 5 * e / 8) * G ^ 2 ≤ ((1 - 5 * e / 16) * G) ^ 2 := by
    have e1 : ((1 - 5 * e / 16) * G) ^ 2 = (1 - 5 * e / 16) ^ 2 * G ^ 2 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg e]) (sq_nonneg G)
  linarith

theorem sub_le_mul_sub {e η : ℝ} (h0 : 0 ≤ e) (h : e ≤ η) :
    1 - η ≤ (1 - 5 * e / 8) * (1 - e / 4) := by
  nlinarith [sq_nonneg e]

theorem le_sum_noiseStability_of_measureReal_diff_normalBand_le :
    ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 < L →
      ∃ k₀ : ℕ, ∀ (k d : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin d)))
        (u : Fin k → EuclideanSpace ℝ (Fin d)) (b : ℝ), k₀ ≤ k → IsPartition A →
        (∀ i, ‖u i‖ = 1) → gaussianTail b = 1 / (k : ℝ) →
        ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand (u i) b L) ≤ ε →
        (1 - η) * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (A i) := by
  intro ρ hρ1 hρ0 η hη
  have hq : 0 < 1 + ρ := by linarith
  have hlam : ρ / (1 + ρ) < 0 := div_neg_of_neg_of_pos hρ0 hq
  have hp0 : 0 < -(ρ / (1 + ρ)) := by linarith
  have hpa : -(ρ / (1 + ρ)) + 1 = 1 / (1 + ρ) := by
    field_simp
    ring
  set η₁ := min η 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη one_pos
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  have hη₁η : η₁ ≤ η := min_le_left _ _
  have hΓ0 : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (one_div_pos.2 hq)
  set Γa := Gamma (1 / (1 + ρ)) with hΓa
  obtain ⟨B, hB0, J, hJ0, hsum⟩ := exists_sum_rpow_sub_mul_exp_ge hp0 (η := η₁ / 8) (by linarith)
  rw [hpa] at hsum
  have hY0 : 0 < B ^ (-(ρ / (1 + ρ))) := rpow_pos_of_pos hB0 _
  set Y := B ^ (-(ρ / (1 + ρ))) with hY
  refine ⟨η₁ * Γa / (16 * Y), div_pos (mul_pos hη₁0 hΓ0) (by linarith), fun L hL ↦ ?_⟩
  obtain ⟨s, δ, b₁, hs, hδ, hb₁, hNB⟩ :=
    exists_sqrt_noiseStability_ge hρ1 hρ0 hL (ε := η₁ * Γa / 16) (by positivity)
  set H := 4 * exp ((1 - ρ / (1 + ρ)) * L) with hH
  have hm₁ : 0 < (δ / (H + 1)) ^ (1 + ρ) := rpow_pos_of_pos (div_pos hδ.1 (by positivity)) _
  set m₁ := (δ / (H + 1)) ^ (1 + ρ) with hm₁def
  set m₂ := ((H + 1) / δ) ^ (1 + ρ) with hm₂def
  set C₁ := m₂ * (|s| / √(1 - s ^ 2)) with hC₁
  set Y₀ := |log (B / J)| + |log B| + (|log m₁| + |log m₂|) with hY₀
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (rpow_nonneg (div_nonneg (by positivity) hδ.1.le) _)
    (div_nonneg (abs_nonneg _) (sqrt_nonneg _))
  obtain ⟨b₂, hW⟩ := le_measureReal_forall_inner_le_sub_div hY₀0 (div_nonneg hC₁0 hm₁.le)
    (ε := η₁ * Γa / (16 * Y)) (div_pos (mul_pos hη₁0 hΓ0) (by linarith))
  have hex : ∀ k : ℕ, ∃ b, 2 ≤ k → gaussianTail b = 1 / k := fun k ↦ by
    by_cases hk : 2 ≤ k
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨b, -, hb⟩ := exists_gaussianTail_eq (q := 1 / k) (by positivity)
        (div_le_div_of_nonneg_left zero_le_one two_pos hk')
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose bs hbs using hex
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (((tendsto_threshold hbs).eventually_ge_atTop
    (max b₁ b₂)).and (((tendsto_simplexConstant_ratio hρ1 (by linarith) hbs).eventually
      (eventually_ge_nhds (show 1 - η₁ / 4 < 1 by linarith))).and (eventually_ge_atTop 2)))
  refine ⟨k₀, fun k d A u b hk hA hu hb hband ↦ ?_⟩
  obtain ⟨hbk, hratio, hk2⟩ := hk₀ k hk
  have hbeq : b = bs k := strictAnti_gaussianTail.injective (hb.trans (hbs k hk2).symm)
  rw [← hbeq] at hbk hratio
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  have hb1 : b₁ ≤ b := (le_max_left _ _).trans hbk
  have hb2 : b₂ ≤ b := (le_max_right _ _).trans hbk
  obtain ⟨hb1', hbL⟩ := hb₁ b hb1
  have hb0 : 0 < b := by linarith
  have hpb : gaussianTail b * k = 1 := by rw [hb]; field_simp
  set A₀ : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ A i ∩ normalBand (u i) b L
    with hA₀
  have hA₀m : ∀ i, MeasurableSet (A₀ i) := fun i ↦
    (hA.1 i).inter (measurableSet_normalBand (u i) b L)
  have hA₀B : ∀ i, A₀ i ⊆ normalBand (u i) b L := fun i ↦ inter_subset_right
  have hdis : Pairwise fun i j ↦ Disjoint (A₀ i) (A₀ j) := fun i j hij ↦
    (hA.2.1 hij).mono inter_subset_left inter_subset_left
  have hh : ∀ i x, tiltedFiberIntegral ρ b (u i) (A₀ i) x ∈ Icc 0 H := fun i x ↦
    tiltedFiberIntegral_mem_Icc hρ1 hρ0 hL hb1' hbL (hu i) (hA₀m i) (hA₀B i) x
  have hhm : ∀ i, Measurable (tiltedFiberIntegral ρ b (u i) (A₀ i)) := fun i ↦
    measurable_tiltedFiberIntegral (u i) (hA₀m i) ρ b
  set W : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦
    holderDualDensity (1 + ρ) s δ (tiltedFiberIntegral ρ b (u i) (A₀ i)) with hWdef
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hWc : ∀ i x, W i x ∈ Icc m₁ m₂ := fun i x ↦
    holderDualDensity_mem_Icc (hhm i) (hh i) hq.le hδ x
  have hWd : ∀ i, Differentiable ℝ (W i) := fun i ↦
    differentiable_holderDualDensity (hhm i) (hh i) hq.le hs' hδ
  have hWD : ∀ i x, ‖fderiv ℝ (W i) x‖ ≤ C₁ := fun i x ↦
    norm_fderiv_holderDualDensity_le (hhm i) (hh i) hq.le hs' hδ x
  have hWinv : ∀ i x (τ : ℝ), W i (x + τ • u i) = W i x := fun i x τ ↦
    holderDualDensity_add_smul (tiltedFiberIntegral_add_smul (hu i) ρ b (A₀ i)) _ _ _ x τ
  have hWint : ∀ i, ∫ x, W i x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := fun i ↦
    integral_holderDualDensity (hhm i) (hh i) hq.le ⟨by linarith [hs.1], hs.2.le⟩ hδ
  have hW0 : ∀ i x, 0 < W i x := fun i x ↦ hm₁.trans_le (hWc i x).1
  set V : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    exp (ρ / (1 + ρ) * (b * (⟪u i, x⟫ - b))) * W i x ^ (ρ / (1 + ρ)) with hV
  set Q : Fin k → ℝ := fun i ↦
    (∫ x, (A₀ i).indicator 1 x * V i x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) /
      gaussianTail b with hQ
  set K₀ := exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) with hK₀
  have hK₀0 : 0 ≤ K₀ := div_nonneg (exp_pos _).le (sqrt_nonneg _)
  have hSi : ∀ i, gaussianTail b * √K₀ * (Q i - η₁ * Γa / 16) ≤
      √(noiseStability ρ (A₀ i)) := fun i ↦
    hNB b d (u i) (A₀ i) hb1 (hu i) (hA₀m i) (hA₀B i)
  set c : ℕ → ℝ := fun j ↦ (j : ℝ) * B / J with hc
  set y : ℕ → ℝ := fun j ↦ c j ^ (-(ρ / (1 + ρ))) with hy
  have hJ0' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hcm : Monotone c := fun i j hij ↦ by
    simp only [hc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij)
      hB0.le) hJ0'.le
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg j) hB0.le) hJ0'.le
  have hym : Monotone y := fun i j hij ↦ rpow_le_rpow (hc0 i) (hcm hij) hp0.le
  have hy0 : y 0 = 0 := by
    simp only [hy, hc, Nat.cast_zero, zero_mul, zero_div]
    exact zero_rpow hp0.ne'
  have hyJ : y J = Y := by
    simp only [hy, hc, hY]
    congr 1
    field_simp
  have hcJ : ∀ j, j < J → c (j + 1) ∈ Icc (B / J) B := fun j hj ↦ by
    simp only [hc]
    constructor
    · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hB0.le (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))) hJ0'.le
    · rw [div_le_iff₀ hJ0']
      exact mul_comm B (J : ℝ) ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hB0.le
  have hcpos : ∀ j, 0 < c (j + 1) := fun j ↦ div_pos (mul_pos (by positivity) hB0) hJ0'
  set Lev : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
    {x | ∀ i, ⟪u i, x⟫ ≤ b - log (c (j + 1) * W i x) / b} with hLev
  have hLevm : ∀ j, MeasurableSet (Lev j) := fun j ↦ by
    simp only [hLev]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u i, x⟫).measurable
      (measurable_const.sub ((measurable_const.mul (hWd i).continuous.measurable).log.div_const b))
  have hVm : ∀ i, Measurable (V i) := fun i ↦
    (continuous_exp.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ρ / (1 + ρ) * (b * (⟪u i, x⟫ - b)))).measurable.mul
        ((hWd i).continuous.measurable.pow_const _)
  have hVpos : ∀ i x, 0 ≤ V i x := fun i x ↦
    mul_nonneg (exp_pos _).le (rpow_nonneg (hW0 i x).le _)
  have hVC : ∀ i x, (A₀ i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x * V i x ≤
      exp (-(ρ / (1 + ρ)) * L) * m₁ ^ (ρ / (1 + ρ)) := fun i x ↦ by
    have h1 := indicator_mul_exp_le hρ1 hρ0 (A := A₀ i) (r := fun x ↦ ⟪u i, x⟫)
      (fun z hz ↦ by simpa only [normalBand, mem_ofPred_eq] using hA₀B i hz) x
    have h2 : W i x ^ (ρ / (1 + ρ)) ≤ m₁ ^ (ρ / (1 + ρ)) :=
      rpow_le_rpow_of_nonpos hm₁ (hWc i x).1 hlam.le
    have h0 : 0 ≤ (A₀ i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        exp (ρ / (1 + ρ) * (b * (⟪u i, x⟫ - b))) :=
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (exp_pos _).le
    calc (A₀ i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x * V i x
        = (A₀ i).indicator 1 x * exp (ρ / (1 + ρ) * (b * (⟪u i, x⟫ - b))) *
          W i x ^ (ρ / (1 + ρ)) := by simp only [hV]; ring
      _ ≤ exp (-(ρ / (1 + ρ)) * L) * m₁ ^ (ρ / (1 + ρ)) :=
          mul_le_mul h1 h2 (rpow_nonneg (hW0 i x).le _) (exp_pos _).le
  have hIneq := sum_mul_measureReal_sub_le (J := J) hA₀m hdis hVm hVpos hVC hym hy0 hLevm
    (fun j i x _ hxL ↦ rpow_neg_le_exp_mul_rpow hlam hb0 (hcpos j) (hW0 i x) (hxL i))
  have hLevγ : ∀ j ∈ Finset.range J, exp (-c (j + 1)) - η₁ * Γa / (16 * Y) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Lev j) := fun j hj ↦ by
    have hjJ := Finset.mem_range.1 hj
    have hbd := fun i ↦ log_mul_weight_bounds (hWd i) hm₁ (hWc i) (hWD i)
      (div_pos hB0 hJ0') (hcJ j hjJ)
    have h := hW b k d u (fun i x ↦ log (c (j + 1) * W i x)) hb2 hb hu (fun i ↦ (hbd i).1)
      (fun i x ↦ (hbd i).2.1 x) (fun i x ↦ (hbd i).2.2 x) (fun i x τ ↦ by simp only [hWinv])
    have hint : ∀ i, ∫ x, exp (log (c (j + 1) * W i x)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        c (j + 1) := fun i ↦ by
      simp only [exp_log (mul_pos (hcpos j) (hW0 i _))]
      rw [integral_const_mul, hWint i, mul_one]
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rwa [mul_div_cancel_left₀ _ hk0.ne'] at h
  have hEc : (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, x ∉ A₀ i} ≤
      η₁ * Γa / (16 * Y) :=
    (measureReal_forall_notMem_inter_le hA fun i ↦ normalBand (u i) b L).trans hband
  have hΔ : ∀ j, 0 ≤ y (j + 1) - y j := fun j ↦ sub_nonneg.2 (hym (Nat.le_succ j))
  have hsumΔ : ∑ j ∈ Finset.range J, (y (j + 1) - y j) = Y := by
    rw [Finset.sum_range_sub, hy0, sub_zero, hyJ]
  have hlow : (1 - η₁ / 8) * Γa - η₁ * Γa / 16 - η₁ * Γa / 16 ≤
      ∑ i, ∫ x, (A₀ i).indicator 1 x * V i x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have h1 : ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (exp (-c (j + 1)) - η₁ * Γa / (16 * Y)) ≤
        ∑ j ∈ Finset.range J, (y (j + 1) - y j) *
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Lev j) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hLevγ j hj) (hΔ j)
    have h2 : ∑ j ∈ Finset.range J, (y (j + 1) - y j) * (exp (-c (j + 1)) - η₁ * Γa / (16 * Y)) =
        ∑ j ∈ Finset.range J, (y (j + 1) - y j) * exp (-c (j + 1)) - η₁ * Γa / 16 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumΔ]
      field_simp
    have h3 : Y * (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, x ∉ A₀ i} ≤
        η₁ * Γa / 16 := by
      calc Y * (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, x ∉ A₀ i}
          ≤ Y * (η₁ * Γa / (16 * Y)) := mul_le_mul_of_nonneg_left hEc hY0.le
        _ = η₁ * Γa / 16 := by field_simp [hY0.ne']
    rw [hyJ] at hIneq
    have h4 : (1 - η₁ / 8) * Γa ≤ ∑ j ∈ Finset.range J, (y (j + 1) - y j) * exp (-c (j + 1)) :=
      hsum
    linarith
  set X := (∑ i, Q i) / k - η₁ * Γa / 16 with hX
  have hQsum : (∑ i, Q i) / k =
      ∑ i, ∫ x, (A₀ i).indicator 1 x * V i x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simp only [hQ, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_div, hpb, div_one]
  have hX1 : (1 - 5 * η₁ / 16) * Γa ≤ X := by
    rw [hX, hQsum]
    linarith
  have hXsq : 0 ≤ (1 - 5 * η₁ / 16) * Γa := mul_nonneg (by linarith) hΓ0.le
  have hsqrt : √K₀ * X ≤ ∑ i, √(noiseStability ρ (A₀ i)) := by
    calc √K₀ * X = ∑ i, gaussianTail b * √K₀ * (Q i - η₁ * Γa / 16) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hX, hb]
          field_simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hSi i
  have hS0 : ∀ i, 0 ≤ noiseStability ρ (A₀ i) := fun i ↦
    noiseStability_nonneg_of_measurableSet (hA₀m i)
  have hCS : (∑ i, √(noiseStability ρ (A₀ i))) ^ 2 ≤ k * ∑ i, noiseStability ρ (A₀ i) := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i ↦ √(noiseStability ρ (A₀ i)))
    simpa only [Finset.card_univ, Fintype.card_fin, sq_sqrt (hS0 _)] using this
  have hK : K₀ * X ^ 2 ≤ (∑ i, √(noiseStability ρ (A₀ i))) ^ 2 := by
    have h0 : 0 ≤ √K₀ * X := mul_nonneg (sqrt_nonneg _) (hXsq.trans hX1)
    have := pow_le_pow_left₀ h0 hsqrt 2
    rwa [mul_pow, sq_sqrt hK₀0] at this
  have hmono : ∑ i, noiseStability ρ (A₀ i) ≤ ∑ i, noiseStability ρ (A i) :=
    Finset.sum_le_sum fun i _ ↦ noiseStability_mono (hA₀m i) (hA.1 i) inter_subset_left
  have hck := simplexConstant_pos hρ1 (by linarith) hk2
  have hratio' : (1 - η₁ / 4) * simplexConstant ρ k ≤ Γa ^ 2 * K₀ / k := by
    rw [le_div_iff₀ hck] at hratio
    rw [hK₀]
    calc (1 - η₁ / 4) * simplexConstant ρ k
        ≤ Γa ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / (√(1 - ρ ^ 2) * k) := hratio
      _ = Γa ^ 2 * (exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2)) / k := by
          field_simp
  have hX2 : (1 - 5 * η₁ / 8) * Γa ^ 2 ≤ X ^ 2 := mul_sq_le_sq_of_le hXsq hX1
  have hfin : (1 - 5 * η₁ / 8) * (Γa ^ 2 * K₀ / k) ≤ ∑ i, noiseStability ρ (A i) := by
    have e : (1 - 5 * η₁ / 8) * (Γa ^ 2 * K₀ / k) = K₀ * ((1 - 5 * η₁ / 8) * Γa ^ 2) / k := by
      ring
    rw [e, div_le_iff₀ hk0]
    have h1 := mul_le_mul_of_nonneg_left hX2 hK₀0
    have h2 := mul_le_mul_of_nonneg_left hmono hk0.le
    linarith
  have h58 : 0 ≤ 1 - 5 * η₁ / 8 := by linarith
  have hfac := mul_le_mul_of_nonneg_left hratio' h58
  have hcoef : 1 - η ≤ (1 - 5 * η₁ / 8) * (1 - η₁ / 4) := sub_le_mul_sub hη₁0.le hη₁η
  calc (1 - η) * simplexConstant ρ k
      ≤ ((1 - 5 * η₁ / 8) * (1 - η₁ / 4)) * simplexConstant ρ k :=
        mul_le_mul_of_nonneg_right hcoef hck.le
    _ = (1 - 5 * η₁ / 8) * ((1 - η₁ / 4) * simplexConstant ρ k) := by ring
    _ ≤ _ := hfac.trans hfin

end B0124
