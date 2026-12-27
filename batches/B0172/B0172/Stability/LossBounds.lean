module

public import B0172.Stability.PropellerScores
public import B0172.Stability.RemainderBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace symmDiff

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def propellerLoss (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ m, ((propeller u v σ m).indicator 1 x - (A m).indicator 1 x) *
    smoothedIndicator ρ (propeller u v σ m) x

theorem linearGrowth_smoothedIndicator {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : MeasurableSet P) {ρ : ℝ} (hρ : |ρ| ≤ 1) : LinearGrowth (smoothedIndicator ρ P) := by
  by_cases h0 : ρ = 0
  · have e : smoothedIndicator ρ P = fun x ↦ ⟪moment P, x⟫ := by
      funext x; simp [smoothedIndicator, h0]
    rw [e]; exact linearGrowth_inner _
  · have e : smoothedIndicator ρ P = fun x ↦ ρ⁻¹ * (ornsteinUhlenbeck ρ (P.indicator 1) x -
        (γ).real P) := by
      funext x; simp [smoothedIndicator, h0]
    rw [e]
    exact ((linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hP) hρ).sub
      (linearGrowth_const _)).const_mul _

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem ae_propellerLoss_eq {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin 3 ↪ Fin k) (ρ : ℝ) :
    ∀ᵐ x ∂γ, ∃ a : Fin k, ∃ j : Fin 3, x ∈ A a ∧ x ∈ propellerCell u v j ∧
      (∀ m, x ∈ A m → m = a) ∧ (∀ m, x ∈ propeller u v σ m → m = σ j) ∧
      propellerLoss ρ u v σ A x = smoothedIndicator ρ (propeller u v σ (σ j)) x -
        smoothedIndicator ρ (propeller u v σ a) x := by
  have hP := (propeller_partition_value hu hv huv σ).1
  filter_upwards [hA.2, hP.2] with x ⟨a, ha, hau⟩ ⟨b, hb, hbu⟩
  change x ∈ A a at ha
  change x ∈ propeller u v σ b at hb
  have hbj : ∃ j, σ j = b := by
    by_contra hne
    push Not at hne
    rw [propeller_apply_of_notMem u v σ hne] at hb
    exact hb
  obtain ⟨j, rfl⟩ := hbj
  have hxj : x ∈ propellerCell u v j := by
    have := propeller_apply_self u v σ j
    rw [this] at hb
    exact hb
  refine ⟨a, j, ha, hxj, hau, hbu, ?_⟩
  unfold propellerLoss
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_eq_single (σ j), Finset.sum_eq_single a]
  · simp only [indicator_of_mem hb, indicator_of_mem ha, Pi.one_apply, one_mul]
  · intro m _ hm
    rw [indicator_of_notMem (fun h ↦ hm (hau m h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h
  · intro m _ hm
    rw [indicator_of_notMem (fun h ↦ hm (hbu m h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ae_propellerLoss_bounds {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) :
    ∀ᵐ x ∂γ, 0 ≤ propellerLoss ρ u v σ A x ∧
      (x ∈ ⋃ m, A m ∆ propeller u v σ m → exp (-5) / (4 * π) / 8 * propellerMargin u v x *
        exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤ propellerLoss ρ u v σ A x) ∧
      (x ∈ ⋃ m ∈ (Finset.univ.map σ)ᶜ, A m → exp (-5) / (4 * π) / 4 * √(planeNormSq u v x) *
        exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤ propellerLoss ρ u v σ A x) := by
  filter_upwards [ae_propellerLoss_eq hu hv huv hA σ ρ] with x ⟨a, j, ha, hxj, hau, hbu, hL⟩
  set c := exp (-5) / (4 * π)
  have hc0 : 0 ≤ c := by positivity
  have he0 := (exp_pos (-5 * (ρ ^ 2 * planeNormSq u v x))).le
  have hself := smoothedIndicator_self_ge hu hv huv σ hρ hxj
  have hsq0 := Real.sqrt_nonneg (planeNormSq u v x)
  have hmarg := propellerMargin_le_sqrt (u := u) (v := v) x
  have h38 : √3 / 8 ≤ 1 / 4 := by
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  by_cases hmain : ∃ i, σ i = a
  · obtain ⟨i, rfl⟩ := hmain
    by_cases hij : i = j
    · subst hij
      rw [hL, sub_self]
      refine ⟨le_rfl, fun hx ↦ ?_, fun hx ↦ ?_⟩
      · exfalso
        obtain ⟨m, hm⟩ := mem_iUnion.1 hx
        rcases Set.mem_symmDiff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hau m h1
          subst this
          exact h2 (by rw [propeller_apply_self]; exact hxj)
        · have := hbu m h1
          subst this
          exact h2 ha
      · exfalso
        simp only [mem_iUnion] at hx
        obtain ⟨m, hm, hxm⟩ := hx
        have := hau m hxm
        subst this
        exact (Finset.mem_compl.1 hm) (Finset.mem_map_of_mem σ (Finset.mem_univ i))
    · have hji : j ≠ i := Ne.symm hij
      have hd := smoothedIndicator_sub_ge hu hv huv σ hji hρ hxj
      have ht := inner_cellNormal_nonneg (u := u) (v := v) (j := i) hxj
      rw [hL]
      refine ⟨le_trans (mul_nonneg (mul_nonneg hc0 ht) he0) hd, fun _ ↦ ?_, fun hx ↦ ?_⟩
      · have hm := propellerMargin_le_sub (u := u) (v := v) hji hxj
        rw [← sqrt_three_mul_inner_cellNormal hu hv huv] at hm
        have h2 : √3 ≤ 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
        have h8 : c / 8 * propellerMargin u v x ≤ c * ⟪cellNormal u v j i, x⟫ := by
          have a1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ c / 8 by positivity)
          have a2 := mul_le_mul_of_nonneg_left h2
            (show 0 ≤ c / 8 * ⟪cellNormal u v j i, x⟫ by positivity)
          nlinarith [mul_nonneg hc0 ht]
        exact le_trans (mul_le_mul_of_nonneg_right h8 he0) hd
      · exfalso
        simp only [mem_iUnion] at hx
        obtain ⟨m, hm, hxm⟩ := hx
        have := hau m hxm
        subst this
        exact (Finset.mem_compl.1 hm) (Finset.mem_map_of_mem σ (Finset.mem_univ i))
  · push Not at hmain
    rw [hL, smoothedIndicator_propeller_of_notMem σ hmain, sub_zero]
    refine ⟨le_trans (mul_nonneg (mul_nonneg (by positivity) hsq0) he0) hself, fun _ ↦ ?_,
      fun _ ↦ hself⟩
    have h8 : c / 8 * propellerMargin u v x ≤ c / 4 * √(planeNormSq u v x) := by
      have := mul_le_mul_of_nonneg_left hmarg (show 0 ≤ c / 8 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h38 (mul_nonneg hc0 hsq0)]
    exact le_trans (mul_le_mul_of_nonneg_right h8 he0) hself

theorem ae_propellerLoss_local {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin 3 ↪ Fin k) {ρ R : ℝ} (hρ : |ρ| ≤ 1 / 2) (hR : 0 ≤ R) (hρR : |ρ| * R ≤ 1) :
    ∀ᵐ x ∂γ, (∃ i, x ∈ A (σ i)) → planeNormSq u v x ≤ R ^ 2 →
      propellerLoss 0 u v σ A x * (1 - 16 * (|ρ| * R) / phi 0) ≤ propellerLoss ρ u v σ A x := by
  filter_upwards [ae_propellerLoss_eq hu hv huv hA σ ρ, ae_propellerLoss_eq hu hv huv hA σ 0]
    with x ⟨a, j, ha, hxj, hau, hbu, hL⟩ ⟨a', j', ha', hxj', hau', hbu', hL'⟩
  rintro ⟨i, hi⟩ hxR
  have e1 : a = σ i := hau _ hi |>.symm
  have e2 : a' = σ i := hau' _ hi |>.symm
  have e3 : σ j' = σ j := hbu _ (by rw [propeller_apply_self]; exact hxj')
  have ej : j' = j := σ.injective e3
  subst e1 e2
  rw [ej] at hL'
  rw [hL, hL']
  have hφ := phi_pos 0
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    rw [smoothedIndicator_sub_eq_zero hu hv huv]
    have hd := smoothedIndicator_sub_ge_local hu hv huv σ hji hρ hR hρR hxj hxR
    have e : 3 * phi 0 / 2 * ⟪cellNormal u v j i, x⟫ * (1 - 16 * (|ρ| * R) / phi 0) =
        ⟪cellNormal u v j i, x⟫ * (3 * phi 0 / 2 - 24 * (|ρ| * R)) := by
      field_simp
      ring
    rw [e]
    exact hd

theorem integrable_propellerLoss {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ m, MeasurableSet (A m)) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Integrable (propellerLoss ρ u v σ A) γ := by
  have hP := (propeller_partition_value hu hv huv σ).1
  unfold propellerLoss
  exact integrable_finsetSum _ fun m _ ↦
    ((linearGrowth_indicator (hP.1 m)).sub (linearGrowth_indicator (hA m))).integrable_mul
      (linearGrowth_smoothedIndicator (hP.1 m) hρ)

theorem integral_propellerLoss {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ m, MeasurableSet (A m)) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∫ x, propellerLoss ρ u v σ A x ∂γ = -∑ m, ∫ x, ((A m).indicator 1 x -
      (propeller u v σ m).indicator 1 x) * smoothedIndicator ρ (propeller u v σ m) x ∂γ := by
  have hP := (propeller_partition_value hu hv huv σ).1
  unfold propellerLoss
  rw [integral_finsetSum _ fun m _ ↦
    ((linearGrowth_indicator (hP.1 m)).sub (linearGrowth_indicator (hA m))).integrable_mul
      (linearGrowth_smoothedIndicator (hP.1 m) hρ), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

end Orthonormal

end B0172
