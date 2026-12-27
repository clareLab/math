module

public import B0172.Stability.Truncation
public import B0172.Stability.ExtraLabelMass

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace symmDiff

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem norm_add_sub_add_sq_le (a b c d : EuclideanSpace ℝ (Fin n)) :
    ‖a + b - (c + d)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b - (c + d)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b - (c + d)‖ ≤ ‖a + b‖ + ‖c + d‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le a b, norm_add_le c d]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

theorem norm_add_sq_le_add (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ^ 2 ≤ (1 + 1 / 2 ^ 26) * ‖x‖ ^ 2 + (1 + 2 ^ 26) * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - 2 ^ 26 * ‖y‖), norm_nonneg x, norm_nonneg y]

theorem sum_norm_sub_sq_le_add (a b c : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∑ m, ‖a m - c m‖ ^ 2 ≤ (1 + 1 / 2 ^ 26) * ∑ m, ‖b m - c m‖ ^ 2 +
      (1 + 2 ^ 26) * ∑ m, ‖a m - b m‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have e : a m - c m = (b m - c m) + (a m - b m) := by abel
  rw [e]
  exact norm_add_sq_le_add _ _

theorem sum_norm_moment_le_of_ae {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ m, MeasurableSet (S m)) {F : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F)
    (hSF : ∀ᵐ x ∂γ, ∑ m, (S m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      F.indicator 1 x) {w : ℝ} (hw : 0 ≤ w) (hwF : 161280 * (γ).real F ^ 3 ≤ w ^ 4) :
    ∑ m, ‖moment (S m)‖ ^ 2 ≤ w * (γ).real F := by
  have hsum := sum_measureReal_le_of_ae (s := Finset.univ) hS hF hSF
  have hone : ∀ m, ‖moment (S m)‖ ^ 2 ≤ w * (γ).real (S m) := by
    intro m
    have hg := (Finset.single_le_sum (f := fun i ↦ (γ).real (S i))
      (fun i _ ↦ measureReal_nonneg) (Finset.mem_univ m)).trans hsum
    have hg0 : 0 ≤ (γ).real (S m) := measureReal_nonneg
    have h8 := norm_moment_pow_eight_le (hS m)
    rw [← pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg hw hg0) four_ne_zero]
    have h3 : (γ).real (S m) ^ 3 ≤ (γ).real F ^ 3 := pow_le_pow_left₀ hg0 hg 3
    calc (‖moment (S m)‖ ^ 2) ^ 4 = ‖moment (S m)‖ ^ 8 := by ring
      _ ≤ 161280 * (γ).real (S m) ^ 7 := h8
      _ = 161280 * (γ).real (S m) ^ 3 * (γ).real (S m) ^ 4 := by ring
      _ ≤ 161280 * (γ).real F ^ 3 * (γ).real (S m) ^ 4 := by gcongr
      _ ≤ w ^ 4 * (γ).real (S m) ^ 4 := by gcongr
      _ = (w * (γ).real (S m)) ^ 4 := by ring
  calc ∑ m, ‖moment (S m)‖ ^ 2 ≤ ∑ m, w * (γ).real (S m) := Finset.sum_le_sum fun m _ ↦ hone m
    _ = w * ∑ m, (γ).real (S m) := (Finset.mul_sum _ _ _).symm
    _ ≤ w * (γ).real F := mul_le_mul_of_nonneg_left hsum hw

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem exp_neg_five_mul_eq (ρ p : ℝ) : exp (-5 * (ρ ^ 2 * p)) = exp (-(5 * ρ ^ 2) * p) := by
  ring_nf

theorem ae_propellerLoss_extra {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) :
    ∀ᵐ x ∂γ, x ∈ (⋃ j, A (σ j))ᶜ → exp (-5) / (4 * π) / 4 * √(planeNormSq u v x) *
      exp (-(5 * ρ ^ 2) * planeNormSq u v x) ≤ propellerLoss ρ u v σ A x := by
  filter_upwards [ae_propellerLoss_bounds hu hv huv hA σ hρ, hA.2] with x hb hxA hx
  obtain ⟨a, ha, -⟩ := hxA
  rw [← exp_neg_five_mul_eq]
  refine hb.2.2 ?_
  have hna : a ∈ (Finset.univ.map σ)ᶜ := by
    rw [Finset.mem_compl, Finset.mem_map]
    rintro ⟨j, -, rfl⟩
    exact hx (mem_iUnion.2 ⟨j, ha⟩)
  simp only [mem_iUnion]
  exact ⟨a, hna, ha⟩

theorem measureReal_symmDiff_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 16) :
    (γ).real (⋃ m, A m ∆ propeller u v σ m) ^ 2 ≤
      63 / (exp (-5) / (4 * π) / 8) * ∫ x, propellerLoss ρ u v σ A x ∂γ := by
  have hρ2 : |ρ| ≤ 1 / 2 := by linarith
  have hP := (propeller_partition_value hu hv huv σ).1
  have hM : MeasurableSet (⋃ m, A m ∆ propeller u v σ m) :=
    MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  have hb := ae_propellerLoss_bounds hu hv huv hA σ hρ2
  have hρsq : ρ ^ 2 ≤ 1 / 256 := by
    have := sq_abs ρ
    nlinarith [abs_nonneg ρ]
  have h := sq_setIntegral_exp_le hu hv huv hM
    (integrable_propellerLoss hu hv huv hA.1 σ (by linarith)) (hb.mono fun x hx ↦ hx.1)
    (κ := exp (-5) / (4 * π) / 8) (c := 5 * ρ ^ 2) (cV := 0) (by positivity) (by positivity)
    le_rfl (by nlinarith) (hb.mono fun x hx hxM ↦ by
      rw [← exp_neg_five_mul_eq]
      exact hx.2.1 hxM)
  simpa only [zero_mul, exp_zero, setIntegral_const, smul_eq_mul, mul_one] using h

theorem measureReal_compl_cube_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 16) :
    (γ).real (⋃ j, A (σ j))ᶜ ^ 3 ≤
      40 * ((∫ x, propellerLoss ρ u v σ A x ∂γ) / (exp (-5) / (4 * π) / 4)) ^ 2 := by
  have hρ2 : |ρ| ≤ 1 / 2 := by linarith
  have hE : MeasurableSet (⋃ j, A (σ j))ᶜ := (MeasurableSet.iUnion fun j ↦ hA.1 (σ j)).compl
  have hb := ae_propellerLoss_bounds hu hv huv hA σ hρ2
  have hρsq : ρ ^ 2 ≤ 1 / 256 := by
    have := sq_abs ρ
    nlinarith [abs_nonneg ρ]
  exact measureReal_cube_le hu hv huv hE
    (integrable_propellerLoss hu hv huv hA.1 σ (by linarith)) (hb.mono fun x hx ↦ hx.1)
    (by positivity) (by positivity) (by nlinarith) (ae_propellerLoss_extra hu hv huv hA σ hρ2)

theorem integral_weightedSliceMass_symmDiff_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 16) :
    ∫ x, weightedSliceMass u v (⋃ m, A m ∆ propeller u v σ m) (8 / 255) x ^ 2 ∂γ ≤
      63 / (exp (-5) / (4 * π) / 8) * ∫ x, propellerLoss ρ u v σ A x ∂γ := by
  have hρ2 : |ρ| ≤ 1 / 2 := by linarith
  have hP := (propeller_partition_value hu hv huv σ).1
  have hM : MeasurableSet (⋃ m, A m ∆ propeller u v σ m) :=
    MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  have hb := ae_propellerLoss_bounds hu hv huv hA σ hρ2
  have hρsq : ρ ^ 2 ≤ 1 / 256 := by
    have := sq_abs ρ
    nlinarith [abs_nonneg ρ]
  exact integral_weightedSliceMass_sq_le hu hv huv hM
    (integrable_propellerLoss hu hv huv hA.1 σ (by linarith)) (hb.mono fun x hx ↦ hx.1)
    (κ := exp (-5) / (4 * π) / 8) (c := 5 * ρ ^ 2) (by positivity) (by positivity)
    (by norm_num) (by nlinarith) (hb.mono fun x hx hxM ↦ by
      rw [← exp_neg_five_mul_eq]
      exact hx.2.1 hxM)

theorem abs_noiseStabilityRemainder_le_loss {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 16) :
    |noiseStabilityRemainder ρ A (propeller u v σ)| ≤
      2 * |ρ| / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8))) *
        ∫ x, propellerLoss ρ u v σ A x ∂γ := by
  have hP := (propeller_partition_value hu hv huv σ).1
  have hM : MeasurableSet (⋃ m, A m ∆ propeller u v σ m) :=
    MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  have h1 := abs_noiseStabilityRemainder_le hA hP hρ (by norm_num) (by norm_num)
  have h2 := integral_indicator_mul_ornsteinUhlenbeck_le hu hv huv hM
  have h3 := integral_weightedSliceMass_symmDiff_sq_le hu hv huv hA σ hρ
  have h0 : 0 ≤ 2 * |ρ| / (1 / 16 : ℝ) ^ 2 := by positivity
  calc |noiseStabilityRemainder ρ A (propeller u v σ)| ≤ 2 * |ρ| / (1 / 16) ^ 2 *
        ∫ x, (⋃ m, A m ∆ propeller u v σ m).indicator 1 x *
          ornsteinUhlenbeck (1 / 16) ((⋃ m, A m ∆ propeller u v σ m).indicator 1) x ∂γ := h1
    _ ≤ 2 * |ρ| / (1 / 16) ^ 2 * (256 / 255 * (63 / (exp (-5) / (4 * π) / 8) *
        ∫ x, propellerLoss ρ u v σ A x ∂γ)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) h0
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

theorem sum_norm_moment_sub_ite_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k) (R : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hwE : 161280 * (γ).real (⋃ j, A (σ j))ᶜ ^ 3 ≤ w ^ 4) :
    ∑ m, ‖moment (A m) - moment (({x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j)).ite (A m)
      (propeller u v σ m))‖ ^ 2 ≤ 8 * (w * (γ).real (⋃ j, A (σ j))ᶜ) +
        32 * (25 * exp (-(8 / 255 * R ^ 2)) *
          ∫ x, weightedSliceMass u v (⋃ m, A m ∆ propeller u v σ m) (8 / 255) x ^ 2 ∂γ) := by
  have hP := (propeller_partition_value hu hv huv σ).1
  have hpl := measurable_planeNormSq (u := u) (v := v)
  have hU : MeasurableSet (⋃ j, A (σ j)) := MeasurableSet.iUnion fun j ↦ hA.1 (σ j)
  have hG : MeasurableSet ({x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j)) :=
    (measurableSet_le hpl measurable_const).inter hU
  have hE : MeasurableSet (⋃ j, A (σ j))ᶜ := hU.compl
  have hM : MeasurableSet (⋃ m, A m ∆ propeller u v σ m) :=
    MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  have hF : MeasurableSet ((⋃ m, A m ∆ propeller u v σ m) ∩ {x | R ^ 2 < planeNormSq u v x}) :=
    hM.inter (measurableSet_lt measurable_const hpl)
  set G := {x | planeNormSq u v x ≤ R ^ 2} ∩ ⋃ j, A (σ j) with hGdef
  set E := (⋃ j, A (σ j))ᶜ with hEdef
  set M := ⋃ m, A m ∆ propeller u v σ m with hMdef
  set F := M ∩ {x | R ^ 2 < planeNormSq u v x} with hFdef
  have hlt : ∀ x, x ∉ G → x ∉ E → R ^ 2 < planeNormSq u v x := by
    intro x hxG hxE
    by_contra h
    push Not at h
    have hxU : x ∈ ⋃ j, A (σ j) := by
      by_contra h'
      exact hxE h'
    exact hxG ⟨h, hxU⟩
  have hS1 : ∀ m, MeasurableSet (((A m \ propeller u v σ m) \ G) ∩ E) := fun m ↦
    (((hA.1 m).diff (hP.1 m)).diff hG).inter hE
  have hS2 : ∀ m, MeasurableSet (((A m \ propeller u v σ m) \ G) \ E) := fun m ↦
    (((hA.1 m).diff (hP.1 m)).diff hG).diff hE
  have hS3 : ∀ m, MeasurableSet (((propeller u v σ m \ A m) \ G) ∩ E) := fun m ↦
    (((hP.1 m).diff (hA.1 m)).diff hG).inter hE
  have hS4 : ∀ m, MeasurableSet (((propeller u v σ m \ A m) \ G) \ E) := fun m ↦
    (((hP.1 m).diff (hA.1 m)).diff hG).diff hE
  have h1 := sum_norm_moment_le_of_ae hS1 hE
    (ae_sum_indicator_le_of_subset hA fun m x hx ↦ ⟨hx.1.1.1, hx.2⟩) hw hwE
  have h3 := sum_norm_moment_le_of_ae hS3 hE
    (ae_sum_indicator_le_of_subset hP fun m x hx ↦ ⟨hx.1.1.1, hx.2⟩) hw hwE
  have h2 := sum_norm_moment_sq_le_slices hu hv huv hS2 hF
    (ae_sum_indicator_le_of_subset hA fun m x hx ↦ ⟨hx.1.1.1,
      mem_iUnion.2 ⟨m, Set.mem_symmDiff.2 (Or.inl ⟨hx.1.1.1, hx.1.1.2⟩)⟩, hlt x hx.1.2 hx.2⟩)
  have h4 := sum_norm_moment_sq_le_slices hu hv huv hS4 hF
    (ae_sum_indicator_le_of_subset hP fun m x hx ↦ ⟨hx.1.1.1,
      mem_iUnion.2 ⟨m, Set.mem_symmDiff.2 (Or.inr ⟨hx.1.1.1, hx.1.1.2⟩)⟩, hlt x hx.1.2 hx.2⟩)
  have hW := integral_normWeightedSliceMass_sq_le hu hv huv hM hF (M := M) (F := F) subset_rfl
  have hpt : ∀ m, ‖moment (A m) - moment (G.ite (A m) (propeller u v σ m))‖ ^ 2 ≤
      4 * (‖moment (((A m \ propeller u v σ m) \ G) ∩ E)‖ ^ 2 +
        ‖moment (((A m \ propeller u v σ m) \ G) \ E)‖ ^ 2 +
        ‖moment (((propeller u v σ m \ A m) \ G) ∩ E)‖ ^ 2 +
        ‖moment (((propeller u v σ m \ A m) \ G) \ E)‖ ^ 2) := by
    intro m
    rw [moment_sub_moment_ite (hA.1 m) (hP.1 m) hG,
      ← moment_inter_add_sdiff (S := (A m \ propeller u v σ m) \ G) hE,
      ← moment_inter_add_sdiff (S := (propeller u v σ m \ A m) \ G) hE]
    exact norm_add_sub_add_sq_le _ _ _ _
  calc ∑ m, ‖moment (A m) - moment (G.ite (A m) (propeller u v σ m))‖ ^ 2 ≤
      ∑ m, 4 * (‖moment (((A m \ propeller u v σ m) \ G) ∩ E)‖ ^ 2 +
        ‖moment (((A m \ propeller u v σ m) \ G) \ E)‖ ^ 2 +
        ‖moment (((propeller u v σ m \ A m) \ G) ∩ E)‖ ^ 2 +
        ‖moment (((propeller u v σ m \ A m) \ G) \ E)‖ ^ 2) := Finset.sum_le_sum fun m _ ↦ hpt m
    _ = 4 * (∑ m, ‖moment (((A m \ propeller u v σ m) \ G) ∩ E)‖ ^ 2 +
        ∑ m, ‖moment (((A m \ propeller u v σ m) \ G) \ E)‖ ^ 2 +
        ∑ m, ‖moment (((propeller u v σ m \ A m) \ G) ∩ E)‖ ^ 2 +
        ∑ m, ‖moment (((propeller u v σ m \ A m) \ G) \ E)‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end Orthonormal

end B0172
