module

public import B0172.Stability.LocalComparison
public import B0172.Stability.Expansion
public import B0172.Stability.MarginBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem cellConstant_le : exp (-5) / (4 * π) ≤ 3 * phi 0 / 2 := by
  have h1 : exp (-5) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have hπ := pi_gt_three
  have hπ2 := pi_lt_d2
  have hφ2 := phi_zero_sq
  have hφ0 := phi_pos 0
  have h9 : (1 : ℝ) / 9 ≤ 1 / (2 * π) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hφ : 1 / 3 ≤ phi 0 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem sqrt_three_mul_inner_cellNormal {u v : EuclideanSpace ℝ (Fin n)} (_hu : ‖u‖ = 1)
    (_hv : ‖v‖ = 1) (_huv : ⟪u, v⟫ = 0) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin n)) :
    √3 * ⟪cellNormal u v i j, x⟫ = ⟪propellerPoint u v i, x⟫ - ⟪propellerPoint u v j, x⟫ := by
  rw [inner_cellNormal (u := u) (v := v), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem smoothedIndicator_propeller_self (σ : Fin 3 ↪ Fin k) (j : Fin 3) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothedIndicator ρ (propeller u v σ (σ j)) x = if ρ = 0 then
      √3 * phi 0 / 2 * ⟪propellerPoint u v j, x⟫ else
      ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x - 1 / 3) := by
  have e : propeller u v σ (σ j) = propellerCell u v j := propeller_apply_self u v σ j
  rw [e, smoothedIndicator]
  split_ifs
  · rw [moment_propellerCell hu hv huv, real_inner_smul_left]
  · rw [measureReal_propellerCell hu hv huv]

omit hu hv huv in
theorem smoothedIndicator_propeller_of_notMem (σ : Fin 3 ↪ Fin k) {m : Fin k}
    (hm : ∀ j, σ j ≠ m) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedIndicator ρ (propeller u v σ m) x = 0 := by
  rw [propeller_apply_of_notMem u v σ hm, smoothedIndicator]
  split_ifs
  · simp [moment]
  · simp [ornsteinUhlenbeck]

theorem smoothedIndicator_sub_eq (σ : Fin 3 ↪ Fin k) (i j : Fin 3) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothedIndicator ρ (propeller u v σ (σ i)) x - smoothedIndicator ρ (propeller u v σ (σ j)) x =
      ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) := by
  rw [smoothedIndicator_propeller_self hu hv huv, smoothedIndicator_propeller_self hu hv huv,
    ite_eq_right hρ, ite_eq_right hρ]
  ring

theorem smoothedIndicator_sub_eq_zero (σ : Fin 3 ↪ Fin k) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothedIndicator 0 (propeller u v σ (σ i)) x - smoothedIndicator 0 (propeller u v σ (σ j)) x =
      3 * phi 0 / 2 * ⟪cellNormal u v i j, x⟫ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hN := sqrt_three_mul_inner_cellNormal hu hv huv i j x
  rw [smoothedIndicator_propeller_self hu hv huv, smoothedIndicator_propeller_self hu hv huv,
    ite_eq_left rfl, ite_eq_left rfl]
  calc √3 * phi 0 / 2 * ⟪propellerPoint u v i, x⟫ - √3 * phi 0 / 2 * ⟪propellerPoint u v j, x⟫
      = √3 * phi 0 / 2 * (√3 * ⟪cellNormal u v i j, x⟫) := by rw [hN]; ring
    _ = √3 * √3 * phi 0 / 2 * ⟪cellNormal u v i j, x⟫ := by ring
    _ = 3 * phi 0 / 2 * ⟪cellNormal u v i j, x⟫ := by rw [h3]

theorem tsub_reflection {i j : Fin 3} (hij : i ≠ j) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) (cellReflection u v i j x) -
      ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) (cellReflection u v i j x) =
    -(ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
      ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) := by
  have hN := norm_cellNormal hu hv huv hij
  rw [← ornsteinUhlenbeck_propellerCell_eq hu hv huv hij ρ x,
    ornsteinUhlenbeck_propellerCell_eq hu hv huv hij ρ (cellReflection u v i j x),
    cellReflection_eq, hyperplaneReflection_hyperplaneReflection hN]
  ring

theorem smoothedIndicator_sub_ge (σ : Fin 3 ↪ Fin k) {i j : Fin 3} (hij : i ≠ j) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / 2) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ propellerCell u v i) :
    exp (-5) / (4 * π) * ⟪cellNormal u v i j, x⟫ * exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤
      smoothedIndicator ρ (propeller u v σ (σ i)) x -
        smoothedIndicator ρ (propeller u v σ (σ j)) x := by
  have ht := inner_cellNormal_nonneg (u := u) (v := v) (j := j) hx
  have hc := cellConstant_le
  rcases lt_trichotomy ρ 0 with hneg | h0 | hpos
  · rw [smoothedIndicator_sub_eq hu hv huv σ i j hneg.ne]
    set R := cellReflection u v i j
    have hRx : 0 ≤ ρ * ⟪cellNormal u v i j, R x⟫ := by
      rw [inner_cellNormal_cellReflection hu hv huv hij]
      nlinarith
    have h := ornsteinUhlenbeck_propellerCell_sub_ge hu hv huv hij hρ (R x) hRx
    rw [tsub_reflection hu hv huv hij, inner_cellNormal_cellReflection hu hv huv hij,
      planeNormSq_cellReflection hu hv huv hij] at h
    have hρ' : 0 < -ρ := by linarith
    rw [show ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) =
      (-(ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x)) / (-ρ) by
      field_simp [hneg.ne], le_div_iff₀ hρ']
    linarith
  · subst h0
    rw [smoothedIndicator_sub_eq_zero hu hv huv]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hc ht
  · rw [smoothedIndicator_sub_eq hu hv huv σ i j hpos.ne']
    have h := ornsteinUhlenbeck_propellerCell_sub_ge hu hv huv hij hρ x (mul_nonneg hpos.le ht)
    rw [show ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) =
      (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) / ρ by
      field_simp [hpos.ne'], le_div_iff₀ hpos]
    linarith

theorem smoothedIndicator_sub_ge_local (σ : Fin 3 ↪ Fin k) {i j : Fin 3} (hij : i ≠ j)
    {ρ R : ℝ} (hρ : |ρ| ≤ 1 / 2) (hR : 0 ≤ R) (hρR : |ρ| * R ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ propellerCell u v i)
    (hxR : planeNormSq u v x ≤ R ^ 2) :
    ⟪cellNormal u v i j, x⟫ * (3 * phi 0 / 2 - 24 * (|ρ| * R)) ≤
      smoothedIndicator ρ (propeller u v σ (σ i)) x -
        smoothedIndicator ρ (propeller u v σ (σ j)) x := by
  have ht := inner_cellNormal_nonneg (u := u) (v := v) (j := j) hx
  rcases lt_trichotomy ρ 0 with hneg | h0 | hpos
  · rw [smoothedIndicator_sub_eq hu hv huv σ i j hneg.ne]
    set R' := cellReflection u v i j
    have hRx : 0 ≤ ρ * ⟪cellNormal u v i j, R' x⟫ := by
      rw [inner_cellNormal_cellReflection hu hv huv hij]
      nlinarith
    have hxR' : planeNormSq u v (R' x) ≤ R ^ 2 := by
      rw [planeNormSq_cellReflection hu hv huv hij]; exact hxR
    have h := ornsteinUhlenbeck_propellerCell_sub_ge_local hu hv huv hij hρ hR hρR (R' x)
      hxR' hRx
    rw [tsub_reflection hu hv huv hij, inner_cellNormal_cellReflection hu hv huv hij] at h
    have hρ' : 0 < -ρ := by linarith
    rw [show ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) =
      (-(ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x)) / (-ρ) by
      field_simp [hneg.ne], le_div_iff₀ hρ']
    linarith
  · subst h0
    rw [smoothedIndicator_sub_eq_zero hu hv huv]
    simp only [abs_zero, zero_mul, mul_zero, sub_zero]
    linarith
  · rw [smoothedIndicator_sub_eq hu hv huv σ i j hpos.ne']
    have h := ornsteinUhlenbeck_propellerCell_sub_ge_local hu hv huv hij hρ hR hρR x hxR
      (mul_nonneg hpos.le ht)
    rw [show ρ⁻¹ * (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) =
      (ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x) / ρ by
      field_simp [hpos.ne'], le_div_iff₀ hpos]
    linarith

theorem sum_smoothedIndicator_propeller (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin 3, smoothedIndicator ρ (propeller u v σ (σ j)) x = 0 := by
  by_cases h0 : ρ = 0
  · simp only [smoothedIndicator_propeller_self hu hv huv, ite_eq_left h0]
    rw [← Finset.mul_sum, sum_inner_propellerPoint, mul_zero]
  · simp only [smoothedIndicator_propeller_self hu hv huv, ite_eq_right h0]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hlin := fun j : Fin 3 ↦ linearGrowth_indicator (measurableSet_propellerCell u v j)
    have hs := ornsteinUhlenbeck_sum (n := n) Finset.univ hlin (fun _ ↦ 1) ρ x
    simp only [one_mul] at hs
    have hae : (fun y ↦ ∑ j : Fin 3, (propellerCell u v j).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) y) =ᵐ[γ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [sum_indicator_eq_one (isPartition_propellerCell hu hv huv)] with y hy
      exact hy
    rw [← hs, ornsteinUhlenbeck_congr_ae hρ hae, ornsteinUhlenbeck_const]
    simp

omit hu hv huv in
theorem sqrt_planeNormSq_le_two_mul {i : Fin 3} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ propellerCell u v i) :
    √(planeNormSq u v x) ≤ 2 * ⟪propellerPoint u v i, x⟫ := by
  have E1 := sum_inner_propellerPoint u v x
  have E2 := sum_inner_propellerPoint_sq u v x
  have hall := mem_propellerCell.1 hx
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  rw [Fin.sum_univ_three] at E1 E2
  have hnn : 0 ≤ ⟪propellerPoint u v i, x⟫ := by linarith
  have hY : planeNormSq u v x ≤ (2 * ⟪propellerPoint u v i, x⟫) ^ 2 := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]
  calc √(planeNormSq u v x) ≤ √((2 * ⟪propellerPoint u v i, x⟫) ^ 2) := Real.sqrt_le_sqrt hY
    _ = 2 * ⟪propellerPoint u v i, x⟫ := Real.sqrt_sq (by linarith)

theorem smoothedIndicator_self_ge (σ : Fin 3 ↪ Fin k) {i : Fin 3} {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ propellerCell u v i) :
    exp (-5) / (4 * π) / 4 * √(planeNormSq u v x) * exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤
      smoothedIndicator ρ (propeller u v σ (σ i)) x := by
  have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hρ; exact ⟨by linarith, by linarith⟩
  obtain ⟨j, l, hij, hil, hcases⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧
      ∀ f : Fin 3 → ℝ, ∑ a, f a = f i + f j + f l := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]⟩
    · exact ⟨0, 2, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨0, 1, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  have hS := sum_smoothedIndicator_propeller hu hv huv σ hρ' x
  rw [hcases (fun a ↦ smoothedIndicator ρ (propeller u v σ (σ a)) x)] at hS
  have hj := smoothedIndicator_sub_ge hu hv huv σ hij hρ hx
  have hl := smoothedIndicator_sub_ge hu hv huv σ hil hρ hx
  have E1 := sum_inner_propellerPoint u v x
  rw [hcases (fun a ↦ ⟪propellerPoint u v a, x⟫)] at E1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsum : ⟪cellNormal u v i j, x⟫ + ⟪cellNormal u v i l, x⟫ =
      √3 * ⟪propellerPoint u v i, x⟫ := by
    have hs : (√3 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hs
    rw [mul_add, sqrt_three_mul_inner_cellNormal hu hv huv,
      sqrt_three_mul_inner_cellNormal hu hv huv, ← mul_assoc, h3]
    linarith
  have hsq := sqrt_planeNormSq_le_two_mul hx
  have hc0 : 0 ≤ exp (-5) / (4 * π) := by positivity
  have he0 := (exp_pos (-5 * (ρ ^ 2 * planeNormSq u v x))).le
  have hp : 0 ≤ ⟪propellerPoint u v i, x⟫ := by
    linarith [Real.sqrt_nonneg (planeNormSq u v x)]
  have h36 : 1 / 2 ≤ √3 / 3 := by
    have := one_le_sqrt_three
    nlinarith
  have hkey : exp (-5) / (4 * π) * (√3 * ⟪propellerPoint u v i, x⟫) *
      exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤
        3 * smoothedIndicator ρ (propeller u v σ (σ i)) x := by
    rw [← hsum]
    linarith
  have hfin : exp (-5) / (4 * π) / 4 * √(planeNormSq u v x) ≤
      exp (-5) / (4 * π) * (√3 * ⟪propellerPoint u v i, x⟫) / 3 := by
    have a1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ exp (-5) / (4 * π) / 4 by positivity)
    have a2 := mul_le_mul_of_nonneg_left h36 (mul_nonneg hc0 hp)
    linarith
  have := mul_le_mul_of_nonneg_right hfin he0
  linarith

end Orthonormal

end B0172
