module

public import B0198.Arithmetic.RayDiscrepancy

public section

namespace B0198.Arithmetic

open NumberField Finset Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

theorem rayCoefficient_sum_le (m : IntegralIdeal K) [Fintype (RayClass m)] :
    Fintype.card (RayClass m) * rayCoefficient m ≤ dedekindZeta_residue K := by
  have h := ray_count_sum_limit (rayCount_limit m) univ
  rw [card_univ] at h
  apply le_of_tendsto_of_tendsto h (idealCount_limit K)
  filter_upwards [eventually_gt_atTop 0] with Y hy
  apply div_le_div_of_nonneg_right _ hy.le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro I hi
  obtain ⟨_, _, hi'⟩ := mem_biUnion.mp hi
  simp only [rayIdeals, mem_filter] at hi'
  exact hi'.1

theorem RayCharacter.norm_le_one (χ : RayCharacter K) (I : IntegralIdeal K) :
    ‖χ.value I.val‖ ≤ 1 := by
  by_cases h : IsCoprime I.val χ.modulus.val
  · exact (χ.norm_eq I h).le
  rw [χ.vanishes I h, norm_zero]
  exact zero_le_one

theorem raySum_relative (χ : RayCharacter K) (hχ : χ.Nonprincipal)
    {Y E : ℝ} (hy : 0 < Y) (he : 0 ≤ E)
    (h : ∀ J : IntegralIdeal K, IsCoprime J.val χ.modulus.val →
      |rayCount χ.modulus J (fun _ => True) Y / Y - rayCoefficient χ.modulus| ≤
        E * rayCoefficient χ.modulus) :
    ‖∑ I ∈ idealsUpTo K Y, χ.value I.val‖ ≤ E * dedekindZeta_residue K * Y := by
  let m := χ.modulus
  have := finite_rayClass m
  let _ := Fintype.ofFinite (RayClass m)
  let a := rayCoefficient m * Y
  let r (c : RayClass m) := rayCount m (representative c) (fun _ => True) Y
  let f (c : RayClass m) := χ.value (representative c).val
  have hh : ∑ I ∈ idealsUpTo K Y, χ.value I.val =
      ∑ c : RayClass m, ((r c - a : ℝ) : ℂ) * f c := by
    rw [sum_over_rayClasses χ (show χ.modulus = m from rfl)]
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [show ∑ c, f c = 0 from rayClass_sum_zero χ rfl hχ, mul_zero, sub_zero]
  rw [hh]
  have hl (c) : ‖((r c - a : ℝ) : ℂ) * f c‖ ≤ E * rayCoefficient m * Y := by
    have hf : ‖f c‖ = 1 := χ.norm_eq _ (representative_coprime c)
    rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hb := h _ (representative_coprime c)
    rw [div_sub' hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy, mul_comm Y] at hb
    exact hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => hl c).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, mul_left_comm _ E]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rayCoefficient_sum_le m) he)
    hy.le

theorem sharpRaySumFixedField : Statements.SharpRaySumFixedField := by
  intro K _ _
  obtain ⟨C, hc, h⟩ := rayCount_discrepancy K
  obtain ⟨D, hd, hD⟩ := bounded_inverse_class K
  obtain ⟨B, hb, hB⟩ := idealCount_linear_bound K
  let κ := dedekindZeta_residue K
  have hk : 0 < κ := dedekindZeta_residue_pos K
  let A := max (C * D * κ) (B * D)
  have ha : 0 < A := (mul_pos hb hd).trans_le (le_max_right _ _)
  refine ⟨A, ha, fun χ hχ Y hy => ?_⟩
  let M := idealNorm χ.modulus
  have hm : 0 < M := idealNorm_pos _
  let R := Y ^ (1 / (Module.finrank ℚ K : ℝ))
  have hp := one_pos.trans_le hy
  have hr : 0 < R := by unfold R; positivity
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc, mul_div_right_comm]
  rcases le_total (M * D) R with hl | hl
  · have hh (J : IntegralIdeal K) (hj : IsCoprime J.val χ.modulus.val) :
        |rayCount χ.modulus J (fun _ => True) Y / Y - rayCoefficient χ.modulus| ≤
          C * (M * D) / R * rayCoefficient χ.modulus := by
      obtain ⟨L, hl', he⟩ := hD J
      have hle : idealNorm (χ.modulus * L) ≤ M * D := by
        rw [idealNorm_mul]
        exact mul_le_mul_of_nonneg_left hl' hm.le
      exact (h _ _ _ hj he Y hy (hle.trans hl)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle hc.le) hr.le) (rayCoefficient_pos _).le)
    refine (raySum_relative χ hχ hp (by positivity) hh).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [div_mul_eq_mul_div, mul_comm M D, ← mul_assoc C, mul_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le) hr.le
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun I _ => χ.norm_le_one I).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]
    refine (hB Y hp.le).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    apply (le_div_iff₀ hr).mpr
    refine (mul_le_mul_of_nonneg_left hl hb.le).trans ?_
    rw [mul_comm M D, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le

end B0198.Arithmetic
