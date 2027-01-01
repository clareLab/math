module

public import B0198.Arithmetic.SharpIdealCount

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

theorem sum_over_rayClasses (χ : RayCharacter K) (hm : χ.modulus = m)
    [Fintype (RayClass m)] (Y : ℝ) :
    ∑ I ∈ idealsUpTo K Y, χ.value I.val =
      ∑ c : RayClass m, (rayCount m (representative c) (fun _ => True) Y : ℂ) *
        χ.value (representative c).val := by
  subst m
  let F := rayIdeals (m := χ.modulus) (fun _ => True) Y
  have he : univ.biUnion F =
      (idealsUpTo K Y).filter fun I => IsCoprime I.val χ.modulus.val := by
    ext I
    simp only [F, rayIdeals, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨c, _, hi, _, hr⟩
      exact ⟨hi, hr.coprime (representative_coprime c)⟩
    · rintro ⟨hi, hc⟩
      exact ⟨classOfIdeal _ _ hc, mem_univ _, hi, trivial, representative_classOfIdeal hc⟩
  have hs : ∑ I ∈ univ.biUnion F, χ.value I.val = ∑ I ∈ idealsUpTo K Y, χ.value I.val := by
    rw [he]
    exact sum_subset (filter_subset _ _) fun I hi hh =>
      χ.vanishes I (fun h => hh (mem_filter.mpr ⟨hi, h⟩))
  rw [← hs, sum_biUnion (rayIdeals_disjoint _ _ _)]
  refine sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ _ ∈ F c, χ.value (representative c).val := by
      refine sum_congr rfl fun I h => χ.eq_of_rayEquivalent ?_
      simp only [F, rayIdeals, mem_filter] at h
      exact h.2.2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, rayCount, Complex.ofReal_natCast]
      rfl

theorem rayClass_sum_zero (χ : RayCharacter K) (hm : χ.modulus = m)
    [Fintype (RayClass m)] (hχ : χ.Nonprincipal) :
    ∑ c : RayClass m, χ.value (representative c).val = 0 := by
  subst m
  obtain ⟨I, hi, hn⟩ := hχ
  let f (c : RayClass χ.modulus) := χ.value (representative c).val
  let e := Equiv.ofBijective (mulRayClass hi)
    ⟨mulRayClass_injective hi, Finite.surjective_of_injective (mulRayClass_injective hi)⟩
  have he (c) : f (e c) = f c * χ.value I.val := by
    have hr := representative_classOfIdeal (I := representative c * I)
      ((representative_coprime c).mul_left hi)
    exact (χ.eq_of_rayEquivalent hr).symm.trans (map_mul χ.value _ _)
  have hh := Equiv.sum_comp e f
  simp_rw [he, ← sum_mul] at hh
  by_contra h
  exact hn ((mul_eq_left₀ h).mp hh)

theorem sharpRaySum_fixed (m : IntegralIdeal K) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : RayCharacter K, χ.modulus = m → χ.Nonprincipal →
      ∀ Y : ℝ, 1 ≤ Y → ‖∑ I ∈ idealsUpTo K Y, χ.value I.val‖ ≤
        C * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  have := finite_rayClass m
  let _ := Fintype.ofFinite (RayClass m)
  obtain ⟨C, hc, h⟩ := sharp_rayClasses m
  refine ⟨Fintype.card (RayClass m) * C + 1, by positivity, fun χ hm hχ Y hy => ?_⟩
  let a := rayCoefficient m * Y
  let r (c : RayClass m) := rayCount m (representative c) (fun _ => True) Y
  let f (c : RayClass m) := χ.value (representative c).val
  have he : ∑ I ∈ idealsUpTo K Y, χ.value I.val =
      ∑ c : RayClass m, ((r c - a : ℝ) : ℂ) * f c := by
    rw [sum_over_rayClasses χ hm]
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [show ∑ c, f c = 0 from rayClass_sum_zero χ hm hχ, mul_zero, sub_zero]
  rw [he]
  have hp := one_pos.trans_le hy
  let B := Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ))
  have hl (c) : ‖((r c - a : ℝ) : ℂ) * f c‖ ≤ C * B := by
    have hf : ‖f c‖ = 1 :=
      χ.norm_eq _ (by rw [hm]; exact representative_coprime c)
    rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact h _ (representative_coprime c) Y hy
  refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => hl c).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end B0198.Arithmetic
