module

public import B0198.Sums.Defs
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Sums Finset
open scoped BigOperators

variable {A B : Type} [Fintype A] [Fintype B]

theorem majorant_add {F F' : A → B → ℂ} {K K' : ℝ} (h : majorant F K) (h' : majorant F' K') :
    majorant (fun a b => F a b + F' a b) (K + K') := by
  intro u v hu hv
  have e : (𝔼 a, 𝔼 b, u a * v b * (F a b + F' a b)) =
      (𝔼 a, 𝔼 b, u a * v b * F a b) + 𝔼 a, 𝔼 b, u a * v b * F' a b := by
    simp only [mul_add, expect_add_distrib]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h u v hu hv) (h' u v hu hv))

theorem majorant_congr {F F' : A → B → ℂ} {K : ℝ} (h : majorant F K) (e : ∀ a b, F a b = F' a b) :
    majorant F' K := by
  have : F = F' := funext fun a => funext fun b => e a b
  exact this ▸ h

theorem majorant_mono {F : A → B → ℂ} {K K' : ℝ} (h : majorant F K) (hK : K ≤ K') :
    majorant F K' := fun u v hu hv => (h u v hu hv).trans hK

theorem majorant_of_rows [DecidableEq A] {F : A → B → ℂ} (R : Finset A)
    (hF : ∀ a b, a ∉ R → F a b = 0) (hF1 : ∀ a b, ‖F a b‖ ≤ 1) :
    majorant F (R.card / Fintype.card A) := by
  intro u v hu hv
  have hpt : ∀ a b, ‖u a * v b * F a b‖ ≤ if a ∈ R then 1 else 0 := by
    intro a b
    by_cases ha : a ∈ R
    · rw [ite_eq_left ha, norm_mul, norm_mul]
      calc ‖u a‖ * ‖v b‖ * ‖F a b‖ ≤ 1 * 1 * 1 := by
            gcongr
            · exact hu a
            · exact hv b
            · exact hF1 a b
        _ = 1 := by ring
    · rw [ite_eq_right ha, hF a b ha, mul_zero, norm_zero]
  calc ‖𝔼 a, 𝔼 b, u a * v b * F a b‖ ≤ 𝔼 a, ‖𝔼 b, u a * v b * F a b‖ :=
        RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 a, 𝔼 b, ‖u a * v b * F a b‖ := expect_le_expect fun a _ => RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 a, 𝔼 _b : B, (if a ∈ R then (1 : ℝ) else 0) :=
        expect_le_expect fun a _ => expect_le_expect fun b _ => hpt a b
    _ ≤ 𝔼 a, (if a ∈ R then (1 : ℝ) else 0) := by
        refine expect_le_expect fun a _ => ?_
        by_cases hB : Nonempty B
        · rw [Fintype.expect_const]
        · rw [not_nonempty_iff] at hB
          simp only [univ_eq_empty, expect_empty]
          split_ifs <;> norm_num
    _ = R.card / Fintype.card A := by
        rw [Fintype.expect_eq_sum_div_card, sum_boole]
        simp

end B0198.Moment.Means
