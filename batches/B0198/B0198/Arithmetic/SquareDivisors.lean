module

public import B0198.Arithmetic.RayCount

public section

namespace B0198.Arithmetic

open Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem reciprocal_square_tail {C : ℝ} (hc : 0 < C)
    (bound : ∀ Y : ℝ, 0 ≤ Y → ((idealsUpTo K Y).card : ℝ) ≤ C * Y)
    (s : Finset (IntegralIdeal K)) (T : ℝ) (ht : 0 < T)
    (hs : ∀ d ∈ s, T ≤ idealNorm d) :
    ∑ d ∈ s, (idealNorm d ^ 2)⁻¹ ≤ 4 * C / T := by
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      positivity
    obtain ⟨a, ha, hmin⟩ := exists_min_image s idealNorm h
    let B := idealNorm a
    have hb : 0 < B := idealNorm_pos a
    let P := fun d : IntegralIdeal K => idealNorm d ≤ 2 * B
    have hsub : s.filter (fun d => ¬ P d) ⊂ s := by
      refine ⟨filter_subset _ _, fun h' => ?_⟩
      have he := (mem_filter.mp (h' ha)).2
      exact he (show B ≤ 2 * B by linarith)
    have hsmall : s.filter P ⊆ idealsUpTo K (2 * B) := fun d hd =>
      (mem_idealsUpTo (by positivity) d).mpr (mem_filter.mp hd).2
    have hu := ih _ hsub (2 * B) (by positivity)
      (fun d hd => le_of_not_ge (mem_filter.mp hd).2)
    have hl : ∑ d ∈ s.filter P, (idealNorm d ^ 2)⁻¹ ≤ C * (2 * B) * (B ^ 2)⁻¹ := by
      calc
        _ ≤ ∑ _d ∈ s.filter P, (B ^ 2)⁻¹ := by
          refine sum_le_sum fun d hd => ?_
          have hd' : B ≤ idealNorm d := hmin d (mem_filter.mp hd).1
          gcongr
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (card_le_card hsmall)).trans (bound _ (by positivity)))
            (by positivity)
    rw [← sum_filter_add_sum_filter_not s P]
    refine (add_le_add hl hu).trans ?_
    calc
      _ = 4 * C / B := by field_simp; ring
      _ ≤ _ := by
        have htb : T ≤ B := hs a ha
        gcongr

theorem summable_reciprocal_square (K : Type*) [Field K] [NumberField K] :
    Summable (fun d : IntegralIdeal K => (idealNorm d ^ 2)⁻¹) := by
  obtain ⟨C, hc, bound⟩ := idealCount_linear_bound K
  exact summable_of_sum_le (c := 4 * C / 1) (fun d => by positivity)
    (fun s => reciprocal_square_tail hc bound s 1 one_pos (fun d _ => one_le_idealNorm d))

theorem squareDivisor_tail (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (T Y : ℝ), 0 < T → 0 ≤ Y →
    ∀ s : Finset (IntegralIdeal K), (∀ d ∈ s, T ≤ idealNorm d) →
      (((idealsUpTo K Y).filter (fun I => ∃ d ∈ s, d ^ 2 ∣ I)).card : ℝ) ≤ C * Y / T := by
  obtain ⟨C, hc, bound⟩ := idealCount_linear_bound K
  obtain ⟨D, hd, hu⟩ := squareDivisor_union_bound K
  refine ⟨D * (4 * C), by positivity, fun T Y ht hy s hs => ?_⟩
  refine (hu Y hy s).trans ?_
  rw [mul_right_comm D (4 * C) Y, mul_div_assoc (D * Y)]
  exact mul_le_mul_of_nonneg_left (reciprocal_square_tail hc bound s T ht hs) (by positivity)

end B0198.Arithmetic
