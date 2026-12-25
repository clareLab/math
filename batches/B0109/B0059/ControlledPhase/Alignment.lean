module

public import B0059.ControlledPhase.Chars

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section

theorem exists_re_mul_stdAddChar_ge (b : ℂ) :
    ∃ a : ZMod 4, (7 / 10 : ℝ) * ‖b‖ ≤ (b * ZMod.stdAddChar a).re := by
  have h1 : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) = Complex.I := stdAddChar_one_four
  have h2 : (ZMod.stdAddChar (2 : ZMod 4) : ℂ) = -1 := by
    rw [show (2 : ZMod 4) = 1 + 1 by decide, AddChar.map_add_eq_mul, h1, Complex.I_mul_I]
  have h3 : (ZMod.stdAddChar (3 : ZMod 4) : ℂ) = -Complex.I := by
    rw [show (3 : ZMod 4) = 2 + 1 by decide, AddChar.map_add_eq_mul, h2, h1, neg_one_mul]
  have hn : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hb : 0 ≤ 7 / 10 * ‖b‖ := by positivity
  by_cases hri : b.im ^ 2 ≤ b.re ^ 2
  · have hr : (7 / 10 * ‖b‖) ^ 2 ≤ b.re ^ 2 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    rw [sq_le_sq, abs_of_nonneg hb] at hr
    by_cases hs : 0 ≤ b.re
    · refine ⟨0, ?_⟩
      rw [AddChar.map_zero_eq_one, mul_one]
      rwa [abs_of_nonneg hs] at hr
    · refine ⟨2, ?_⟩
      rw [h2, mul_neg_one, Complex.neg_re]
      rwa [abs_of_neg (not_le.mp hs)] at hr
  · have hi : (7 / 10 * ‖b‖) ^ 2 ≤ b.im ^ 2 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    rw [sq_le_sq, abs_of_nonneg hb] at hi
    by_cases hs : 0 ≤ b.im
    · refine ⟨3, ?_⟩
      rw [h3, mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg]
      rwa [abs_of_nonneg hs] at hi
    · refine ⟨1, ?_⟩
      rw [h1, Complex.mul_I_re]
      rwa [abs_of_neg (not_le.mp hs)] at hi

theorem exists_target_phase_aligned (v : Fin 4 → ℂ) : ∃ w : Target,
    (31 / 40 : ℝ) * ∑ j, ‖v j‖ ≤ ‖∑ j, star (v j) * phase w j‖ := by
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  by_cases hz : ‖v j₀‖ = 0
  · refine ⟨fun _ => 0, ?_⟩
    have h0 : ∀ j, ‖v j‖ = 0 := fun j =>
      le_antisymm ((hj₀ j (Finset.mem_univ j)).trans hz.le) (norm_nonneg _)
    simp only [h0, Finset.sum_const_zero, mul_zero]
    exact norm_nonneg _
  have hμ : 0 < ‖v j₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hμc : ((‖v j₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hne : ‖v j₀ / ((‖v j₀‖ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ, div_self hz]
  have h0 : v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * star (v j₀) = ((‖v j₀‖ : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, mul_star_self_eq, Complex.ofReal_pow, pow_two, mul_div_assoc,
      div_self hμc, mul_one]
  choose f hf using fun j => exists_re_mul_stdAddChar_ge (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * star (v j))
  obtain ⟨a, ha0, ha1⟩ : ∃ a : Fin 4 → ZMod 4, a j₀ = 0 ∧ ∀ j, j ≠ j₀ → a j = f j :=
    ⟨fun j => if j = j₀ then 0 else f j, by simp, fun j hj => by simp [hj]⟩
  have hterm : ∀ j, (7 / 10 : ℝ) * ‖v j‖ + (if j = j₀ then (3 / 10 : ℝ) * ‖v j₀‖ else 0) ≤
      (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * (star (v j) * ZMod.stdAddChar (a j))).re := by
    intro j
    by_cases hj : j = j₀
    · rw [hj, ite_eq_left rfl, ha0, AddChar.map_zero_eq_one, mul_one, h0, Complex.ofReal_re]
      linarith
    · rw [ite_eq_right hj, add_zero, ha1 j hj, ← mul_assoc]
      have h := hf j
      rwa [norm_mul, hne, one_mul, norm_star] at h
  obtain ⟨w, e, hw⟩ := exists_phase_rep a
  refine ⟨w, ?_⟩
  have hS : ∑ j, star (v j) * ZMod.stdAddChar (a j) =
      ZMod.stdAddChar e * ∑ j, star (v j) * phase w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j]; ring
  have hnorm : ‖∑ j, star (v j) * ZMod.stdAddChar (a j)‖ = ‖∑ j, star (v j) * phase w j‖ := by
    rw [hS, norm_mul, norm_stdAddChar, one_mul]
  have hre : (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * ∑ j, star (v j) * ZMod.stdAddChar (a j)).re ≤
      ‖∑ j, star (v j) * ZMod.stdAddChar (a j)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hne, one_mul]
  have hsum : (7 / 10 : ℝ) * ∑ j, ‖v j‖ + 3 / 10 * ‖v j₀‖ ≤
      (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * ∑ j, star (v j) * ZMod.stdAddChar (a j)).re := by
    have e : (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * ∑ j, star (v j) * ZMod.stdAddChar (a j)).re =
        ∑ j, (v j₀ / ((‖v j₀‖ : ℝ) : ℂ) * (star (v j) * ZMod.stdAddChar (a j))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
    rw [e]
    calc (7 / 10 : ℝ) * ∑ j, ‖v j‖ + 3 / 10 * ‖v j₀‖
        = ∑ j, ((7 / 10 : ℝ) * ‖v j‖ + (if j = j₀ then (3 / 10 : ℝ) * ‖v j₀‖ else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀),
            Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  have hmax : ∑ j, ‖v j‖ ≤ 4 * ‖v j₀‖ := by
    calc ∑ j, ‖v j‖ ≤ ∑ _j : Fin 4, ‖v j₀‖ :=
          Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
      _ = 4 * ‖v j₀‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  rw [← hnorm]
  linarith

end

end B0059
