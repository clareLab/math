module

public import B0172.Trigonometric.SineInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace B0172

open Real Set

theorem sin_sub_mul_cos_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ sin θ - θ * cos θ := by
  have h := le_of_hasDerivAt_nonneg (f := fun t ↦ sin t - t * cos t) (f' := fun t ↦ t * sin t)
    (fun t ↦ ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv
      (by ring)) h0
    (fun t ht ↦ mul_nonneg ht.1.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans hπ)))
  simpa using h

theorem monotoneOn_div_sin : MonotoneOn (fun θ ↦ θ / sin θ) (Ioo 0 π) := by
  have hs : ∀ θ ∈ Ioo 0 π, sin θ ≠ 0 := fun θ hθ ↦ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 π)
    (fun θ hθ ↦ (continuousAt_id.div continuous_sin.continuousAt (hs θ hθ)).continuousWithinAt)
    (fun θ hθ ↦ ((hasDerivAt_id' θ).div (hasDerivAt_sin θ)
      (hs θ (interior_subset hθ))).hasDerivWithinAt) ?_
  intro θ hθ
  rw [interior_Ioo] at hθ
  have := sin_sub_mul_cos_nonneg hθ.1.le hθ.2.le
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem arccos_le_of_cos_le {x A : ℝ} (hA0 : 0 ≤ A) (hAπ : A ≤ π) (h : cos A ≤ x) :
    arccos x ≤ A := by
  have := antitone_arccos h
  rwa [arccos_cos hA0 hAπ] at this

theorem le_arccos_of_le_cos {x B : ℝ} (hB0 : 0 ≤ B) (hBπ : B ≤ π) (h : x ≤ cos B) :
    B ≤ arccos x := by
  have := antitone_arccos h
  rwa [arccos_cos hB0 hBπ] at this

theorem arccos_sq_add_arccos_sq_lt {a b A B δ : ℝ} (ha : 1 / 3 ≤ a) (hδa : a ≤ δ) (hδb : δ ≤ b)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 3) (hB0 : 0 ≤ B) (hB1 : B ≤ 3)
    (hA : 1 - A ^ 2 / 2 + A ^ 4 / 24 - A ^ 6 / 720 + A ^ 8 / 40320 ≤ (3 * a ^ 2 - 1) / 2)
    (hB : b ≤ 1 - B ^ 2 / 2 + B ^ 4 / 24 - B ^ 6 / 720)
    (hnum : 3 * A ^ 2 + 3 * (3.141593 - B) ^ 2 < 9 / 4 * 3.141592 ^ 2) :
    3 * arccos ((3 * δ ^ 2 - 1) / 2) ^ 2 + 3 * arccos (-δ) ^ 2 < 9 * π ^ 2 / 4 := by
  have hpi0 := pi_gt_d6
  have hpi1 := pi_lt_d6
  have hα : arccos ((3 * δ ^ 2 - 1) / 2) ≤ A := by
    have h1 : (3 * a ^ 2 - 1) / 2 ≤ (3 * δ ^ 2 - 1) / 2 := by nlinarith
    exact (antitone_arccos h1).trans (arccos_le_of_cos_le hA0 (by linarith)
      ((cos_le_taylor_eight hA0).trans hA))
  have hβ : arccos (-δ) ≤ π - B := by
    have h1 : -b ≤ -δ := by linarith
    have h2 : B ≤ arccos b := le_arccos_of_le_cos hB0 (by linarith)
      (hB.trans (cos_taylor_six_le hB0))
    have := antitone_arccos h1
    rw [arccos_neg b] at this
    linarith
  have hα0 := arccos_nonneg ((3 * δ ^ 2 - 1) / 2)
  have hβ0 := arccos_nonneg (-δ)
  have e1 : arccos ((3 * δ ^ 2 - 1) / 2) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hα0 hα 2
  have e2 : arccos (-δ) ^ 2 ≤ (3.141593 - B) ^ 2 :=
    pow_le_pow_left₀ hβ0 (by linarith) 2
  have e3 : 3.141592 ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi0 (by norm_num) (by norm_num)
  linarith

theorem mul_div_sin_arccos_lt {a b U A δ : ℝ} (ha : 7 / 10 ≤ a) (hδa : a ≤ δ) (hδb : δ ≤ b)
    (hδ1 : δ < 1) (hU0 : 0 ≤ U) (hU1 : U ≤ 3) (hA0 : 0 ≤ A) (hA1 : A ≤ 3)
    (hU : 1 - U ^ 2 / 2 + U ^ 4 / 24 - U ^ 6 / 720 + U ^ 8 / 40320 ≤ a)
    (hA : 1 - A ^ 2 / 2 + A ^ 4 / 24 - A ^ 6 / 720 + A ^ 8 / 40320 ≤ (3 * a ^ 2 - 1) / 2)
    (_hnum0 : U < 3.141592)
    (hnum : 9 * b ^ 2 * A ^ 2 * (1 - a ^ 2) <
      (3.141592 - U) ^ 2 * (1 - ((3 * a ^ 2 - 1) / 2) ^ 2)) :
    3 * δ * (arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2))) <
      arccos (-δ) / sin (arccos (-δ)) := by
  have hpi0 := pi_gt_d6
  set c := (3 * a ^ 2 - 1) / 2 with hc
  clear_value c
  have ha1 : a < 1 := by linarith
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hδ2 : δ ^ 2 < 1 := by nlinarith
  have had : a ^ 2 ≤ δ ^ 2 := by nlinarith
  have hc0 : 0 < c := by rw [hc]; nlinarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hb0 : 0 < b := by linarith
  have hcd : c ≤ (3 * δ ^ 2 - 1) / 2 := by rw [hc]; linarith
  have hd1 : (3 * δ ^ 2 - 1) / 2 < 1 := by linarith
  have hαd0 : 0 < arccos ((3 * δ ^ 2 - 1) / 2) := arccos_pos.2 hd1
  have hαa : arccos c ≤ A := arccos_le_of_cos_le hA0 (by linarith)
    ((cos_le_taylor_eight hA0).trans hA)
  have hαaπ : arccos c < π := arccos_lt_pi.2 (by linarith)
  have hαda : arccos ((3 * δ ^ 2 - 1) / 2) ≤ arccos c := antitone_arccos hcd
  have hψ : arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2)) ≤
      arccos c / sin (arccos c) :=
    monotoneOn_div_sin ⟨hαd0, hαda.trans_lt hαaπ⟩ ⟨hαd0.trans_le hαda, hαaπ⟩ hαda
  have hsc : sin (arccos c) = √(1 - c ^ 2) := sin_arccos c
  have hsc0 : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hsa0 : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hRHS : 3 * δ * (arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2))) ≤
      3 * b * (A / √(1 - c ^ 2)) := by
    have h1 : arccos c / sin (arccos c) ≤ A / √(1 - c ^ 2) := by
      rw [hsc]
      exact div_le_div_of_nonneg_right hαa hsc0.le
    have h2 : 0 ≤ arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2)) :=
      div_nonneg (arccos_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _)
        (arccos_le_pi _))
    have h3 : 0 ≤ A / √(1 - c ^ 2) := div_nonneg hA0 hsc0.le
    calc 3 * δ * (arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2))) ≤
          3 * δ * (A / √(1 - c ^ 2)) :=
        mul_le_mul_of_nonneg_left (hψ.trans h1) (by linarith)
      _ ≤ 3 * b * (A / √(1 - c ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) h3
  have hβ : 3.141592 - U ≤ arccos (-δ) := by
    have h2 : arccos a ≤ U := arccos_le_of_cos_le hU0 (by linarith)
      ((cos_le_taylor_eight hU0).trans hU)
    have h3 : arccos δ ≤ arccos a := antitone_arccos hδa
    rw [arccos_neg]
    linarith
  have hsd : sin (arccos (-δ)) = √(1 - δ ^ 2) := by rw [sin_arccos, neg_sq]
  have hsd0 : 0 < √(1 - δ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hsda : √(1 - δ ^ 2) ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hLHS : (3.141592 - U) / √(1 - a ^ 2) ≤ arccos (-δ) / sin (arccos (-δ)) := by
    rw [hsd]
    exact div_le_div₀ (by linarith) hβ hsd0 hsda
  have hkey : 3 * b * (A / √(1 - c ^ 2)) < (3.141592 - U) / √(1 - a ^ 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ hsc0 hsa0]
    have hsq : (3 * b * A * √(1 - a ^ 2)) ^ 2 < ((3.141592 - U) * √(1 - c ^ 2)) ^ 2 := by
      have h1a : 0 ≤ 1 - a ^ 2 := by linarith
      have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
      simp only [mul_pow, Real.sq_sqrt h1a, Real.sq_sqrt h1c]
      linarith
    have hp : 0 ≤ (3.141592 - U) * √(1 - c ^ 2) := mul_nonneg (by linarith) hsc0.le
    exact (pow_lt_pow_iff_left₀ (mul_nonneg (mul_nonneg (by linarith) hA0) (Real.sqrt_nonneg _))
      hp (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  linarith

theorem arccos_sq_add_arccos_sq_lt_of_eq {δ : ℝ} (h1 : 1 / 3 ≤ δ) (h2 : δ < 1)
    (hΨ : arccos (-δ) / sin (arccos (-δ)) =
      3 * δ * (arccos ((3 * δ ^ 2 - 1) / 2) / sin (arccos ((3 * δ ^ 2 - 1) / 2)))) :
    3 * arccos ((3 * δ ^ 2 - 1) / 2) ^ 2 + 3 * arccos (-δ) ^ 2 < 9 * π ^ 2 / 4 := by
  have hV : ∀ a b A B : ℝ, 1 / 3 ≤ a → (0 ≤ A ∧ A ≤ 3 ∧ 0 ≤ B ∧ B ≤ 3 ∧
      1 - A ^ 2 / 2 + A ^ 4 / 24 - A ^ 6 / 720 + A ^ 8 / 40320 ≤ (3 * a ^ 2 - 1) / 2 ∧
      b ≤ 1 - B ^ 2 / 2 + B ^ 4 / 24 - B ^ 6 / 720 ∧
      3 * A ^ 2 + 3 * (3.141593 - B) ^ 2 < 9 / 4 * 3.141592 ^ 2) → a ≤ δ → δ ≤ b →
      3 * arccos ((3 * δ ^ 2 - 1) / 2) ^ 2 + 3 * arccos (-δ) ^ 2 < 9 * π ^ 2 / 4 :=
    fun a b A B ha h hδa hδb ↦ arccos_sq_add_arccos_sq_lt ha hδa hδb h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have hP : ∀ a b U A : ℝ, 7 / 10 ≤ a → (0 ≤ U ∧ U ≤ 3 ∧ 0 ≤ A ∧ A ≤ 3 ∧
      1 - U ^ 2 / 2 + U ^ 4 / 24 - U ^ 6 / 720 + U ^ 8 / 40320 ≤ a ∧
      1 - A ^ 2 / 2 + A ^ 4 / 24 - A ^ 6 / 720 + A ^ 8 / 40320 ≤ (3 * a ^ 2 - 1) / 2 ∧
      U < 3.141592 ∧ 9 * b ^ 2 * A ^ 2 * (1 - a ^ 2) <
        (3.141592 - U) ^ 2 * (1 - ((3 * a ^ 2 - 1) / 2) ^ 2)) → a ≤ δ → δ ≤ b →
      3 * arccos ((3 * δ ^ 2 - 1) / 2) ^ 2 + 3 * arccos (-δ) ^ 2 < 9 * π ^ 2 / 4 :=
    fun a b U A ha h hδa hδb ↦ by
      have := mul_div_sin_arccos_lt ha hδa hδb h2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
      linarith
  rcases le_or_gt δ (7 / 10) with h | h
  · rcases le_or_gt δ (83 / 240) with g1 | g1
    · exact hV (1 / 3) (83 / 240) (19109 / 10000) (487 / 400) le_rfl (by norm_num) h1 g1
    rcases le_or_gt δ (43 / 120) with g2 | g2
    · exact hV (83 / 240) (43 / 120) (9487 / 5000) (12041 / 10000)
        (by norm_num) (by norm_num) g1.le g2
    rcases le_or_gt δ (89 / 240) with g3 | g3
    · exact hV (43 / 120) (89 / 240) (3767 / 2000) (11907 / 10000)
        (by norm_num) (by norm_num) g2.le g3
    rcases le_or_gt δ (23 / 60) with g4 | g4
    · exact hV (89 / 240) (23 / 60) (18691 / 10000) (2943 / 2500)
        (by norm_num) (by norm_num) g3.le g4
    rcases le_or_gt δ (19 / 48) with g5 | g5
    · exact hV (23 / 60) (19 / 48) (18543 / 10000) (11637 / 10000)
        (by norm_num) (by norm_num) g4.le g5
    rcases le_or_gt δ (49 / 120) with g6 | g6
    · exact hV (19 / 48) (49 / 120) (18391 / 10000) (23 / 20) (by norm_num) (by norm_num) g5.le g6
    rcases le_or_gt δ (13 / 30) with g7 | g7
    · exact hV (49 / 120) (13 / 30) (3647 / 2000) (449 / 400) (by norm_num) (by norm_num) g6.le g7
    rcases le_or_gt δ (11 / 24) with g8 | g8
    · exact hV (13 / 30) (11 / 24) (17911 / 10000) (2189 / 2000)
        (by norm_num) (by norm_num) g7.le g8
    rcases le_or_gt δ (29 / 60) with g9 | g9
    · exact hV (11 / 24) (29 / 60) (17569 / 10000) (5331 / 5000)
        (by norm_num) (by norm_num) g8.le g9
    rcases le_or_gt δ (61 / 120) with g10 | g10
    · exact hV (29 / 60) (61 / 120) (17211 / 10000) (5187 / 5000)
        (by norm_num) (by norm_num) g9.le g10
    rcases le_or_gt δ (8 / 15) with g11 | g11
    · exact hV (61 / 120) (8 / 15) (4209 / 2500) (10081 / 10000)
        (by norm_num) (by norm_num) g10.le g11
    rcases le_or_gt δ (67 / 120) with g12 | g12
    · exact hV (8 / 15) (67 / 120) (16443 / 10000) (9783 / 10000)
        (by norm_num) (by norm_num) g11.le g12
    rcases le_or_gt δ (7 / 12) with g13 | g13
    · exact hV (67 / 120) (7 / 12) (16033 / 10000) (4739 / 5000)
        (by norm_num) (by norm_num) g12.le g13
    rcases le_or_gt δ (73 / 120) with g14 | g14
    · exact hV (7 / 12) (73 / 120) (3121 / 2000) (9167 / 10000)
        (by norm_num) (by norm_num) g13.le g14
    rcases le_or_gt δ (19 / 30) with g15 | g15
    · exact hV (73 / 120) (19 / 30) (7579 / 5000) (553 / 625) (by norm_num) (by norm_num) g14.le g15
    rcases le_or_gt δ (79 / 120) with g16 | g16
    · exact hV (19 / 30) (79 / 120) (14691 / 10000) (213 / 250)
        (by norm_num) (by norm_num) g15.le g16
    rcases le_or_gt δ (161 / 240) with g17 | g17
    · exact hV (79 / 120) (161 / 240) (14203 / 10000) (8353 / 10000)
        (by norm_num) (by norm_num) g16.le g17
    rcases le_or_gt δ (41 / 60) with g18 | g18
    · exact hV (161 / 240) (41 / 60) (279 / 200) (8183 / 10000)
        (by norm_num) (by norm_num) g17.le g18
    exact hV (41 / 60) (7 / 10) (3423 / 2500) (497 / 625) (by norm_num) (by norm_num) g18.le h
  · rcases le_or_gt δ (3 / 4) with g1 | g1
    · exact hP (7 / 10) (3 / 4) (1591 / 2000) (13337 / 10000) le_rfl (by norm_num) h.le g1
    rcases le_or_gt δ (17 / 20) with g2 | g2
    · exact hP (3 / 4) (17 / 20) (7229 / 10000) (61 / 50) (by norm_num) (by norm_num) g1.le g2
    rcases le_or_gt δ (19 / 20) with g3 | g3
    · exact hP (17 / 20) (19 / 20) (111 / 200) (2369 / 2500) (by norm_num) (by norm_num) g2.le g3
    exact hP (19 / 20) 1 (3177 / 10000) (2739 / 5000) (by norm_num) (by norm_num) g3.le h2.le

end B0172
