module

public import B0121.Increment.Parallelogram
public import B0049.Median.IntrinsicVolume

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

theorem max_sub_min_eq (u v w : ℝ) :
    max (max u v) w - min (min u v) w = (|u - v| + |v - w| + |w - u|) / 2 := by
  simp only [max_def, min_def, abs_eq_max_neg]
  split_ifs <;> linarith

theorem max_max_eq (γ β η : ℝ) :
    max γ (max β η) = max γ β + max γ η - γ - max (min β η - γ) 0 := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem max_add_sub (s r : ℝ) : max (s + r) (s - r) = s + |r| := by
  rw [sub_eq_add_neg, max_add_add_left, abs_eq_max_neg]

theorem add_mul_sub_max_eq_min (β η t : ℝ) :
    β + t * (η - β) - max (t * (η - β)) (-(1 - t) * (η - β)) = min β η := by
  rcases le_total β η with hβη | hβη
  · rw [max_eq_left (by nlinarith), min_eq_left hβη]
    ring
  · rw [max_eq_right (by nlinarith), min_eq_right hβη]
    ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem iSup_univ_four (y : Fin 4 → E) (g : E) :
    (⨆ i : (Finset.univ : Finset (Fin 4)), ⟪y i, g⟫) =
      max (max ⟪y 0, g⟫ ⟪y 1, g⟫) (max ⟪y 2, g⟫ ⟪y 3, g⟫) := by
  have : Nonempty (Finset.univ : Finset (Fin 4)) := ⟨⟨0, Finset.mem_univ _⟩⟩
  apply le_antisymm
  · refine ciSup_le fun i ↦ ?_
    obtain ⟨i, -⟩ := i
    fin_cases i
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  · have hb : BddAbove (range fun i : (Finset.univ : Finset (Fin 4)) ↦ ⟪y i, g⟫) :=
      (finite_range _).bddAbove
    have hm : ∀ j : Fin 4, ⟪y j, g⟫ ≤ ⨆ i : (Finset.univ : Finset (Fin 4)), ⟪y i, g⟫ :=
      fun j ↦ le_ciSup_of_le hb ⟨j, Finset.mem_univ j⟩ le_rfl
    exact max_le (max_le (hm 0) (hm 1)) (max_le (hm 2) (hm 3))

theorem integral_max_three (u v w : E) :
    √(2 * π) * ∫ g, max (max ⟪u, g⟫ ⟪v, g⟫) ⟪w, g⟫ ∂stdGaussian E =
      (‖u - v‖ + ‖v - w‖ + ‖w - u‖) / 2 := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hc : ∀ q : E, Continuous fun g : E ↦ ⟪q, g⟫ := fun q ↦ continuous_const.inner continuous_id
  have hFc : Continuous fun g : E ↦ max (max ⟪u, g⟫ ⟪v, g⟫) ⟪w, g⟫ :=
    ((hc u).max (hc v)).max (hc w)
  have hFi : Integrable (fun g : E ↦ max (max ⟪u, g⟫ ⟪v, g⟫) ⟪w, g⟫) (stdGaussian E) :=
    ((hid.const_inner u).sup (hid.const_inner v)).sup (hid.const_inner w)
  have hA : ∀ q : E, Integrable (fun g : E ↦ |⟪q, g⟫|) (stdGaussian E) :=
    fun q ↦ (hid.const_inner q).abs
  have hRi : Integrable (fun g : E ↦ (|⟪u - v, g⟫| + |⟪v - w, g⟫| + |⟪w - u, g⟫|) / 2)
      (stdGaussian E) :=
    (((hA (u - v)).add (hA (v - w))).add (hA (w - u))).div_const 2
  have hneg := B0049.integral_comp_neg_stdGaussian hFc
  have hpt : ∀ g : E, max (max ⟪u, -g⟫ ⟪v, -g⟫) ⟪w, -g⟫ =
      (|⟪u - v, g⟫| + |⟪v - w, g⟫| + |⟪w - u, g⟫|) / 2 - max (max ⟪u, g⟫ ⟪v, g⟫) ⟪w, g⟫ := by
    intro g
    have h := max_sub_min_eq ⟪u, g⟫ ⟪v, g⟫ ⟪w, g⟫
    simp only [inner_neg_right, inner_sub_left]
    rw [max_neg_neg, max_neg_neg]
    linarith
  simp_rw [hpt] at hneg
  rw [integral_sub hRi hFi] at hneg
  have hR : ∫ g, (|⟪u - v, g⟫| + |⟪v - w, g⟫| + |⟪w - u, g⟫|) / 2 ∂stdGaussian E =
      (‖u - v‖ + ‖v - w‖ + ‖w - u‖) / √(π / 2) / 2 := by
    rw [integral_div, integral_add (f := fun g ↦ |⟪u - v, g⟫| + |⟪v - w, g⟫|)
      ((hA (u - v)).add (hA (v - w))) (hA (w - u)), integral_add (hA (u - v)) (hA (v - w)),
      B0049.integral_abs_inner, B0049.integral_abs_inner, B0049.integral_abs_inner]
    ring
  rw [hR] at hneg
  have hF : ∫ g, max (max ⟪u, g⟫ ⟪v, g⟫) ⟪w, g⟫ ∂stdGaussian E =
      (‖u - v‖ + ‖v - w‖ + ‖w - u‖) / √(π / 2) / 4 := by linarith
  have hκ := B0049.sqrt_pi_div_two_pos.ne'
  rw [hF, B0049.sqrt_two_pi_eq]
  calc 2 * √(π / 2) * ((‖u - v‖ + ‖v - w‖ + ‖w - u‖) / √(π / 2) / 4) =
        √(π / 2) / √(π / 2) * (‖u - v‖ + ‖v - w‖ + ‖w - u‖) / 2 := by ring
    _ = _ := by rw [div_self hκ, one_mul]

theorem integral_max_add_sub (a x : E) :
    √(2 * π) * ∫ g, max ⟪a + x, g⟫ ⟪a - x, g⟫ ∂stdGaussian E = 2 * ‖x‖ := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have e : ∀ g : E, max ⟪a + x, g⟫ ⟪a - x, g⟫ = ⟪a, g⟫ + |⟪x, g⟫| := by
    intro g
    rw [inner_add_left, inner_sub_left, max_add_sub]
  simp_rw [e]
  rw [integral_add (hid.const_inner a) (hid.const_inner x).abs, integral_inner hid,
    integral_id_stdGaussian, inner_zero_right, zero_add, B0049.integral_abs_inner,
    B0049.sqrt_two_pi_eq]
  have hκ := B0049.sqrt_pi_div_two_pos.ne'
  calc 2 * √(π / 2) * (‖x‖ / √(π / 2)) = 2 * ‖x‖ * (√(π / 2) / √(π / 2)) := by ring
    _ = 2 * ‖x‖ := by rw [div_self hκ, mul_one]

theorem familyIntrinsicVolume_four_eq {a x b h : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    familyIntrinsicVolume (Finset.univ : Finset (Fin 4)) ![a + x, a - x, b, h] =
      (‖b - (a + x)‖ + ‖b - (a - x)‖) / 2 + (‖h - (a + x)‖ + ‖h - (a - x)‖) / 2 -
        (bodyIntrinsicVolume (convexHull ℝ (insert (b + t • (h - b) - a)
          (parallelogram x (h - b) t))) - bodyIntrinsicVolume (parallelogram x (h - b) t)) := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hK := parallelogram_nonempty x (h - b) h0 h1
  have hR : ∀ k ∈ parallelogram x (h - b) t, ‖k‖ ≤ ‖x‖ + ‖h - b‖ :=
    fun k hk ↦ norm_le_of_mem_parallelogram h0 h1 hk
  rw [bodyIntrinsicVolume_insert_sub hK hR]
  have hI : ∀ q : E, Integrable (fun g : E ↦ ⟪q, g⟫) (stdGaussian E) :=
    fun q ↦ hid.const_inner q
  have hγ : Integrable (fun g : E ↦ max ⟪a + x, g⟫ ⟪a - x, g⟫) (stdGaussian E) :=
    (hI _).sup (hI _)
  have hγb : Integrable (fun g : E ↦ max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪b, g⟫) (stdGaussian E) :=
    hγ.sup (hI _)
  have hγh : Integrable (fun g : E ↦ max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪h, g⟫) (stdGaussian E) :=
    hγ.sup (hI _)
  have hQ : Integrable (fun g : E ↦
      max (min ⟪b, g⟫ ⟪h, g⟫ - max ⟪a + x, g⟫ ⟪a - x, g⟫) 0) (stdGaussian E) :=
    (((hI _).inf (hI _)).sub hγ).sup (integrable_const 0)
  have hpt : ∀ g : E, (⨆ i : (Finset.univ : Finset (Fin 4)), ⟪![a + x, a - x, b, h] i, g⟫) =
      max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪b, g⟫ + max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪h, g⟫ -
        max ⟪a + x, g⟫ ⟪a - x, g⟫ -
          max (min ⟪b, g⟫ ⟪h, g⟫ - max ⟪a + x, g⟫ ⟪a - x, g⟫) 0 := by
    intro g
    rw [iSup_univ_four]
    exact max_max_eq _ _ _
  have hq : ∀ g : E, max (⟪b + t • (h - b) - a, g⟫ -
      supportFunction (parallelogram x (h - b) t) g) 0 =
        max (min ⟪b, g⟫ ⟪h, g⟫ - max ⟪a + x, g⟫ ⟪a - x, g⟫) 0 := by
    intro g
    have e1 : ⟪b + t • (h - b) - a, g⟫ = ⟪b, g⟫ + t * (⟪h, g⟫ - ⟪b, g⟫) - ⟪a, g⟫ := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_left]
    have e2 : ⟪h - b, g⟫ = ⟪h, g⟫ - ⟪b, g⟫ := inner_sub_left _ _ _
    have e3 : max ⟪a + x, g⟫ ⟪a - x, g⟫ = ⟪a, g⟫ + |⟪x, g⟫| := by
      rw [inner_add_left, inner_sub_left, max_add_sub]
    rw [supportFunction_parallelogram h0 h1, e1, e2, e3, ← add_mul_sub_max_eq_min _ _ t]
    congr 1
    ring
  simp_rw [hq]
  rw [familyIntrinsicVolume]
  simp_rw [hpt]
  rw [integral_sub (f := fun g ↦ max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪b, g⟫ +
      max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪h, g⟫ - max ⟪a + x, g⟫ ⟪a - x, g⟫)
      ((hγb.add hγh).sub hγ) hQ,
    integral_sub (f := fun g ↦ max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪b, g⟫ +
      max (max ⟪a + x, g⟫ ⟪a - x, g⟫) ⟪h, g⟫) (hγb.add hγh) hγ,
    integral_add hγb hγh]
  have h3 := integral_max_three (a + x) (a - x) b
  have h4 := integral_max_three (a + x) (a - x) h
  have h2 := integral_max_add_sub a x
  have hxx : ‖a + x - (a - x)‖ = 2 * ‖x‖ := by
    rw [show a + x - (a - x) = (2 : ℝ) • x by rw [two_smul]; abel, norm_smul, Real.norm_two]
  rw [hxx, norm_sub_rev (a - x) b] at h3
  rw [hxx, norm_sub_rev (a - x) h] at h4
  rw [mul_sub, mul_sub, mul_add, h3, h4, h2]
  ring

end B0121
