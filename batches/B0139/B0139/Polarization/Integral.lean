module

public import B0139.Polarization.Polymatroid

@[expose] public section

namespace B0139

open Finset B0061

section Cubic

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem integral_meanGradientCubic_le {f : Finset κ → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {G : Finset (Fin d × κ) → ℝ} (hG : Submodular G)
    (hGf : ∀ S', G ((univ : Finset (Fin d)) ×ˢ S') = d * f S') (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hgain : ∀ s, 0 ≤ s → s ≤ 1 → ∀ y S'', y ∉ S'' →
      c * (s * (1 - s) ^ (d - 1)) * (grad f y S'' ^ 2 * (1 - grad f y S'')) ≤
        defect G s y ((univ : Finset (Fin d)) ×ˢ S''))
    {η δ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hδ : 0 < δ) (hδη : δ ≤ η / 2) :
    ∫ u in (0 : ℝ)..1, meanGradientCubic f u ≤
      η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) *
        ((∫ s in (0 : ℝ)..1, meanValue G s - meanValue f s) / δ + δ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hδne : δ ≠ 0 := hδ.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hηne : η ≠ 0 := hη.ne'
  have hδ1 : δ < 1 := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hint : ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ a b : ℝ,
      IntervalIntegrable φ MeasureTheory.volume a b := fun hφ a b => hφ.intervalIntegrable a b
  have hVc : Continuous fun u => meanGradientCubic f u := continuous_meanGradientCubic f
  have hBc : Continuous fun u => meanGradient f u := continuous_meanGradient f
  have hEc : Continuous fun s => meanValue G s - meanValue f s :=
    (continuous_meanValue G).sub (continuous_meanValue f)
  have hVs : Continuous fun s => meanGradientCubic f ((1 - δ) * s) :=
    hVc.comp (continuous_const.mul continuous_id)
  have hBs : Continuous fun s => meanGradient f ((1 - δ) * s) :=
    hBc.comp (continuous_const.mul continuous_id)
  have hBs' : Continuous fun s => meanGradient f ((1 - δ) * s + δ) :=
    hBc.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hcV : Continuous fun s => s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow _)).mul hVs
  have hB2 : Continuous fun s => meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ) :=
    hBs.sub hBs'
  have hf1 : Continuous fun s =>
      δ / d * c * (s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s)) :=
    continuous_const.mul hcV
  have hf2 : Continuous fun s => δ *
      (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ)) :=
    continuous_const.mul hB2
  have hf12 : Continuous fun s =>
      δ / d * c * (s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s)) -
        δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ)) := hf1.sub hf2
  have hV0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ meanGradientCubic f u := fun u hu =>
    (meanGradientCubic_mem_Icc hf hu.1 hu.2).1
  have hV1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, meanGradientCubic f u ≤ 1 / 4 := fun u hu =>
    (meanGradientCubic_mem_Icc hf hu.1 hu.2).2.trans (by norm_num)
  have hcV0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
    fun s hs => mul_nonneg (mul_nonneg hs.1 (pow_nonneg (sub_nonneg.mpr hs.2) _))
      (hV0 _ ⟨mul_nonneg h1δ.le hs.1, by nlinarith [mul_nonneg hδ.le hs.1, hs.2]⟩)
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ / d * c * (s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s)) -
          δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ)) ≤
        meanValue G s - meanValue f s := fun s hs => by
    have h := meanValue_block_sub_ge hG hGf hd hgain hs.1 hs.2 hδ.le hδ1.le
    calc δ / d * c * (s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s)) -
          δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ))
        = δ / d * (s * (1 - s) ^ (d - 1)) * c * meanGradientCubic f ((1 - δ) * s) -
          δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ)) := by ring
      _ ≤ meanValue G s - meanValue f s := h
  have hJint := intervalIntegral.integral_mono_on zero_le_one (hint hf12 0 1) (hint hEc 0 1)
    hstep
  rw [intervalIntegral.integral_sub (hint hf1 0 1) (hint hf2 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint hBs 0 1) (hint hBs' 0 1)] at hJint
  have hsub1 : ∫ s in (0 : ℝ)..1, meanGradient f ((1 - δ) * s) =
      (1 - δ)⁻¹ * ∫ u in (0 : ℝ)..(1 - δ), meanGradient f u := by
    have h := intervalIntegral.integral_comp_mul_left (fun u => meanGradient f u) h1δ.ne'
      (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at h
    exact h
  have hsub2 : ∫ s in (0 : ℝ)..1, meanGradient f ((1 - δ) * s + δ) =
      (1 - δ)⁻¹ * ∫ u in δ..1, meanGradient f u := by
    have h := intervalIntegral.integral_comp_mul_add (fun u => meanGradient f u) h1δ.ne' δ
      (a := 0) (b := 1)
    rw [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
    exact h
  have hL : (∫ u in (0 : ℝ)..(1 - δ), meanGradient f u) - ∫ u in δ..1, meanGradient f u ≤ δ := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hint hBc 0 δ)
      (hint hBc δ (1 - δ))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hint hBc δ (1 - δ))
      (hint hBc (1 - δ) 1)
    have h3 : ∫ u in (0 : ℝ)..δ, meanGradient f u ≤ δ := by
      have h := intervalIntegral.integral_mono_on hδ.le (hint hBc 0 δ)
        (hint (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)) 0 δ)
        fun u hu => (meanGradient_mem_Icc hf hu.1 (by linarith [hu.2])).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
      exact h
    have h4 : 0 ≤ ∫ u in (1 - δ)..1, meanGradient f u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu =>
        (meanGradient_mem_Icc hf (by linarith [hu.1]) hu.2).1
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ∫ s in (0 : ℝ)..1, meanValue G s - meanValue f s := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ s in (0 : ℝ)..1, s * (1 - s) ^ (d - 1) * meanGradientCubic f
      ((1 - δ) * s) :=
    ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ u in (0 : ℝ)..(1 - δ), meanGradient f u := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ u in δ..1, meanGradient f u := ⟨_, rfl⟩
  rw [← hε, ← hJ, hsub1, hsub2, ← hI1, ← hI2] at hJint
  rw [← hI1, ← hI2] at hL
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      sub_nonneg.mpr (meanValue_le_of_block hG hGf hd hs.1 hs.2)
  have hJb : (1 - δ) * J ≤ d / c * (ε / δ + δ) := by
    have h1 := mul_le_mul_of_nonneg_left hJint h1δ.le
    have h6 : (1 - δ) * (δ * ((1 - δ)⁻¹ * I1 - (1 - δ)⁻¹ * I2)) = δ * (I1 - I2) := by
      calc (1 - δ) * (δ * ((1 - δ)⁻¹ * I1 - (1 - δ)⁻¹ * I2))
          = δ * ((1 - δ) * (1 - δ)⁻¹) * (I1 - I2) := by ring
        _ = δ * (I1 - I2) := by rw [mul_inv_cancel₀ h1δ.ne', mul_one]
    have h4 := mul_le_mul_of_nonneg_left hL hδ.le
    have h5 := mul_nonneg hδ.le hε0
    have h2 : δ / d * c * ((1 - δ) * J) ≤ ε + δ * δ := by linarith
    have hpos : 0 < δ / d * c := mul_pos (div_pos hδ hdR) hc
    have e1 : (1 - δ) * J = (δ / d * c)⁻¹ * (δ / d * c * ((1 - δ) * J)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have e2 : (δ / d * c)⁻¹ * (ε + δ * δ) = d / c * (ε / δ + δ) := by
      field_simp
    calc (1 - δ) * J = (δ / d * c)⁻¹ * (δ / d * c * ((1 - δ) * J)) := e1
      _ ≤ (δ / d * c)⁻¹ * (ε + δ * δ) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
      _ = d / c * (ε / δ + δ) := e2
  obtain ⟨a, ha, hηa⟩ : ∃ a : ℝ, (1 - δ) * a = η ∧ η ≤ a :=
    ⟨η / (1 - δ), mul_div_cancel₀ η h1δ.ne',
      (le_div_iff₀ h1δ).mpr (by linarith [mul_pos hδ hη])⟩
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b : ℝ, (1 - δ) * b = 1 - η ∧ b ≤ 1 ∧ b ≤ 1 - η / 2 :=
    ⟨(1 - η) / (1 - δ), mul_div_cancel₀ _ h1δ.ne', (div_le_one₀ h1δ).mpr (by linarith),
      (div_le_iff₀ h1δ).mpr (by linarith [mul_pos hδ hη])⟩
  have hab : a ≤ b := le_of_mul_le_mul_left (by rw [ha, hb]; linarith) h1δ
  have hM : ∫ u in η..(1 - η), meanGradientCubic f u = (1 - δ) * ∫ s in a..b, meanGradientCubic f
      ((1 - δ) * s) := by
    have h := intervalIntegral.integral_comp_mul_left (fun u => meanGradientCubic f u) h1δ.ne'
      (a := a) (b := b)
    rw [ha, hb, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul]
  have hw0 : 0 < η * (η / 2) ^ (d - 1) := mul_pos hη (pow_pos (by linarith) _)
  have hwV : Continuous fun s => η * (η / 2) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
    continuous_const.mul hVs
  have hmid : ∫ s in a..b, η * (η / 2) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) ≤
      ∫ s in a..b, s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
    intervalIntegral.integral_mono_on hab (hint hwV a b) (hint hcV a b) fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hs1 : s ≤ 1 := by linarith [hs.2]
      have h3 : (η / 2) ^ (d - 1) ≤ (1 - s) ^ (d - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [hs.2]) _
      have h4 : η * (η / 2) ^ (d - 1) ≤ s * (1 - s) ^ (d - 1) :=
        mul_le_mul (by linarith [hs.1]) h3 (pow_nonneg (by linarith) _) hs0
      exact mul_le_mul_of_nonneg_right h4
        (hV0 _ ⟨mul_nonneg h1δ.le hs0, by nlinarith [mul_nonneg hδ.le hs0]⟩)
  have hJsplit : ∫ s in a..b, s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) ≤ J := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hint hcV 0 a) (hint hcV a 1)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hint hcV a b) (hint hcV b 1)
    have n1 : 0 ≤ ∫ s in (0 : ℝ)..a, s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs =>
        hcV0 s ⟨hs.1, by linarith [hs.2]⟩
    have n2 : 0 ≤ ∫ s in b..1, s * (1 - s) ^ (d - 1) * meanGradientCubic f ((1 - δ) * s) :=
      intervalIntegral.integral_nonneg hb1 fun s hs => hcV0 s ⟨by linarith [hs.1], hs.2⟩
    rw [hJ]
    linarith
  have hwI : η * (η / 2) ^ (d - 1) * ∫ s in a..b, meanGradientCubic f ((1 - δ) * s) ≤ J := by
    rw [← intervalIntegral.integral_const_mul]
    exact hmid.trans hJsplit
  have hwM : η * (η / 2) ^ (d - 1) * ∫ u in η..(1 - η), meanGradientCubic f u ≤
      d / c * (ε / δ + δ) := by
    rw [hM]
    calc η * (η / 2) ^ (d - 1) * ((1 - δ) * ∫ s in a..b, meanGradientCubic f ((1 - δ) * s))
        = (1 - δ) * (η * (η / 2) ^ (d - 1) * ∫ s in a..b, meanGradientCubic f
            ((1 - δ) * s)) := by ring
      _ ≤ (1 - δ) * J := mul_le_mul_of_nonneg_left hwI h1δ.le
      _ ≤ d / c * (ε / δ + δ) := hJb
  have hw' : η * (η / 2) ^ (d - 1) = η ^ d / 2 ^ (d - 1) := by
    rw [div_pow, ← mul_div_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd.ne')]
  have hfin : ∫ u in η..(1 - η), meanGradientCubic f u ≤
      d * 2 ^ (d - 1) / (c * η ^ d) * (ε / δ + δ) := by
    have e : (d : ℝ) * 2 ^ (d - 1) / (c * η ^ d) * (ε / δ + δ) =
        d / c * (ε / δ + δ) / (η * (η / 2) ^ (d - 1)) := by
      rw [hw']
      field_simp
    rw [e, le_div_iff₀ hw0]
    linarith
  have hP1 : ∫ u in (0 : ℝ)..η, meanGradientCubic f u ≤ η / 4 := by
    have h := intervalIntegral.integral_mono_on hη.le (hint hVc 0 η)
      (hint (continuous_const : Continuous fun _ : ℝ => (1 / 4 : ℝ)) 0 η)
      fun u hu => hV1 u ⟨hu.1, by linarith [hu.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  have hP3 : ∫ u in (1 - η)..1, meanGradientCubic f u ≤ η / 4 := by
    have h := intervalIntegral.integral_mono_on (by linarith) (hint hVc (1 - η) 1)
      (hint (continuous_const : Continuous fun _ : ℝ => (1 / 4 : ℝ)) (1 - η) 1)
      fun u hu => hV1 u ⟨by linarith [hu.1], hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hsA := intervalIntegral.integral_add_adjacent_intervals (hint hVc 0 η)
    (hint hVc η (1 - η))
  have hsB := intervalIntegral.integral_add_adjacent_intervals (hint hVc 0 (1 - η))
    (hint hVc (1 - η) 1)
  rw [← hε]
  linarith

end Cubic
theorem sq_sub_le_abs_add_abs {X Y F : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) : (X - Y) ^ 2 ≤ |F - X| + |F - Y| := by
  have h1 := le_abs_self (F - X)
  have h2 := neg_abs_le (F - X)
  have h3 := le_abs_self (F - Y)
  have h4 := neg_abs_le (F - Y)
  rcases le_total Y X with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hX1),
      mul_nonneg (sub_nonneg.mpr h) hY0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hY1),
      mul_nonneg (sub_nonneg.mpr h) hX0]

section Variance

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem integral_gradientVariance_le {f : Finset κ → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {D : Finset (κ × κ) → ℝ} (hD : Submodular D) (hDm : Monotone D)
    (hswap : ∀ S, D (S.map (Equiv.prodComm κ κ).toEmbedding) = D S)
    (hslice : ∀ S, ∑ i, f (rowSlice S i) ≤ D S) (huniv : D univ = Fintype.card κ * f univ)
    (hempty : D ∅ = 0) {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ u in (0 : ℝ)..1, gradientVariance f u ≤
      2 * η + 2 * δ + 2 / (δ * η) * ∫ s in (0 : ℝ)..1, meanValue D s - meanValue f s := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : ∀ u, gradientVariance f u = 0 := fun u => by
      simp [gradientVariance, meanGradient]
    have h1 : ∀ s, meanValue D s - meanValue f s = 0 := fun s => by simp [meanValue]
    simp only [h0, h1, intervalIntegral.integral_zero, mul_zero, add_zero]
    linarith
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hX : ∀ (x : κ × κ) (S : Finset (κ × κ)),
      grad (fun S => ∑ i, f (rowSlice S i)) x S = grad f x.2 (rowSlice S x.1) :=
    fun x S => grad_sum_rowSlice f x.1 x.2 S
  have hg : Submodular (fun S : Finset (κ × κ) => ∑ i, f (rowSlice S i)) :=
    submodular_sum univ fun i _ => submodular_comp_rowSlice hf.submodular i
  have hgrad := integral_grad_diff_le (f := D) (g := fun S => ∑ i, f (rowSlice S i)) hD hDm hg
    hslice (fun x S => by rw [hX]; exact hf.grad_nonneg _ _)
    (fun x S => by rw [hX]; exact hf.grad_le_one _ _) hη hη1 hδ hδη
  have hend : (D univ - ∑ i, f (rowSlice (univ : Finset (κ × κ)) i)) -
      (D ∅ - ∑ i, f (rowSlice (∅ : Finset (κ × κ)) i)) = 0 := by
    rw [huniv, hempty]
    simp only [rowSlice_univ, rowSlice_empty, hf.empty_eq, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hint_eq : ∀ s, bern s univ (fun S => D S - ∑ i, f (rowSlice S i)) /
      Fintype.card (κ × κ) = meanValue D s - meanValue f s := by
    intro s
    rw [bern_sub, bern_sum_rowSlice s (fun _ => f), sum_const, card_univ, nsmul_eq_mul]
    unfold meanValue
    rw [sub_div, Fintype.card_prod, Nat.cast_mul, hn.ne'.isUnit.mul_div_mul_left]
  rw [hend, zero_div, zero_add] at hgrad
  simp only [hint_eq] at hgrad
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, gradientVariance f s ≤
      (∑ x, bern s univ (fun S => |grad D x S -
        grad (fun S => ∑ i, f (rowSlice S i)) x S|)) / Fintype.card (κ × κ) := by
    intro s hs
    simp only [hX, Fintype.sum_prod_type]
    rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hn hn)]
    have hsym1 : ∀ i y : κ,
        bern s univ (fun S => |grad D (i, y) S - grad f i (colSlice S y)|) =
        bern s univ (fun S => |grad D (y, i) S - grad f i (rowSlice S y)|) := by
      intro i y
      calc bern s univ (fun S => |grad D (i, y) S - grad f i (colSlice S y)|)
          = bern s univ (fun S : Finset (κ × κ) =>
              |grad D (y, i) (S.map (Equiv.prodComm κ κ).toEmbedding) -
                grad f i (rowSlice (S.map (Equiv.prodComm κ κ).toEmbedding) y)|) :=
            bern_congr fun S _ => by rw [grad_map_prodComm hswap, rowSlice_map_prodComm]
        _ = bern s univ (fun S => |grad D (y, i) S - grad f i (rowSlice S y)|) :=
            (bern_finsetCongr (Equiv.prodComm κ κ) s
              (fun S => |grad D (y, i) S - grad f i (rowSlice S y)|)).symm
    have hsym : ∑ i, ∑ y,
        bern s univ (fun S => |grad D (i, y) S - grad f i (colSlice S y)|) =
        ∑ i, ∑ y, bern s univ (fun S => |grad D (i, y) S - grad f y (rowSlice S i)|) := by
      calc ∑ i, ∑ y, bern s univ (fun S => |grad D (i, y) S - grad f i (colSlice S y)|)
          = ∑ i, ∑ y, bern s univ (fun S => |grad D (y, i) S - grad f i (rowSlice S y)|) :=
            sum_congr rfl fun i _ => sum_congr rfl fun y _ => hsym1 i y
        _ = _ := sum_comm
    have hV : ∑ i, ∑ y, bern s univ (fun S : Finset (κ × κ) =>
          (grad f y (rowSlice S i) - grad f i (colSlice S y)) ^ 2) ≤
        ∑ i, ∑ y, bern s univ (fun S => |grad D (i, y) S - grad f y (rowSlice S i)|) +
        ∑ i, ∑ y, bern s univ (fun S => |grad D (i, y) S - grad f i (colSlice S y)|) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← bern_add]
      refine bern_mono hs.1 hs.2 fun S _ => ?_
      exact sq_sub_le_abs_add_abs (hf.grad_nonneg _ _) (hf.grad_le_one _ _)
        (hf.grad_nonneg _ _) (hf.grad_le_one _ _)
    have hind : ∀ i y : κ, bern s univ (fun S : Finset (κ × κ) =>
        grad f y (rowSlice S i) * grad f i (colSlice S y)) =
        bern s univ (grad f y) * bern s univ (grad f i) := by
      intro i y
      have hP : ∀ S : Finset (κ × κ),
          grad f y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) = grad f y (rowSlice S i) :=
        fun S => by
          rw [rowSlice_inter_erase]
          exact grad_erase _ _ _
      have hQ' : ∀ S : Finset (κ × κ),
          grad f i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y) = grad f i (colSlice S y) :=
        fun S => by
          rw [colSlice_inter_erase]
          exact grad_erase _ _ _
      have hdisj : Disjoint ({i} ×ˢ univ.erase y : Finset (κ × κ)) ((univ.erase i) ×ˢ {y}) :=
        disjoint_product.mpr (Or.inl (disjoint_singleton_left.mpr (notMem_erase i univ)))
      calc bern s univ (fun S : Finset (κ × κ) =>
            grad f y (rowSlice S i) * grad f i (colSlice S y))
          = bern s univ (fun S : Finset (κ × κ) =>
              grad f y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) *
                grad f i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
            bern_congr fun S _ => by rw [hP S, hQ' S]
        _ = bern s univ (fun S : Finset (κ × κ) =>
              grad f y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i)) *
            bern s univ (fun S : Finset (κ × κ) =>
              grad f i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
            bern_mul_inter (subset_univ _) (subset_univ _) hdisj s
              (fun U => grad f y (rowSlice U i)) (fun U => grad f i (colSlice U y))
        _ = bern s univ (grad f y) * bern s univ (grad f i) := by
            simp only [hP, hQ']
            rw [bern_rowSlice s i (grad f y), bern_colSlice s y (grad f i)]
    have hpair : ∀ i y : κ, bern s univ (fun S : Finset (κ × κ) =>
        (grad f y (rowSlice S i) - grad f i (colSlice S y)) ^ 2) =
        bern s univ (fun S => grad f y S ^ 2) + bern s univ (fun S => grad f i S ^ 2) -
          2 * (bern s univ (grad f y) * bern s univ (grad f i)) := by
      intro i y
      have e : ∀ S : Finset (κ × κ),
          (grad f y (rowSlice S i) - grad f i (colSlice S y)) ^ 2 =
          grad f y (rowSlice S i) ^ 2 + grad f i (colSlice S y) ^ 2 -
            2 * (grad f y (rowSlice S i) * grad f i (colSlice S y)) := fun S => by ring
      rw [bern_congr fun S _ => e S, bern_sub, bern_add, bern_const_mul, hind i y,
        bern_rowSlice s i (fun S' => grad f y S' ^ 2),
        bern_colSlice s y (fun S' => grad f i S' ^ 2)]
    have hVq : ∑ i, ∑ y, bern s univ (fun S : Finset (κ × κ) =>
          (grad f y (rowSlice S i) - grad f i (colSlice S y)) ^ 2) =
        2 * (gradientVariance f s * (Fintype.card κ * Fintype.card κ)) := by
      simp only [hpair]
      obtain ⟨A, hA⟩ : ∃ A : κ → ℝ, ∀ x, A x = bern s univ (fun S => grad f x S ^ 2) :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : κ → ℝ, ∀ x, B x = bern s univ (grad f x) := ⟨_, fun _ => rfl⟩
      have hq : gradientVariance f s = (∑ x, A x) / Fintype.card κ -
          ((∑ x, B x) / Fintype.card κ) ^ 2 := by
        unfold gradientVariance meanGradient
        simp only [hA, hB]
      simp only [← hA, ← hB]
      rw [hq]
      have hin : ∀ i, ∑ y, (A y + A i - 2 * (B y * B i)) =
          (∑ y, A y) + Fintype.card κ * A i - 2 * ((∑ y, B y) * B i) := fun i => by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
          ← sum_mul]
      simp only [hin]
      rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        ← mul_sum, ← mul_sum]
      have e : ((∑ x, A x) / Fintype.card κ - ((∑ x, B x) / Fintype.card κ) ^ 2) *
          (Fintype.card κ * Fintype.card κ) =
          Fintype.card κ * (∑ x, A x) - (∑ x, B x) * (∑ x, B x) := by
        rw [sub_mul, div_pow, ← mul_assoc, div_mul_cancel₀ _ hn.ne', ← sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
        ring
      rw [e]
      ring
    linarith
  have hDc : Continuous fun s => (∑ x, bern s univ (fun S => |grad D x S -
      grad (fun S => ∑ i, f (rowSlice S i)) x S|)) / Fintype.card (κ × κ) :=
    (continuous_finsetSum _ fun _ _ => continuous_bern univ _).div_const _
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_gradientVariance f).intervalIntegrable 0 1) (hDc.intervalIntegrable 0 1) hpt
  exact hmono.trans hgrad

end Variance

end B0139
