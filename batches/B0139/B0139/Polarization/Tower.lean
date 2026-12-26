module

public import B0139.Polarization.Integral

@[expose] public section

namespace B0139

open Finset B0061 Filter Topology

section Map

theorem submodular_comp_map {α β : Type*} [DecidableEq α] [DecidableEq β] {φ : Finset β → ℝ}
    (h : Submodular φ) (e : α ↪ β) : Submodular (fun S => φ (S.map e)) := fun S T => by
  show φ ((S ∩ T).map e) + φ ((S ∪ T).map e) ≤ φ (S.map e) + φ (T.map e)
  rw [map_inter, map_union]
  exact h _ _

theorem monotone_comp_map {α β : Type*} {φ : Finset β → ℝ} (h : Monotone φ) (e : α ↪ β) :
    Monotone (fun S : Finset α => φ (S.map e)) := fun _ _ hST => h (map_subset_map.2 hST)

theorem meanValue_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (φ : Finset β → ℝ) (s : ℝ) :
    meanValue (fun S : Finset α => φ (S.map e.toEmbedding)) s = meanValue φ s := by
  unfold meanValue
  rw [← bern_finsetCongr e s φ, Fintype.card_congr e]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : Finset κ → ℝ} {H : ℝ}

theorem IsPolymatroid.nonneg (hf : IsPolymatroid f H) (S : Finset κ) : 0 ≤ f S := by
  rw [← hf.empty_eq]
  exact hf.monotone (empty_subset S)

theorem meanValue_le [Nonempty κ] (hf : IsPolymatroid f H) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : meanValue f s ≤ H := by
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have h := bern_mono (Ω := univ) (φ := f) (ψ := fun _ => f univ) hs0 hs1
    fun S _ => hf.monotone (subset_univ S)
  rw [bern_const, hf.univ_eq] at h
  unfold meanValue
  rw [div_le_iff₀ hn]
  linarith

theorem meanValue_nonneg (hf : IsPolymatroid f H) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ meanValue f s :=
  div_nonneg (bern_nonneg hs0 hs1 fun S _ => hf.nonneg S) (Nat.cast_nonneg _)

theorem H_mem_Icc [Nonempty κ] (hf : IsPolymatroid f H) : H ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← meanValue_one hf]
  refine ⟨meanValue_nonneg hf zero_le_one le_rfl, ?_⟩
  rw [meanValue_eq_integral hf]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_meanGradient f).intervalIntegrable 0 1)
    ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable 0 1)
    fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

end Map

section Family

variable {d : ℕ}

structure IsKroneckerFamily (d : ℕ) (F : (k : ℕ) → Finset (Fin k → Fin d) → ℝ) (H c : ℝ) :
    Prop where
  polymatroid : ∀ k, IsPolymatroid (F k) H
  block : ∀ k (S' : Finset (Fin k → Fin d)),
    F (k + 1) (((univ : Finset (Fin d)) ×ˢ S').map (consE d k).toEmbedding) = d * F k S'
  gain : ∀ k s, 0 ≤ s → s ≤ 1 → ∀ (y : Fin k → Fin d) (S'' : Finset (Fin k → Fin d)), y ∉ S'' →
    c * (s * (1 - s) ^ (d - 1)) * (grad (F k) y S'' ^ 2 * (1 - grad (F k) y S'')) ≤
      defect (fun S => F (k + 1) (S.map (consE d k).toEmbedding)) s y
        ((univ : Finset (Fin d)) ×ˢ S'')
  swap : ∀ k (S : Finset ((Fin k → Fin d) × (Fin k → Fin d))),
    F (k + k) ((S.map (Equiv.prodComm _ _).toEmbedding).map (appE d k).toEmbedding) =
      F (k + k) (S.map (appE d k).toEmbedding)
  slice : ∀ k (S : Finset ((Fin k → Fin d) × (Fin k → Fin d))),
    ∑ i, F k (rowSlice S i) ≤ F (k + k) (S.map (appE d k).toEmbedding)

noncomputable def integratedMeanValue (F : (k : ℕ) → Finset (Fin k → Fin d) → ℝ) (k : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, meanValue (F k) s

variable {F : (k : ℕ) → Finset (Fin k → Fin d) → ℝ} {H c : ℝ}

theorem nonempty_words (hd : 0 < d) (k : ℕ) : Nonempty (Fin k → Fin d) :=
  ⟨fun _ => ⟨0, hd⟩⟩

theorem IsKroneckerFamily.meanValue_succ (_hF : IsKroneckerFamily d F H c) (k : ℕ) (s : ℝ) :
    meanValue (fun S => F (k + 1) (S.map (consE d k).toEmbedding)) s =
      meanValue (F (k + 1)) s :=
  meanValue_comp_equiv (consE d k) (F (k + 1)) s

theorem IsKroneckerFamily.meanValue_add (_hF : IsKroneckerFamily d F H c) (k : ℕ) (s : ℝ) :
    meanValue (fun S => F (k + k) (S.map (appE d k).toEmbedding)) s =
      meanValue (F (k + k)) s :=
  meanValue_comp_equiv (appE d k) (F (k + k)) s

theorem IsKroneckerFamily.meanValue_le_succ (hF : IsKroneckerFamily d F H c) (hd : 0 < d)
    (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    meanValue (F k) s ≤ meanValue (F (k + 1)) s := by
  rw [← hF.meanValue_succ k s]
  exact meanValue_le_of_block (submodular_comp_map (hF.polymatroid (k + 1)).submodular _)
    (hF.block k) hd hs0 hs1

theorem IsKroneckerFamily.integratedMeanValue_mono (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) : Monotone (integratedMeanValue F) :=
  monotone_nat_of_le_succ fun k =>
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_meanValue (F k)).intervalIntegrable 0 1)
      ((continuous_meanValue (F (k + 1))).intervalIntegrable 0 1)
      fun _ hs => hF.meanValue_le_succ hd k hs.1 hs.2

theorem IsKroneckerFamily.integratedMeanValue_le (hF : IsKroneckerFamily d F H c) (hd : 0 < d)
    (k : ℕ) : integratedMeanValue F k ≤ H := by
  have := nonempty_words hd k
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_meanValue (F k)).intervalIntegrable 0 1)
    ((continuous_const : Continuous fun _ : ℝ => H).intervalIntegrable 0 1)
    fun s hs => meanValue_le (hF.polymatroid k) hs.1 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h
  exact h

theorem IsKroneckerFamily.tendsto_integratedMeanValue (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) :
    Tendsto (integratedMeanValue F) atTop (𝓝 (⨆ k, integratedMeanValue F k)) :=
  tendsto_atTop_ciSup (hF.integratedMeanValue_mono hd) ⟨H, by
    rintro _ ⟨k, rfl⟩
    exact hF.integratedMeanValue_le hd k⟩

theorem IsKroneckerFamily.tendsto_succ_sub (hF : IsKroneckerFamily d F H c) (hd : 0 < d) :
    Tendsto (fun k => integratedMeanValue F (k + 1) - integratedMeanValue F k) atTop (𝓝 0) := by
  have h := hF.tendsto_integratedMeanValue hd
  have h2 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h2
  exact h2

theorem IsKroneckerFamily.tendsto_add_sub (hF : IsKroneckerFamily d F H c) (hd : 0 < d) :
    Tendsto (fun k => integratedMeanValue F (k + k) - integratedMeanValue F k) atTop (𝓝 0) := by
  have h := hF.tendsto_integratedMeanValue hd
  have hkk : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k k) tendsto_id
  have h2 := (h.comp hkk).sub h
  rw [sub_self] at h2
  exact h2

theorem IsKroneckerFamily.integral_meanGradientCubic_le (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) (hc : 0 < c) (k : ℕ) {η δ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hδ : 0 < δ)
    (hδη : δ ≤ η / 2) :
    ∫ u in (0 : ℝ)..1, meanGradientCubic (F k) u ≤
      η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) *
        ((integratedMeanValue F (k + 1) - integratedMeanValue F k) / δ + δ) := by
  have h := B0139.integral_meanGradientCubic_le (hF.polymatroid k)
    (submodular_comp_map (hF.polymatroid (k + 1)).submodular (consE d k).toEmbedding)
    (hF.block k) hd hc (hF.gain k) hη hη2 hδ hδη
  have e : ∫ s in (0 : ℝ)..1, meanValue (fun S => F (k + 1) (S.map (consE d k).toEmbedding)) s -
      meanValue (F k) s = integratedMeanValue F (k + 1) - integratedMeanValue F k := by
    simp only [hF.meanValue_succ k]
    exact intervalIntegral.integral_sub ((continuous_meanValue _).intervalIntegrable 0 1)
      ((continuous_meanValue _).intervalIntegrable 0 1)
  rw [e] at h
  exact h

theorem IsKroneckerFamily.integral_gradientVariance_le (hF : IsKroneckerFamily d F H c) (k : ℕ)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ u in (0 : ℝ)..1, gradientVariance (F k) u ≤
      2 * η + 2 * δ + 2 / (δ * η) * (integratedMeanValue F (k + k) - integratedMeanValue F k) := by
  have hP := hF.polymatroid (k + k)
  have huniv : F (k + k) ((univ : Finset ((Fin k → Fin d) × (Fin k → Fin d))).map
      (appE d k).toEmbedding) = Fintype.card (Fin k → Fin d) * F k univ := by
    rw [map_univ_equiv, hP.univ_eq, (hF.polymatroid k).univ_eq,
      Fintype.card_congr (appE d k).symm, Fintype.card_prod, Nat.cast_mul]
    ring
  have hempty : F (k + k) ((∅ : Finset ((Fin k → Fin d) × (Fin k → Fin d))).map
      (appE d k).toEmbedding) = 0 := by
    rw [map_empty, hP.empty_eq]
  have h := B0139.integral_gradientVariance_le (hF.polymatroid k)
    (submodular_comp_map hP.submodular (appE d k).toEmbedding)
    (monotone_comp_map hP.monotone (appE d k).toEmbedding) (hF.swap k) (hF.slice k) huniv
    hempty hη hη1 hδ hδη
  have e : ∫ s in (0 : ℝ)..1, meanValue (fun S => F (k + k) (S.map (appE d k).toEmbedding)) s -
      meanValue (F k) s = integratedMeanValue F (k + k) - integratedMeanValue F k := by
    simp only [hF.meanValue_add k]
    exact intervalIntegral.integral_sub ((continuous_meanValue _).intervalIntegrable 0 1)
      ((continuous_meanValue _).intervalIntegrable 0 1)
  rw [e] at h
  exact h

theorem IsKroneckerFamily.integral_mul_one_sub_le (hF : IsKroneckerFamily d F H c) (hd : 0 < d)
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u) ≤
      ρ + (∫ u in (0 : ℝ)..1, meanGradientCubic (F k) u) / ρ +
        ∫ u in (0 : ℝ)..1, gradientVariance (F k) u := by
  have := nonempty_words hd k
  have hb := continuous_meanGradient (F k)
  have hv := continuous_meanGradientCubic (F k)
  have hq := continuous_gradientVariance (F k)
  have h : ∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u) ≤
      ∫ u in (0 : ℝ)..1, (ρ + meanGradientCubic (F k) u / ρ + gradientVariance (F k) u) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hb.mul (continuous_const.sub hb)).intervalIntegrable 0 1)
      (((continuous_const.add (hv.div_const ρ)).add hq).intervalIntegrable 0 1)
      fun u hu => meanGradient_mul_one_sub_le (hF.polymatroid k) hu.1 hu.2 hρ
  have i1 : IntervalIntegrable (fun u => ρ + meanGradientCubic (F k) u / ρ)
      MeasureTheory.volume 0 1 :=
    (continuous_const.add (hv.div_const ρ)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun u => meanGradientCubic (F k) u / ρ)
      MeasureTheory.volume 0 1 :=
    (hv.div_const ρ).intervalIntegrable 0 1
  have i0 : IntervalIntegrable (fun _ : ℝ => ρ) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add i1 (hq.intervalIntegrable 0 1),
    intervalIntegral.integral_add i0 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul, sub_zero,
    one_mul] at h
  exact h

theorem IsKroneckerFamily.integral_mul_one_sub_nonneg (hF : IsKroneckerFamily d F H c) (k : ℕ) :
    0 ≤ ∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u) :=
  intervalIntegral.integral_nonneg zero_le_one fun u hu => by
    have h := meanGradient_mem_Icc (hF.polymatroid k) hu.1 hu.2
    exact mul_nonneg h.1 (sub_nonneg.mpr h.2)

theorem IsKroneckerFamily.tendsto_integral_mul_one_sub (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun k => ∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u))
      atTop (𝓝 0) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := hF.tendsto_succ_sub hd
  have h2 := hF.tendsto_add_sub hd
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans_le (hF.integral_mul_one_sub_nonneg k), fun a ha => ?_⟩
  set ρ : ℝ := a / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨η, hη0, hη2, hηa⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ a * ρ / 8 :=
    ⟨min (a * ρ / 8) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
      min_le_left _ _⟩
  have hC : 0 < (d : ℝ) * 2 ^ (d - 1) / (c * η ^ d) :=
    div_pos (mul_pos hdR (pow_pos two_pos _)) (mul_pos hc (pow_pos hη0 _))
  obtain ⟨δ, hδ0, hδη, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η / 2 ∧
      (d : ℝ) * 2 ^ (d - 1) / (c * η ^ d) * δ ≤ a * ρ / 8 :=
    ⟨min (η / 2) (a * ρ / 8 / ((d : ℝ) * 2 ^ (d - 1) / (c * η ^ d))),
      lt_min (by linarith) (div_pos (by positivity) hC), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
        (mul_div_cancel₀ _ hC.ne')⟩
  obtain ⟨η₂, hη₂0, hη₂1, hη₂a⟩ : ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ≤ 1 / 2 ∧ η₂ ≤ a / 16 :=
    ⟨min (a / 16) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      min_le_left _ _⟩
  have hu : Tendsto (fun k => ρ + (η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) *
        ((integratedMeanValue F (k + 1) - integratedMeanValue F k) / δ + δ)) / ρ +
      (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) *
          (integratedMeanValue F (k + k) - integratedMeanValue F k))) atTop
      (𝓝 (ρ + (η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) * (0 / δ + δ)) / ρ +
        (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) * 0))) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((h1.div_const δ).add tendsto_const_nhds))).div_const ρ)).add
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h2))
  have hL : ρ + (η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) * (0 / δ + δ)) / ρ +
      (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) * 0) < a := by
    rw [zero_div, zero_add, mul_zero, add_zero]
    have e : (η / 2 + d * 2 ^ (d - 1) / (c * η ^ d) * δ) / ρ ≤ a / 8 + a / 8 := by
      rw [div_le_iff₀ hρ0]
      nlinarith
    linarith
  filter_upwards [hu.eventually (gt_mem_nhds hL)] with k hk
  have hv := hF.integral_meanGradientCubic_le hd hc k hη0 hη2 hδ0 hδη
  have hq := hF.integral_gradientVariance_le k hη₂0 (by linarith) (by linarith : (0 : ℝ) < η₂ / 2)
    (by linarith)
  have hw := hF.integral_mul_one_sub_le hd k hρ0
  have hv' := div_le_div_of_nonneg_right hv hρ0.le
  linarith

end Family

end B0139
