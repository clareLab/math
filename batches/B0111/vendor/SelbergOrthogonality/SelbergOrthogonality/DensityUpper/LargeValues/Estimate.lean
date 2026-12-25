module

public import SelbergOrthogonality.DensityUpper.LargeValues.Counting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Real MeasureTheory

namespace Selberg.LargeValues

theorem log_factor_le (lam T : ℝ) (hlam : 0 < lam) (hT : 1 ≤ T) :
    1 + Real.log (lam * T + 1) ≤
      (1 + (1 + Real.log (lam + 1)) / Real.log 2) * Real.log (2 * T) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2T : Real.log 2 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
  have h1 : Real.log (lam * T + 1) ≤ Real.log (lam + 1) + Real.log (2 * T) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hl1 : 0 ≤ 1 + Real.log (lam + 1) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ lam + 1)
    linarith
  have h3 : 1 + Real.log (lam + 1) ≤
      (1 + Real.log (lam + 1)) / Real.log 2 * Real.log (2 * T) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h2T hl1
  have e : (1 + (1 + Real.log (lam + 1)) / Real.log 2) * Real.log (2 * T) =
      Real.log (2 * T) + (1 + Real.log (lam + 1)) / Real.log 2 * Real.log (2 * T) := by ring
  rw [e]
  linarith

theorem cpow_eq_exp (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I)) =
      Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem large_values (C lam : ℝ) (hC : 1 < C) (hlam : 0 < lam) :
    ∃ K : ℝ, ∀ (N T V a b : ℝ) (S : Finset ℕ) (c : ℕ → ℂ), 1 ≤ T → 0 < V →
      b - a ≤ lam * T → (∀ n ∈ S, N < n ∧ (n : ℝ) ≤ C * N) →
      (∀ J : Finset ℝ, (∀ t ∈ J, t ∈ Set.Icc a b) →
        (∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 ≤ |x - y|) →
        (∀ t ∈ J, V ≤ ‖∑ n ∈ S, c n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖) →
        (J.card : ℝ) ≤ K * Real.log (2 * T) * ((∑ n ∈ S, ‖c n‖ ^ 2) * N / V ^ 2 +
          T * (∑ n ∈ S, ‖c n‖ ^ 2) ^ 3 * N / V ^ 6)) ∧
      volume {t | t ∈ Set.Icc a b ∧
          V ≤ ‖∑ n ∈ S, c n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖} ≤
        ENNReal.ofReal (K * Real.log (2 * T) * ((∑ n ∈ S, ‖c n‖ ^ 2) * N / V ^ 2 +
          T * (∑ n ∈ S, ‖c n‖ ^ 2) ^ 3 * N / V ^ 6)) := by
  classical
  set L := 1 + (1 + Real.log (lam + 1)) / Real.log 2 with hL
  set K₁ := 64 * C with hK₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ lam + 1)
    rw [hL]
    positivity
  have hK₁0 : 0 < K₁ := by rw [hK₁]; linarith
  refine ⟨2 * (L * (8 * K₁ + 16 * lam * K₁ ^ 3)), ?_⟩
  intro N T V a b S c hT hV hab hS
  set A := ∑ n ∈ S, ‖c n‖ ^ 2 with hA_def
  set D : ℝ → ℂ := fun t => ∑ n ∈ S, c n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) with hD_def
  set X := Real.log (2 * T) * (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6) with hX_def
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hAN : 0 ≤ A * N := by
    rcases S.eq_empty_or_nonempty with hSe | ⟨n, hn⟩
    · rw [hA_def, hSe, Finset.sum_empty, zero_mul]
    · have h1 := hS n hn
      have hN : 0 < N := by
        by_contra hN
        push Not at hN
        nlinarith [h1.1, h1.2]
      exact mul_nonneg hA0 hN.le
  have hX0 : 0 ≤ X := by
    have : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    have h1 : 0 ≤ A * N / V ^ 2 := by positivity
    have h2 : 0 ≤ T * A ^ 3 * N / V ^ 6 := by
      have : T * A ^ 3 * N = T * A ^ 2 * (A * N) := by ring
      rw [this]
      positivity
    positivity
  have hKX : 0 ≤ L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X := by positivity
  have hpt : ∀ J : Finset ℝ, (∀ t ∈ J, t ∈ Set.Icc a b) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 ≤ |x - y|) → (∀ t ∈ J, V ≤ ‖D t‖) →
      (J.card : ℝ) ≤ L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X := by
    intro J hJ hsep hVJ
    rcases J.eq_empty_or_nonempty with hJe | ⟨t₀, ht₀⟩
    · rw [hJe, Finset.card_empty, Nat.cast_zero]
      exact hKX
    have hD0 : D t₀ ≠ 0 := by
      intro h0
      have := hVJ t₀ ht₀
      rw [h0, norm_zero] at this
      linarith
    obtain ⟨n₀, hn₀⟩ : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with hSe | hSn
      · exfalso
        apply hD0
        simp only [hD_def, hSe, Finset.sum_empty]
      · exact hSn
    have hN : 0 < N := by
      by_contra hN
      push Not at hN
      have h1 := hS n₀ hn₀
      nlinarith [h1.1, h1.2]
    have hApos : 0 < A := by
      rcases hA0.eq_or_lt with h | h
      · exfalso
        apply hD0
        have hc : ∀ n ∈ S, c n = 0 := by
          intro n hn
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => sq_nonneg ‖c n‖)).mp h.symm n hn
          exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
        simp only [hD_def]
        exact Finset.sum_eq_zero (fun n hn => by rw [hc n hn, zero_mul])
      · exact h
    have hDexp : ∀ t, D t = ∑ n ∈ S, c n *
        Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) := by
      intro t
      simp only [hD_def]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn0 : n ≠ 0 := by
        have := (hS n hn).1
        intro h
        rw [h, Nat.cast_zero] at this
        linarith
      rw [cpow_eq_exp n hn0 t]
    have hgc := global_count C lam hC hlam N T V a b hN hT hV hab S hS c hApos J
      (fun x hx => hJ x hx) hsep (fun t ht => by rw [← hDexp]; exact hVJ t ht)
    rw [← hA_def, ← hK₁] at hgc
    have hlog := log_factor_le lam T hlam hT
    rw [← hL] at hlog
    have hx1 : 0 ≤ A * N / V ^ 2 := by positivity
    have hx2 : 0 ≤ T * A ^ 3 * N / V ^ 6 := by positivity
    have hY : 8 * K₁ * (A * N / V ^ 2) + 16 * lam * K₁ ^ 3 * (T * A ^ 3 * N / V ^ 6) ≤
        (8 * K₁ + 16 * lam * K₁ ^ 3) * (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6) := by
      have : 0 ≤ 8 * K₁ * (T * A ^ 3 * N / V ^ 6) := by positivity
      have : 0 ≤ 16 * lam * K₁ ^ 3 * (A * N / V ^ 2) := by positivity
      nlinarith
    have hY0 : 0 ≤ 8 * K₁ * (A * N / V ^ 2) + 16 * lam * K₁ ^ 3 * (T * A ^ 3 * N / V ^ 6) := by
      positivity
    have hlogpos : 0 ≤ 1 + Real.log (lam * T + 1) := by
      have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ lam * T + 1)
      linarith
    calc (J.card : ℝ) ≤ (1 + Real.log (lam * T + 1)) *
          (8 * K₁ * (A * N / V ^ 2) + 16 * lam * K₁ ^ 3 * (T * A ^ 3 * N / V ^ 6)) := hgc
      _ ≤ (L * Real.log (2 * T)) *
          ((8 * K₁ + 16 * lam * K₁ ^ 3) * (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6)) :=
          mul_le_mul hlog hY hY0 (mul_nonneg hL0 (Real.log_nonneg (by linarith)))
      _ = L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X := by rw [hX_def]; ring
  refine ⟨fun J hJ hsep hVJ => ?_, ?_⟩
  · calc (J.card : ℝ) ≤ L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X := hpt J hJ hsep hVJ
      _ ≤ 2 * (L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X) := by linarith
      _ = 2 * (L * (8 * K₁ + 16 * lam * K₁ ^ 3)) * Real.log (2 * T) *
            (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6) := by rw [hX_def]; ring
  set E := {t | t ∈ Set.Icc a b ∧ V ≤ ‖D t‖} with hE_def
  set B := L * (8 * K₁ + 16 * lam * K₁ ^ 3) * X with hB_def
  set 𝒦 : Set ℕ := {k | ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ E) ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x - y|) ∧ F.card = k} with h𝒦
  have hbdd : BddAbove 𝒦 := by
    refine ⟨⌊B⌋₊, fun k hk => ?_⟩
    obtain ⟨F, hFE, hFs, rfl⟩ := hk
    exact Nat.le_floor (hpt F (fun t ht => (hFE t ht).1) hFs (fun t ht => (hFE t ht).2))
  have hne : 𝒦.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  obtain ⟨F, hFE, hFs, hFk⟩ := Nat.sSup_mem hne hbdd
  have hcover : E ⊆ ⋃ p ∈ F, Metric.ball p 1 := by
    intro t ht
    rw [Set.mem_iUnion₂]
    by_contra hno
    push Not at hno
    have hfar : ∀ p ∈ F, 1 ≤ |t - p| := by
      intro p hp
      have := hno p hp
      rwa [Metric.mem_ball, Real.dist_eq, not_lt] at this
    have htF : t ∉ F := by
      intro h
      have := hfar t h
      rw [sub_self, abs_zero] at this
      linarith
    have hmem : (insert t F).card ∈ 𝒦 := by
      refine ⟨insert t F, ?_, ?_, rfl⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact ht
        · exact hFE x hx
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hfar y hy
        · rw [abs_sub_comm]
          exact hfar x hx
        · exact hFs x hx y hy hxy
    have hle := le_csSup hbdd hmem
    rw [Finset.card_insert_of_notMem htF, hFk] at hle
    omega
  have hFB : (F.card : ℝ) ≤ B :=
    hpt F (fun t ht => (hFE t ht).1) hFs (fun t ht => (hFE t ht).2)
  calc volume E ≤ volume (⋃ p ∈ F, Metric.ball p 1) := measure_mono hcover
    _ ≤ ∑ p ∈ F, volume (Metric.ball p 1) := measure_biUnion_finset_le F _
    _ = ∑ p ∈ F, ENNReal.ofReal 2 := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Real.volume_ball]
        norm_num
    _ = ENNReal.ofReal (∑ p ∈ F, (2 : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)).symm
    _ ≤ ENNReal.ofReal (2 * (L * (8 * K₁ + 16 * lam * K₁ ^ 3)) * Real.log (2 * T) *
            (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_const, nsmul_eq_mul]
        have e : 2 * (L * (8 * K₁ + 16 * lam * K₁ ^ 3)) * Real.log (2 * T) *
            (A * N / V ^ 2 + T * A ^ 3 * N / V ^ 6) = 2 * B := by rw [hB_def, hX_def]; ring
        rw [e]
        linarith

end Selberg.LargeValues
