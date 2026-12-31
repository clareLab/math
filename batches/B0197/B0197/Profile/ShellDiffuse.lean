module

public import B0197.Profile.ShellTerms

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ} [Fact (0 < k)]

theorem measureReal_le_of_covering {N₀ : ℕ}
    (hN₀ : ∀ (m : Measure (Heis k)) (x : Heis k) (r : ℝ) (c : ENNReal), 0 < r →
      ∀ A : Set (Heis k), A ⊆ closedBall x (4 * r) →
        (∀ y ∈ A, m (closedBall y (r / 16)) ≤ c) → m A ≤ N₀ * c)
    (m : Measure (Heis k)) [IsFiniteMeasure m] {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (x : Heis k) {A : Set (Heis k)} (hA : A ⊆ closedBall x (4 * r))
    (hAε : ∀ y ∈ A, m.real (closedBall y (r / 16)) < ε) : m.real A ≤ N₀ * ε := by
  have h := hN₀ m x r (ENNReal.ofReal ε) hr A hA fun y hy =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).2 (hAε y hy).le
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N₀)
    ENNReal.ofReal_ne_top) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hε.le]

theorem abs_sum_diffuse_le (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) {N₀ : ℕ}
    (hN₀ : ∀ (m : Measure (Heis k)) (x : Heis k) (r : ℝ) (c : ENNReal), 0 < r →
      ∀ A : Set (Heis k), A ⊆ closedBall x (4 * r) →
        (∀ y ∈ A, m (closedBall y (r / 16)) ≤ c) → m A ≤ N₀ * c)
    (m : Measure (Heis k)) [IsFiniteMeasure m] {σ : Heis k → HorizontalSpace k}
    (hσ1 : ∀ y, ‖σ y‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (J : Finset ℤ) (a : ℤ) (N : ℕ)
    (x : Heis k) :
    |∑ n ∈ Finset.range N, (1 - concentration m ε ((2 : ℝ) ^ (a + (n : ℤ))) x) *
      ∫ y, (shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) (heisDist x y) *
        (1 - concentration m ε ((2 : ℝ) ^ (a + (n : ℤ))) y)) *
          comparisonKernel hk J y x (σ y) (σ x) ∂m| ≤ (1 + 6 * N₀) * C * ε := by
  classical
  set r : ℕ → ℝ := fun n => (2 : ℝ) ^ (a + (n : ℤ)) with hrdef
  have hr : ∀ n, 0 < r n := fun n => zpow_pos two_pos _
  set γ : ℕ → Heis k → ℝ := fun n => concentration m ε (r n) with hγdef
  set K : Heis k → ℝ := fun y => comparisonKernel hk J y x (σ y) (σ x) with hKdef
  set I : ℕ → ℝ := fun n => ∫ y, (shellWeight (r n) (heisDist x y) * (1 - γ n y)) * K y ∂m
    with hIdef
  show |∑ n ∈ Finset.range N, (1 - γ n x) * I n| ≤ (1 + 6 * N₀) * C * ε
  have hK : ∀ y, |K y| ≤ C := fun y =>
    abs_comparisonKernel_le_of_norm_le_one hk hC0 hC J y x (hσ1 y) (hσ1 x)
  have hγ0 : ∀ n y, 0 ≤ 1 - γ n y := fun n y => by
    have := concentration_le_one m ε (r n) y
    simp only [hγdef]
    linarith
  have hγ1 : ∀ n y, 1 - γ n y ≤ 1 := fun n y => by
    have := concentration_nonneg m ε (r n) y
    simp only [hγdef]
    linarith
  have hfac : ∀ n, |(1 - γ n x) * I n| ≤ |I n| := fun n => by
    rw [abs_mul, abs_of_nonneg (hγ0 n x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hγ1 n x)
  set S := (Finset.range N).filter fun n => γ n x < 1 with hSdef
  have hsplit : ∑ n ∈ Finset.range N, (1 - γ n x) * I n = ∑ n ∈ S, (1 - γ n x) * I n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => γ n x < 1)]
    rw [Finset.sum_eq_zero (s := (Finset.range N).filter fun n => ¬ γ n x < 1)
      (fun n hn => ?_), add_zero]
    have h1 := (Finset.mem_filter.1 hn).2
    have h2 : γ n x = 1 := le_antisymm (concentration_le_one m ε (r n) x) (not_lt.1 h1)
    rw [h2, sub_self, zero_mul]
  rw [hsplit]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty, abs_zero]
    positivity
  set n₀ := S.max' hS with hn₀def
  have hn₀S : n₀ ∈ S := S.max'_mem hS
  have hle₀ : ∀ n ∈ S, n ≤ n₀ := fun n hn => S.le_max' n hn
  have hγn₀ : γ n₀ x < 1 := (Finset.mem_filter.1 hn₀S).2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n + 6 ≤ n₀)]
  refine (abs_add_le _ _).trans ?_
  set B := closedBall x (r n₀ / 16) with hBdef
  have hmB : m.real B < ε := measureReal_closedBall_lt_of_concentration_lt_one m hε (hr n₀) hγn₀
  have hlow : |∑ n ∈ S.filter (fun n => n + 6 ≤ n₀), (1 - γ n x) * I n| ≤ C * ε := by
    set g : ℕ → Heis k → ℝ := fun n => B.indicator
      (fun y => C * shellWeight (r n) (heisDist x y)) with hgdef
    have hgi : ∀ n, Integrable (g n) m := fun n => by
      refine Integrable.indicator ?_ measurableSet_closedBall
      refine Integrable.of_bound ((continuous_const.mul ((continuous_shellWeight (r n)).comp
        (continuous_const.dist continuous_id))).aestronglyMeasurable) C
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
      exact mul_le_of_le_one_right hC0 (abs_shellWeight_le_one (hr n) (heisDist_nonneg x y))
    have hIn : ∀ n ∈ S.filter (fun n => n + 6 ≤ n₀), |I n| ≤ ∫ y, g n y ∂m := fun n hn => by
      have hn6 := (Finset.mem_filter.1 hn).2
      have hscale : 4 * r n ≤ r n₀ / 16 := by
        have h1 : (2 : ℝ) ^ (a + ((n + 6 : ℕ) : ℤ)) ≤ 2 ^ (a + (n₀ : ℤ)) :=
          zpow_le_zpow_right₀ one_le_two (by push_cast; omega)
        have h2 : (2 : ℝ) ^ (a + ((n + 6 : ℕ) : ℤ)) = 2 ^ (a + (n : ℤ)) * 64 := by
          rw [show a + ((n + 6 : ℕ) : ℤ) = a + (n : ℤ) + 6 by push_cast; ring,
            zpow_add₀ two_ne_zero]
          norm_num
        simp only [hrdef]
        linarith
      rw [hIdef, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hgi n) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hγ0 n y),
        abs_of_nonneg (shellWeight_nonneg (hr n) (heisDist_nonneg x y))]
      by_cases hy : y ∈ B
      · show _ ≤ B.indicator (fun y => C * shellWeight (r n) (heisDist x y)) y
        rw [Set.indicator_of_mem hy]
        have hw := shellWeight_nonneg (hr n) (heisDist_nonneg x y)
        calc shellWeight (r n) (heisDist x y) * (1 - γ n y) * |K y| ≤
              shellWeight (r n) (heisDist x y) * 1 * C :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hγ1 n y) hw) (hK y) (abs_nonneg _)
              (by positivity)
          _ = C * shellWeight (r n) (heisDist x y) := by ring
      · show _ ≤ B.indicator (fun y => C * shellWeight (r n) (heisDist x y)) y
        rw [Set.indicator_of_notMem hy]
        rw [hBdef, mem_closedBall, dist_comm, dist_eq_heisDist, not_le] at hy
        rw [shellWeight_eq_zero_of_ge (hr n) (by linarith), zero_mul, zero_mul]
    calc |∑ n ∈ S.filter (fun n => n + 6 ≤ n₀), (1 - γ n x) * I n| ≤
          ∑ n ∈ S.filter (fun n => n + 6 ≤ n₀), |(1 - γ n x) * I n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S.filter (fun n => n + 6 ≤ n₀), ∫ y, g n y ∂m :=
          Finset.sum_le_sum fun n hn => (hfac n).trans (hIn n hn)
      _ = ∫ y, ∑ n ∈ S.filter (fun n => n + 6 ≤ n₀), g n y ∂m :=
          (integral_finsetSum _ fun n _ => hgi n).symm
      _ ≤ ∫ y, B.indicator (fun _ => C) y ∂m := by
          refine integral_mono (integrable_finsetSum _ fun n _ => hgi n)
            ((integrable_const C).indicator measurableSet_closedBall) fun y => ?_
          by_cases hy : y ∈ B
          · simp only [hgdef, Set.indicator_of_mem hy]
            rw [← Finset.mul_sum]
            refine mul_le_of_le_one_right hC0 (sum_subset_shellWeight_le_one (N := N) ?_
              (heisDist_nonneg x y))
            exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · simp only [hgdef, Set.indicator_of_notMem hy, Finset.sum_const_zero, le_refl]
      _ = m.real B * C := by rw [integral_indicator_const C measurableSet_closedBall, smul_eq_mul]
      _ ≤ ε * C := mul_le_mul_of_nonneg_right hmB.le hC0
      _ = C * ε := mul_comm _ _
  have hhigh : |∑ n ∈ S.filter (fun n => ¬ n + 6 ≤ n₀), (1 - γ n x) * I n| ≤
      6 * N₀ * C * ε := by
    have hIn : ∀ n, |I n| ≤ C * (N₀ * ε) := fun n => by
      set A := closedBall x (4 * r n) ∩ {y | γ n y < 1} with hAdef
      have hAm : MeasurableSet A := measurableSet_closedBall.inter
        (isOpen_lt (continuous_concentration m hε (hr n)) continuous_const).measurableSet
      have hmA : m.real A ≤ N₀ * ε := measureReal_le_of_covering hN₀ m hε (hr n) x
        Set.inter_subset_left fun y hy =>
          measureReal_closedBall_lt_of_concentration_lt_one m hε (hr n) hy.2
      rw [hIdef, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrable_const C).indicator hAm)
        (ae_of_all _ fun y => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hγ0 n y)]
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          calc |shellWeight (r n) (heisDist x y)| * (1 - γ n y) * |K y| ≤ 1 * 1 * C :=
                mul_le_mul (mul_le_mul (abs_shellWeight_le_one (hr n) (heisDist_nonneg x y))
                  (hγ1 n y) (hγ0 n y) zero_le_one) (hK y) (abs_nonneg _) (by norm_num)
            _ = C := by ring
        · rw [Set.indicator_of_notMem hy]
          rw [hAdef, Set.mem_inter_iff, not_and_or] at hy
          rcases hy with hy | hy
          · rw [mem_closedBall, dist_comm, dist_eq_heisDist, not_le] at hy
            rw [shellWeight_eq_zero_of_ge (hr n) hy.le, abs_zero, zero_mul, zero_mul]
          · have h2 : γ n y = 1 := le_antisymm (concentration_le_one m ε (r n) y) (not_lt.1 hy)
            rw [h2, sub_self, mul_zero, zero_mul]
      · rw [integral_indicator_const C hAm, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hmA hC0
    have hcard : (S.filter (fun n => ¬ n + 6 ≤ n₀)).card ≤ 6 := by
      have hsub : S.filter (fun n => ¬ n + 6 ≤ n₀) ⊆ Finset.Icc (n₀ + 1 - 6) n₀ := fun n hn => by
        have h1 := Finset.mem_filter.1 hn
        have h2 := hle₀ n h1.1
        rw [Finset.mem_Icc]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    calc |∑ n ∈ S.filter (fun n => ¬ n + 6 ≤ n₀), (1 - γ n x) * I n| ≤
          ∑ n ∈ S.filter (fun n => ¬ n + 6 ≤ n₀), |(1 - γ n x) * I n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S.filter (fun n => ¬ n + 6 ≤ n₀), C * (N₀ * ε) :=
          Finset.sum_le_sum fun n _ => (hfac n).trans (hIn n)
      _ = (S.filter (fun n => ¬ n + 6 ≤ n₀)).card * (C * (N₀ * ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (C * (N₀ * ε)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (by positivity)
      _ = 6 * N₀ * C * ε := by ring
  have : (1 + 6 * (N₀ : ℝ)) * C * ε = C * ε + 6 * N₀ * C * ε := by ring
  rw [this]
  exact add_le_add hlow hhigh

end

end B0197
