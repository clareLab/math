module

public import B0197.Profile.ShellKernel

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem monotone_clampUnit : Monotone clampUnit := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)

theorem abs_clampUnit_sub_le (s s' : ℝ) : |clampUnit s - clampUnit s'| ≤ |s - s'| := by
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 s) 1 (max 0 s')
  have h2 := abs_max_sub_max_le_abs s s' 0
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 s - max 0 s'))] at h1
  rw [max_comm s 0, max_comm s' 0] at h2
  exact h1.trans h2

def shellStep (s : ℝ) : ℝ := clampUnit (2 - s)

theorem shellStep_nonneg (s : ℝ) : 0 ≤ shellStep s := clampUnit_nonneg _

theorem shellStep_le_one (s : ℝ) : shellStep s ≤ 1 := clampUnit_le_one _

theorem shellStep_antitone : Antitone shellStep := fun _ _ h =>
  monotone_clampUnit (by linarith)

theorem shellStep_eq_one {s : ℝ} (hs : s ≤ 1) : shellStep s = 1 :=
  clampUnit_eq_one (by linarith)

theorem shellStep_eq_zero {s : ℝ} (hs : 2 ≤ s) : shellStep s = 0 :=
  clampUnit_eq_zero (by linarith)

theorem abs_shellStep_sub_le (s s' : ℝ) : |shellStep s - shellStep s'| ≤ |s - s'| := by
  refine (abs_clampUnit_sub_le _ _).trans (le_of_eq ?_)
  rw [show 2 - s - (2 - s') = -(s - s') by ring, abs_neg]

def shellWeight (r t : ℝ) : ℝ := shellStep (t / (2 * r)) - shellStep (t / r)

theorem shellWeight_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ shellWeight r t := by
  rw [shellWeight, sub_nonneg]
  exact shellStep_antitone (div_le_div_of_nonneg_left ht hr (by linarith))

theorem shellWeight_le_one (r t : ℝ) : shellWeight r t ≤ 1 := by
  rw [shellWeight]
  linarith [shellStep_le_one (t / (2 * r)), shellStep_nonneg (t / r)]

theorem abs_shellWeight_le_one {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : |shellWeight r t| ≤ 1 := by
  rw [abs_of_nonneg (shellWeight_nonneg hr ht)]
  exact shellWeight_le_one r t

theorem shellWeight_eq_zero_of_le {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : shellWeight r t = 0 := by
  rw [shellWeight, shellStep_eq_one ((div_le_one hr).2 ht),
    shellStep_eq_one ((div_le_one (by linarith)).2 (by linarith)), sub_self]

theorem shellWeight_eq_zero_of_ge {r t : ℝ} (hr : 0 < r) (ht : 4 * r ≤ t) :
    shellWeight r t = 0 := by
  rw [shellWeight, shellStep_eq_zero ((le_div_iff₀ (by linarith)).2 (by linarith)),
    shellStep_eq_zero ((le_div_iff₀ hr).2 (by linarith)), sub_self]

theorem abs_shellWeight_sub_le {r : ℝ} (hr : 0 < r) (t t' : ℝ) :
    |shellWeight r t - shellWeight r t'| ≤ 2 / r * |t - t'| := by
  have h1 := abs_shellStep_sub_le (t / (2 * r)) (t' / (2 * r))
  have h2 := abs_shellStep_sub_le (t / r) (t' / r)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at h1
  rw [← sub_div, abs_div, abs_of_pos hr] at h2
  have h3 : |shellWeight r t - shellWeight r t'| ≤
      |shellStep (t / (2 * r)) - shellStep (t' / (2 * r))| +
        |shellStep (t / r) - shellStep (t' / r)| := by
    refine le_of_eq_of_le ?_ (abs_sub _ _)
    unfold shellWeight
    congr 1
    ring
  have hd : 0 ≤ |t - t'| / r := div_nonneg (abs_nonneg _) hr.le
  have e1 : |t - t'| / (2 * r) = |t - t'| / r / 2 := by ring
  have e2 : 2 / r * |t - t'| = 2 * (|t - t'| / r) := by ring
  linarith

theorem two_mul_zpow_succ (a : ℤ) (n : ℕ) :
    (2 : ℝ) * 2 ^ (a + (n : ℤ)) = 2 ^ (a + ((n + 1 : ℕ) : ℤ)) := by
  rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ two_ne_zero, mul_comm]

theorem sum_shellWeight (a : ℤ) (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t =
      shellStep (t / (2 : ℝ) ^ (a + (N : ℤ))) - shellStep (t / (2 : ℝ) ^ a) := by
  have h : ∀ n : ℕ, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t =
      shellStep (t / (2 : ℝ) ^ (a + ((n + 1 : ℕ) : ℤ))) -
        shellStep (t / (2 : ℝ) ^ (a + (n : ℤ))) := fun n => by
    rw [shellWeight, two_mul_zpow_succ]
  simp_rw [h]
  rw [Finset.sum_range_sub (fun n : ℕ => shellStep (t / (2 : ℝ) ^ (a + (n : ℤ)))) N,
    Nat.cast_zero, add_zero]

theorem sum_shellWeight_le_one (a : ℤ) (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t ≤ 1 := by
  rw [sum_shellWeight]
  linarith [shellStep_le_one (t / (2 : ℝ) ^ (a + (N : ℤ))), shellStep_nonneg (t / (2 : ℝ) ^ a)]

theorem sum_shellWeight_eq_one {a : ℤ} {N : ℕ} {t : ℝ} (h1 : (2 : ℝ) ^ (a + 1) ≤ t)
    (h2 : t ≤ (2 : ℝ) ^ (a + (N : ℤ))) :
    ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t = 1 := by
  have hp : (0 : ℝ) < 2 ^ a := zpow_pos two_pos _
  rw [zpow_add_one₀ two_ne_zero] at h1
  rw [sum_shellWeight, shellStep_eq_one ((div_le_one (zpow_pos two_pos _)).2 h2),
    shellStep_eq_zero ((le_div_iff₀ hp).2 (by linarith)), sub_zero]

theorem sum_subset_shellWeight_le_one {a : ℤ} {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range N) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n ∈ S, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ =>
    shellWeight_nonneg (zpow_pos two_pos _) ht).trans (sum_shellWeight_le_one a N t)

def wideWeight (r t : ℝ) : ℝ := shellStep (t / (8 * r)) - shellStep (4 * t / r)

theorem wideWeight_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ wideWeight r t := by
  rw [wideWeight, sub_nonneg]
  refine shellStep_antitone ?_
  rw [div_le_div_iff₀ (by linarith) hr]
  nlinarith

theorem wideWeight_eq_one {r t : ℝ} (hr : 0 < r) (h1 : r / 2 ≤ t) (h2 : t ≤ 8 * r) :
    wideWeight r t = 1 := by
  rw [wideWeight, shellStep_eq_one ((div_le_one (by linarith)).2 h2),
    shellStep_eq_zero ((le_div_iff₀ hr).2 (by linarith)), sub_zero]

theorem wideWeight_eq_sum (a : ℤ) (n : ℕ) (t : ℝ) :
    wideWeight ((2 : ℝ) ^ (a + (n : ℤ))) t =
      ∑ i ∈ Finset.range 5, shellWeight ((2 : ℝ) ^ (a + (n : ℤ) - 2 + (i : ℤ))) t := by
  rw [sum_shellWeight, wideWeight]
  have hp : (0 : ℝ) < 2 ^ (a + (n : ℤ)) := zpow_pos two_pos _
  have e1 : (2 : ℝ) ^ (a + (n : ℤ) - 2 + ((5 : ℕ) : ℤ)) = 8 * 2 ^ (a + (n : ℤ)) := by
    rw [show a + (n : ℤ) - 2 + ((5 : ℕ) : ℤ) = (a + (n : ℤ)) + 3 by push_cast; ring,
      zpow_add₀ two_ne_zero]
    norm_num
    ring
  have e2 : (2 : ℝ) ^ (a + (n : ℤ) - 2) = 2 ^ (a + (n : ℤ)) / 4 := by
    rw [zpow_sub₀ two_ne_zero]
    norm_num
  rw [e1, e2]
  congr 2
  field_simp

theorem sum_wideWeight_le (a : ℤ) (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range N, wideWeight ((2 : ℝ) ^ (a + (n : ℤ))) t ≤ 5 := by
  simp_rw [wideWeight_eq_sum]
  rw [Finset.sum_comm]
  calc ∑ i ∈ Finset.range 5, ∑ n ∈ Finset.range N,
        shellWeight ((2 : ℝ) ^ (a + (n : ℤ) - 2 + (i : ℤ))) t =
      ∑ i ∈ Finset.range 5, ∑ n ∈ Finset.range N,
        shellWeight ((2 : ℝ) ^ (a - 2 + (i : ℤ) + (n : ℤ))) t :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by
          rw [show a + (n : ℤ) - 2 + (i : ℤ) = a - 2 + (i : ℤ) + (n : ℤ) by ring]
    _ ≤ ∑ _i ∈ Finset.range 5, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => sum_shellWeight_le_one _ _ _
    _ = 5 := by simp

variable [Fact (0 < k)]

theorem continuous_clamp_heisDist (r : ℝ) (y : Heis k) :
    Continuous fun u : Heis k => clampUnit (2 - 16 * heisDist y u / r) :=
  continuous_clampUnit.comp (continuous_const.sub
    ((continuous_const.mul (continuous_const.dist continuous_id)).div_const r))

theorem integrable_clamp_heisDist (m : Measure (Heis k)) [IsFiniteMeasure m] (r : ℝ)
    (y : Heis k) : Integrable (fun u : Heis k => clampUnit (2 - 16 * heisDist y u / r)) m :=
  Integrable.of_bound (continuous_clamp_heisDist r y).aestronglyMeasurable 1
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact abs_clampUnit_le _)

def concentrationIntegral (m : Measure (Heis k)) (r : ℝ) (y : Heis k) : ℝ :=
  ∫ u, clampUnit (2 - 16 * heisDist y u / r) ∂m

def concentration (m : Measure (Heis k)) (ε r : ℝ) (y : Heis k) : ℝ :=
  clampUnit (2 / ε * concentrationIntegral m r y - 1)

omit [Fact (0 < k)] in
theorem concentration_nonneg (m : Measure (Heis k)) (ε r : ℝ) (y : Heis k) :
    0 ≤ concentration m ε r y := clampUnit_nonneg _

omit [Fact (0 < k)] in
theorem concentration_le_one (m : Measure (Heis k)) (ε r : ℝ) (y : Heis k) :
    concentration m ε r y ≤ 1 := clampUnit_le_one _

theorem concentrationIntegral_le (m : Measure (Heis k)) [IsFiniteMeasure m] {r : ℝ} (hr : 0 < r)
    (y : Heis k) : concentrationIntegral m r y ≤ m.real (closedBall y (r / 8)) := by
  have hle : ∀ u, clampUnit (2 - 16 * heisDist y u / r) ≤
      (closedBall y (r / 8)).indicator 1 u := fun u => by
    by_cases hu : u ∈ closedBall y (r / 8)
    · rw [Set.indicator_of_mem hu, Pi.one_apply]
      exact clampUnit_le_one _
    · rw [Set.indicator_of_notMem hu]
      rw [mem_closedBall, dist_comm, dist_eq_heisDist, not_le] at hu
      have h : 2 ≤ 16 * heisDist y u / r := by
        rw [le_div_iff₀ hr]
        linarith
      exact (clampUnit_eq_zero (by linarith)).le
  calc concentrationIntegral m r y ≤ ∫ u, (closedBall y (r / 8)).indicator 1 u ∂m :=
        integral_mono (integrable_clamp_heisDist m r y)
          ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall) hle
    _ = m.real (closedBall y (r / 8)) := integral_indicator_one measurableSet_closedBall

theorem le_concentrationIntegral (m : Measure (Heis k)) [IsFiniteMeasure m] {r : ℝ} (hr : 0 < r)
    (y : Heis k) : m.real (closedBall y (r / 16)) ≤ concentrationIntegral m r y := by
  have hle : ∀ u, (closedBall y (r / 16)).indicator (1 : Heis k → ℝ) u ≤
      clampUnit (2 - 16 * heisDist y u / r) := fun u => by
    by_cases hu : u ∈ closedBall y (r / 16)
    · rw [Set.indicator_of_mem hu, Pi.one_apply]
      rw [mem_closedBall, dist_comm, dist_eq_heisDist] at hu
      have h : 16 * heisDist y u / r ≤ 1 := by
        rw [div_le_iff₀ hr]
        linarith
      exact (clampUnit_eq_one (by linarith)).ge
    · rw [Set.indicator_of_notMem hu]
      exact clampUnit_nonneg _
  calc m.real (closedBall y (r / 16)) = ∫ u, (closedBall y (r / 16)).indicator 1 u ∂m :=
        (integral_indicator_one measurableSet_closedBall).symm
    _ ≤ concentrationIntegral m r y :=
        integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall)
          (integrable_clamp_heisDist m r y) hle

theorem measureReal_closedBall_lt_of_concentration_pos (m : Measure (Heis k)) [IsFiniteMeasure m]
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {y : Heis k} (h : 0 < concentration m ε r y) :
    ε / 2 < m.real (closedBall y (r / 8)) := by
  have h1 : 0 < 2 / ε * concentrationIntegral m r y - 1 := by
    by_contra hc
    rw [concentration, clampUnit_eq_zero (not_lt.1 hc)] at h
    exact lt_irrefl 0 h
  have h2 : ε / 2 < concentrationIntegral m r y := by
    rw [div_mul_eq_mul_div, sub_pos, one_lt_div hε] at h1
    linarith
  exact h2.trans_le (concentrationIntegral_le m hr y)

theorem measureReal_closedBall_lt_of_concentration_lt_one (m : Measure (Heis k))
    [IsFiniteMeasure m] {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {y : Heis k}
    (h : concentration m ε r y < 1) : m.real (closedBall y (r / 16)) < ε := by
  have h1 : 2 / ε * concentrationIntegral m r y - 1 < 1 := by
    by_contra hc
    rw [concentration, clampUnit_eq_one (not_lt.1 hc)] at h
    exact lt_irrefl 1 h
  have h2 : concentrationIntegral m r y < ε := by
    rw [div_mul_eq_mul_div, sub_lt_iff_lt_add, div_lt_iff₀ hε] at h1
    linarith
  exact (le_concentrationIntegral m hr y).trans_lt h2

theorem abs_concentrationIntegral_sub_le (m : Measure (Heis k)) [IsFiniteMeasure m] {r : ℝ}
    (hr : 0 < r) (y y' : Heis k) :
    |concentrationIntegral m r y - concentrationIntegral m r y'| ≤
      16 / r * heisDist y y' * m.real Set.univ := by
  rw [concentrationIntegral, concentrationIntegral,
    ← integral_sub (integrable_clamp_heisDist m r y) (integrable_clamp_heisDist m r y'),
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_clampUnit_sub_le _ _).trans ?_
  rw [show 2 - 16 * heisDist y u / r - (2 - 16 * heisDist y' u / r) =
      16 / r * (heisDist y' u - heisDist y u) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 16 / r)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := abs_dist_sub_le y' y u
  rw [dist_eq_heisDist, dist_eq_heisDist, dist_eq_heisDist, heisDist_comm y' u,
    heisDist_comm y u, heisDist_comm y' y] at h
  rw [heisDist_comm y u, heisDist_comm y' u]
  exact h

theorem abs_concentration_sub_le (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (y y' : Heis k) :
    |concentration m ε r y - concentration m ε r y'| ≤
      32 * m.real Set.univ / (ε * r) * heisDist y y' := by
  refine (abs_clampUnit_sub_le _ _).trans ?_
  rw [show 2 / ε * concentrationIntegral m r y - 1 - (2 / ε * concentrationIntegral m r y' - 1) =
      2 / ε * (concentrationIntegral m r y - concentrationIntegral m r y') by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / ε)]
  refine (mul_le_mul_of_nonneg_left (abs_concentrationIntegral_sub_le m hr y y')
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem continuous_concentration (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) : Continuous (concentration m ε r) := by
  refine (LipschitzWith.of_dist_le' (K := 32 * m.real Set.univ / (ε * r)) fun y y' => ?_).continuous
  rw [Real.dist_eq, dist_eq_heisDist]
  exact abs_concentration_sub_le m hε hr y y'

theorem exists_covering_number (hk : 0 < k) : ∃ N : ℕ, ∀ (m : Measure (Heis k)) (x : Heis k)
    (r : ℝ) (c : ENNReal), 0 < r → ∀ A : Set (Heis k), A ⊆ closedBall x (4 * r) →
      (∀ y ∈ A, m (closedBall y (r / 16)) ≤ c) → m A ≤ N * c := by
  classical
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (1 : Heis k) 4) (show (0 : ℝ) < 1 / 32 by norm_num)
  refine ⟨ht.toFinset.card, fun m x r c hr A hA hAc => ?_⟩
  set b : Heis k → Heis k := fun p => x * dilation r p with hb
  have hsub : A ⊆ ⋃ p ∈ ht.toFinset, (A ∩ ball (b p) (r / 32)) := by
    intro z hz
    have hz1 := hA hz
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at hz1
    have hz' : dilation r⁻¹ (x⁻¹ * z) ∈ closedBall (1 : Heis k) 4 := by
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, heisDist_one_dilation hk hr,
        inv_mul_le_iff₀ hr]
      linarith
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 (hcover hz')
    refine Set.mem_iUnion₂.2 ⟨p, ht.mem_toFinset.2 hp, hz, ?_⟩
    rw [mem_ball, dist_eq_heisDist] at hzp ⊢
    have hz2 : z = x * dilation r (dilation r⁻¹ (x⁻¹ * z)) := by
      rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one_left, mul_inv_cancel_left]
    rw [hz2, hb, heisDist_mul_left, heisDist_dilation hk hr,
      show r / 32 = r * (1 / 32) by ring]
    exact mul_lt_mul_of_pos_left hzp hr
  calc m A ≤ m (⋃ p ∈ ht.toFinset, (A ∩ ball (b p) (r / 32))) := measure_mono hsub
    _ ≤ ∑ p ∈ ht.toFinset, m (A ∩ ball (b p) (r / 32)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ ht.toFinset, c := Finset.sum_le_sum fun p _ => ?_
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases (A ∩ ball (b p) (r / 32)).eq_empty_or_nonempty with he | ⟨y, hyA, hyb⟩
  · rw [he, measure_empty]
    exact bot_le
  · refine (measure_mono fun z hz => ?_).trans (hAc y hyA)
    have hzb := hz.2
    rw [mem_ball] at hyb hzb
    rw [mem_closedBall]
    calc dist z y ≤ dist z (b p) + dist y (b p) := dist_triangle_right _ _ _
      _ ≤ r / 16 := by linarith

end

end B0197
