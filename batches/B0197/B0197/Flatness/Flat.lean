module

public import B0197.Flatness.FineLayers

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem partialComponent_sub_eq (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    {j j' : ℤ} (h : j ≤ j') (x : Heis k) :
    partialComponent a p j' x - partialComponent a p j x =
      ∑ i ∈ Finset.Ioc j j', layerComponent i p (a i) x := by
  classical
  have h1 : partialComponent a p j' x = partialComponent a p j x +
      ∑ i ∈ a.support with j < i ∧ i ≤ j', layerComponent i p (a i) x := by
    unfold partialComponent
    rw [← Finset.sum_filter_add_sum_filter_not (a.support.filter fun i => i ≤ j') (fun i => i ≤ j),
      Finset.filter_filter, Finset.filter_filter,
      Finset.filter_congr fun i _ => show i ≤ j' ∧ i ≤ j ↔ i ≤ j from
        ⟨fun hi => hi.2, fun hi => ⟨hi.trans h, hi⟩⟩,
      Finset.filter_congr fun i _ => show i ≤ j' ∧ ¬ i ≤ j ↔ j < i ∧ i ≤ j' from
        ⟨fun hi => ⟨lt_of_not_ge hi.2, hi.1⟩, fun hi => ⟨hi.2, not_le.2 hi.1⟩⟩]
  rw [h1, add_sub_cancel_left]
  refine Finset.sum_subset (fun i hi => Finset.mem_Ioc.2 (Finset.mem_filter.1 hi).2)
    fun i hi hni => ?_
  have hns : i ∉ a.support := fun hs => hni (Finset.mem_filter.2 ⟨hs, Finset.mem_Ioc.1 hi⟩)
  rw [Finsupp.notMem_support_iff.1 hns, layerComponent_zero hk]

theorem abs_sum_Ioc_le {j j' : ℤ} {N : ℕ} (hN : (Finset.Ioc j j').card ≤ N) {f : ℤ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ i ∈ Finset.Ioc j j', |f i| ≤ δ) :
    |∑ i ∈ Finset.Ioc j j', f i| ≤ N * δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ

variable [Fact (0 < k)]

theorem tendsto_setIntegral_flat_component (hk : 0 < k) {b : ℕ → Test k}
    (hb : ∀ n, b n ∈ testBall k) {c : ℕ → Heis k × ℤ}
    (hnc : ∀ (s r : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ IsComparable (c ∘ ψ) (listedSystem b s r ∘ ψ))
    (p : (Fin k → ℝ) × (Fin k → ℝ)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R,
      |inner ℝ (gradientField hk (b n) ((coordinateMap (c n).1 (c n).2).symm y))
        (horizontalEquiv k p) - partialComponent (b n) p (-(c n).2 - 1) (c n).1|)
      atTop (𝓝 0) := by
  obtain ⟨Co, hCo0, hCo⟩ := abs_partialComponent_sub_le hk p
  obtain ⟨Cf, hCf0, hCf⟩ := setIntegral_abs_fine_le hk p
  set V := volume.real (closedBall (1 : Heis k) R)
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro θ hθ
  set K := V * Co * R + Cf * R ^ (k + 1)
  have hK : 0 ≤ K := by positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (R + K * 2 / θ) (one_lt_two : (1 : ℝ) < 2)
  have hJR : R ≤ (2 : ℝ) ^ ((J : ℤ) + 1) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_one]
    have : 0 ≤ K * 2 / θ := by positivity
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) J]
  have hJK : K * (2 : ℝ) ^ (-(J : ℤ)) < θ / 2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos two_pos J)]
    have h1 : K * 2 / θ < 2 ^ J := by
      have : 0 ≤ R := hR.le
      linarith
    rw [div_lt_iff₀ hθ] at h1
    linarith
  set δ := θ / (4 * (2 * J + 1) * (V + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_layerComponent_sq_le hk hb hnc p J R (ε := δ ^ 2) (by positivity)]
    with n hn
  set m := (c n).2
  set z := (c n).1
  set τ := (coordinateMap z m).symm
  have hai := norm_le_one_of_mem_testBall hk (hb n)
  have hs := zpow_pos (two_pos : (0 : ℝ) < 2) m
  set fine : Heis k → ℝ := fun x => ∑ i ∈ (b n).support with -m + J < i,
    layerComponent i p (b n i) x
  set A := Co * (R * (2 : ℝ) ^ (-(J : ℤ))) + 2 * ((2 * J + 1) * δ)
  have hmid : ∀ x : Heis k, heisDist z x ≤ R * 2 ^ m → ∀ i ∈ Finset.Ioc (-m - J - 1) (-m + J),
      |layerComponent i p (b n i) x| ≤ δ := by
    intro x hx i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    have h1 := hn i (abs_le.2 ⟨by omega, by omega⟩) x hx
    exact abs_le.2 (abs_le_of_sq_le_sq' h1 hδ.le)
  have hpt : ∀ y ∈ closedBall (1 : Heis k) R,
      |inner ℝ (gradientField hk (b n) (τ y)) (horizontalEquiv k p) -
        partialComponent (b n) p (-m - 1) z| ≤ A + |fine (τ y)| := by
    intro y hy
    have hx : heisDist z (τ y) ≤ R * 2 ^ m := by
      have h1 := (mem_closedBall_iff_coordinateMap_symm hk z m R y).1 hy
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at h1
      exact h1
    have hF : inner ℝ (gradientField hk (b n) (τ y)) (horizontalEquiv k p) =
        partialComponent (b n) p (-m + J) (τ y) + fine (τ y) := by
      rw [partialComponent_add_upper hk (b n) p (-m + J) (τ y)]
      congr 1
      exact Finset.sum_congr (Finset.filter_congr fun i _ => not_le) fun i _ => rfl
    have hP2 := partialComponent_sub_eq hk (b n) p
      (show -m - J - 1 ≤ -m + J by omega) (τ y)
    have hP0 := partialComponent_sub_eq hk (b n) p (show -m - J - 1 ≤ -m - 1 by omega) z
    have hosc := hCo (b n) hai (-m - J - 1) (R * 2 ^ m) z (τ y) (by positivity) (by
      rw [scale, show -(-m - (J : ℤ) - 1) = m + ((J : ℤ) + 1) by ring, zpow_add₀ two_ne_zero,
        mul_comm]
      exact mul_le_mul_of_nonneg_left hJR hs.le) hx
    have hratio : R * 2 ^ m / scale (-m - J - 1) ≤ R * (2 : ℝ) ^ (-(J : ℤ)) := by
      rw [mul_div_assoc, scale, ← zpow_sub₀ two_ne_zero]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (by omega)) hR.le
    have hS2 := abs_sum_Ioc_le (N := 2 * J + 1) (by rw [Int.card_Ioc]; omega) hδ.le
      (hmid (τ y) hx)
    have hz0 : heisDist z z ≤ R * 2 ^ m := by
      rw [heisDist_self]
      positivity
    have hzi : ∀ i ∈ Finset.Ioc (-m - J - 1) (-m - 1), |layerComponent i p (b n i) z| ≤ δ := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
      exact hmid z hz0 i (Finset.mem_Ioc.2 ⟨hi1, by omega⟩)
    have hcard0 : (Finset.Ioc (-m - J - 1) (-m - 1)).card ≤ 2 * J + 1 := by
      rw [Int.card_Ioc]
      omega
    have hS0 := abs_sum_Ioc_le hcard0 hδ.le hzi
    push_cast at hS2 hS0
    have e : inner ℝ (gradientField hk (b n) (τ y)) (horizontalEquiv k p) -
        partialComponent (b n) p (-m - 1) z =
        (partialComponent (b n) p (-m - J - 1) (τ y) - partialComponent (b n) p (-m - J - 1) z) +
          ∑ i ∈ Finset.Ioc (-m - J - 1) (-m + J), layerComponent i p (b n i) (τ y) -
          ∑ i ∈ Finset.Ioc (-m - J - 1) (-m - 1), layerComponent i p (b n i) z + fine (τ y) := by
      rw [hF, ← hP2, ← hP0]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left hratio hCo0
    have h4 := abs_add_le (partialComponent (b n) p (-m - J - 1) (τ y) -
      partialComponent (b n) p (-m - J - 1) z +
      ∑ i ∈ Finset.Ioc (-m - J - 1) (-m + J), layerComponent i p (b n i) (τ y) -
      ∑ i ∈ Finset.Ioc (-m - J - 1) (-m - 1), layerComponent i p (b n i) z) (fine (τ y))
    have h5 := abs_sub (partialComponent (b n) p (-m - J - 1) (τ y) -
      partialComponent (b n) p (-m - J - 1) z +
      ∑ i ∈ Finset.Ioc (-m - J - 1) (-m + J), layerComponent i p (b n i) (τ y))
      (∑ i ∈ Finset.Ioc (-m - J - 1) (-m - 1), layerComponent i p (b n i) z)
    have h6 := abs_add_le (partialComponent (b n) p (-m - J - 1) (τ y) -
      partialComponent (b n) p (-m - J - 1) z)
      (∑ i ∈ Finset.Ioc (-m - J - 1) (-m + J), layerComponent i p (b n i) (τ y))
    have h7 : Co * (R * 2 ^ m / scale (-m - J - 1)) ≤ Co * (R * (2 : ℝ) ^ (-(J : ℤ))) := h3
    simp only [A]
    linarith
  have hcontF : Continuous fun y => |inner ℝ (gradientField hk (b n) (τ y))
      (horizontalEquiv k p) - partialComponent (b n) p (-m - 1) z| :=
    (((gradientField hk (b n)).continuous.comp τ.continuous).inner continuous_const |>.sub
      continuous_const).abs
  have hcontfine : Continuous fun y => |fine (τ y)| :=
    ((continuous_finsetSum _ fun i _ => continuous_layerComponent hk i p (b n i)).comp
      τ.continuous).abs
  have hBc := isCompact_closedBall (1 : Heis k) R
  have hint1 : IntegrableOn (fun y => |inner ℝ (gradientField hk (b n) (τ y))
      (horizontalEquiv k p) - partialComponent (b n) p (-m - 1) z|)
      (closedBall (1 : Heis k) R) volume := hcontF.continuousOn.integrableOn_compact hBc
  have hint3 : IntegrableOn (fun y => |fine (τ y)|) (closedBall (1 : Heis k) R) volume :=
    hcontfine.continuousOn.integrableOn_compact hBc
  have hint2 : IntegrableOn (fun y => A + |fine (τ y)|) (closedBall (1 : Heis k) R) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).add hint3
  have hI := setIntegral_mono_on hint1 hint2 measurableSet_closedBall hpt
  rw [integral_add (integrableOn_const measure_closedBall_lt_top.ne) hint3, setIntegral_const,
    smul_eq_mul] at hI
  have hfine := hCf (b n) (hb n) z m J R hR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
  have hA1 : V * (Co * (R * (2 : ℝ) ^ (-(J : ℤ)))) + Cf * R ^ (k + 1) * (2 : ℝ) ^ (-(J : ℤ)) =
      K * (2 : ℝ) ^ (-(J : ℤ)) := by
    simp only [K]
    ring
  have hA2 : V * (2 * ((2 * J + 1) * δ)) < θ / 2 := by
    have e : V * (2 * ((2 * J + 1) * δ)) = θ / 2 * (V / (V + 1)) := by
      simp only [δ]
      field_simp
      ring
    rw [e]
    have : V / (V + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hVA : V * A = V * (Co * (R * (2 : ℝ) ^ (-(J : ℤ)))) + V * (2 * ((2 * J + 1) * δ)) := by
    simp only [A]
    ring
  change ∫ y in closedBall (1 : Heis k) R, |inner ℝ (gradientField hk (b n) (τ y))
      (horizontalEquiv k p) - partialComponent (b n) p (-m - 1) z| < θ
  linarith

end

end B0197
