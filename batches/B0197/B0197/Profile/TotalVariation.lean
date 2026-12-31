module

public import B0197.Profile.CutOff

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem heisDist_one_affine (hk : 0 < k) {c : ℝ} (hc : 0 < c) (g z : Heis k) :
    heisDist 1 (dilation c (g * z)) = c * heisDist g⁻¹ z := by
  rw [heisDist_one_dilation_eq hk hc, ← heisDist_mul_left g g⁻¹ z, mul_inv_cancel]

theorem heisDist_le_of_affine_le (hk : 0 < k) {a : ℤ} {g z : Heis k} {R : ℝ}
    (h : heisDist 1 (dilation ((2 : ℝ) ^ a) (g * z)) ≤ R) :
    heisDist g⁻¹ z ≤ (2 : ℝ) ^ (-a) * R := by
  rw [heisDist_one_affine hk (zpow_pos two_pos a)] at h
  have h1 : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  calc heisDist g⁻¹ z = (2 : ℝ) ^ (-a) * ((2 : ℝ) ^ a * heisDist g⁻¹ z) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ (2 : ℝ) ^ (-a) * R := mul_le_mul_of_nonneg_left h (zpow_pos two_pos _).le

theorem eventually_far_of_tendsto_center (hk : 0 < k) [Fact (0 < k)] {R δ : ℝ} (hδ : 0 < δ)
    {a : ℕ → ℤ} {q : ℕ → Heis k} {y : Heis k} (ha : Tendsto a atTop atTop)
    (hq : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, ∀ z, δ < heisDist z y →
      R < heisDist 1 (dilation ((2 : ℝ) ^ (a n)) (q n * z)) := by
  have h1 : Tendsto (fun n => (2 : ℝ) ^ (-a n) * R) atTop (𝓝 0) := by
    have h := (tendsto_two_zpow_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp ha)).mul_const R
    rwa [zero_mul] at h
  have h2 := (tendsto_iff_dist_tendsto_zero.1 hq)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hδ)),
    h2.eventually (gt_mem_nhds (half_pos hδ))] with n hn1 hn2 z hz
  by_contra hc
  have h3 := heisDist_le_of_affine_le hk (not_lt.1 hc)
  have h4 := heisDist_triangle hk z (q n)⁻¹ y
  rw [dist_eq_heisDist] at hn2
  rw [heisDist_comm z (q n)⁻¹] at h4
  linarith

theorem eventually_far_of_bounded (hk : 0 < k) {R K : ℝ} (hR : 0 ≤ R) {a : ℕ → ℤ}
    {q : ℕ → Heis k} (hK : ∀ᶠ n in atTop, (2 : ℝ) ^ (-a n) ≤ K)
    (hq : Tendsto (fun n => heisDist 1 (q n)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ z, heisDist 1 z ≤ R →
      R < heisDist 1 (dilation ((2 : ℝ) ^ (a n)) (q n * z)) := by
  filter_upwards [hK, hq.eventually (eventually_gt_atTop (R + K * R))] with n hn1 hn2 z hz
  by_contra hc
  have h3 := heisDist_le_of_affine_le hk (not_lt.1 hc)
  have h4 := heisDist_triangle hk 1 z (q n)⁻¹
  rw [heisDist_one_inv, heisDist_comm z (q n)⁻¹] at h4
  have h5 : (2 : ℝ) ^ (-a n) * R ≤ K * R := mul_le_mul_of_nonneg_right hn1 hR
  linarith

open scoped Classical in
def limitPoint (c c' : ℕ → Heis k × ℤ) : Heis k :=
  if h : ∃ y, Tendsto (fun n => (relativeCenter c c' n)⁻¹) atTop (𝓝 y) then h.choose else 1

theorem tendsto_limitPoint {c c' : ℕ → Heis k × ℤ}
    (h : ∃ y, Tendsto (fun n => (relativeCenter c c' n)⁻¹) atTop (𝓝 y)) :
    Tendsto (fun n => (relativeCenter c c' n)⁻¹) atTop (𝓝 (limitPoint c c')) := by
  rw [limitPoint, dite_eq_left h]
  exact h.choose_spec

def CenterDichotomy (c c' : ℕ → Heis k × ℤ) : Prop :=
  (∃ y, Tendsto (fun n => (relativeCenter c c' n)⁻¹) atTop (𝓝 y)) ∨
    Tendsto (fun n => heisDist 1 (relativeCenter c c' n)) atTop atTop

theorem CenterDichotomy.comp {c c' : ℕ → Heis k × ℤ} (h : CenterDichotomy c c') {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : CenterDichotomy (c ∘ φ) (c' ∘ φ) := by
  rcases h with ⟨y, hy⟩ | h
  · exact Or.inl ⟨y, hy.comp hφ.tendsto_atTop⟩
  · exact Or.inr (h.comp hφ.tendsto_atTop)

theorem exists_subseq_centerDichotomy [Fact (0 < k)] (c c' : ℕ → Heis k × ℤ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CenterDichotomy (c ∘ ψ) (c' ∘ ψ) := by
  by_cases hb : ∃ R, ∃ᶠ n in atTop, heisDist 1 (relativeCenter c c' n)⁻¹ ≤ R
  · obtain ⟨R, hR⟩ := hb
    obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hR
    have hmem : ∀ n, (relativeCenter c c' (φ n))⁻¹ ∈ closedBall (1 : Heis k) R := fun n => by
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
      exact hφR n
    obtain ⟨y, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (1 : Heis k) R).tendsto_subseq hmem
    exact ⟨fun n => φ (ψ n), hφ.comp hψ, Or.inl ⟨y, hlim⟩⟩
  · simp only [not_exists, not_frequently, not_le] at hb
    refine ⟨fun n => n, strictMono_id,
      Or.inr (Filter.tendsto_atTop.2 fun R => (hb R).mono fun n h => ?_)⟩
    rw [heisDist_one_inv] at h
    exact h.le

theorem finset_sum_apply_fields {ι : Type*} (s : Finset ι) (f : ι → HorizontalFields k)
    (x : Heis k) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem norm_sum_le_one_of_pairwise {P : ℕ} {E : Type*} [NormedAddCommGroup E] (v : Fin P → E)
    (h1 : ∀ p, ‖v p‖ ≤ 1) (hd : ∀ p q, p ≠ q → v p = 0 ∨ v q = 0) : ‖∑ p, v p‖ ≤ 1 := by
  by_cases h : ∃ p, v p ≠ 0
  · obtain ⟨p, hp⟩ := h
    rw [Finset.sum_eq_single p (fun q _ hqp => (hd p q (Ne.symm hqp)).resolve_left hp)
      (fun hp' => absurd (Finset.mem_univ p) hp')]
    exact h1 p
  · simp only [not_exists, not_not] at h
    rw [Finset.sum_eq_zero fun p _ => h p, norm_zero]
    exact zero_le_one

theorem coordinateMap_eq_dilation (c c' : ℕ → Heis k × ℤ) (n : ℕ) (y : Heis k) :
    coordinateMap (c' n).1 (c' n).2 y = dilation ((2 : ℝ) ^ (scaleGap c c' n))
      (relativeCenter c c' n * coordinateMap (c n).1 (c n).2 y) := by
  rw [coordinateMap_eq_affine (c n).1 (c' n).1 (c n).2 (c' n).2 y, affineHomeomorph_apply]
  rfl

theorem sum_norm_le_add_of_centerDichotomy (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M) {P : ℕ}
    (hP : 0 < P) (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k))
    (hL : ∀ p, IsProfile Λ (c p) (L p)) (hat : ∀ p y, variationMeasure (L p) {y} = 0)
    (horth : ∀ p q, p ≠ q → IsOrthogonal (c p) (c q)) (hgood : ∀ p q, CenterDichotomy (c p) (c q))
    {η : ℝ} (hη : 0 < η) : ∑ p, ‖L p‖ ≤ M + 3 * P * η := by
  choose G R hR0 hG1 hGc hGR hGL using fun p => exists_compact_norming (L p) hη
  set R' := ∑ p, R p
  have hRR : ∀ p, R p ≤ R' := fun p =>
    Finset.single_le_sum (f := R) (fun p _ => hR0 p) (Finset.mem_univ p)
  have hR'0 : 0 ≤ R' := Finset.sum_nonneg fun p _ => hR0 p
  have hGR' : ∀ p z, R' < heisDist 1 z → G p z = 0 := fun p z hz =>
    hGR p z (lt_of_le_of_lt (hRR p) hz)
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p q, variationMeasure (L p)
      (closedBall (limitPoint (c p) (c q)) (1 / ((N : ℝ) + 1))) < ENNReal.ofReal (η / P) := by
    have h : ∀ i : Fin P × Fin P, ∀ᶠ m : ℕ in atTop, variationMeasure (L i.1)
        (closedBall (limitPoint (c i.1) (c i.2)) (1 / ((m : ℝ) + 1))) <
          ENNReal.ofReal (η / P) := by
      intro i
      have h1 := tendsto_measure_closedBall_singleton (variationMeasure (L i.1))
        (limitPoint (c i.1) (c i.2))
      rw [hat] at h1
      exact h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
    obtain ⟨N, hN⟩ := (eventually_all.2 h).exists
    exact ⟨N, fun p q => hN (p, q)⟩
  set δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hne : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  obtain ⟨θ, hθ_apply, hθc⟩ : ∃ θ : Fin P → Heis k → ℝ, (∀ p z, θ p z =
      clampUnit (2 * infDist z (Set.range fun q => limitPoint (c p) (c q)) / δ - 1)) ∧
      ∀ p, Continuous (θ p) :=
    ⟨fun p z => clampUnit (2 * infDist z (Set.range fun q => limitPoint (c p) (c q)) / δ - 1),
      fun _ _ => rfl, fun p => continuous_clampUnit.comp
        ((((continuous_infDist_pt _).const_mul 2).div_const δ).sub continuous_const)⟩
  have hθ01 : ∀ p z, |θ p z| ≤ 1 := fun p z => by
    rw [hθ_apply]
    exact abs_clampUnit_le _
  obtain ⟨Gt, hGt_apply⟩ : ∃ Gt : Fin P → HorizontalFields k, ∀ p z, Gt p z = θ p z • G p z :=
    ⟨fun p => scaleField (θ p) (hθc p) (hθ01 p) (G p), fun _ _ => rfl⟩
  have hGt1 : ∀ p, ‖Gt p‖ ≤ 1 := fun p => norm_zeroAtInfty_le zero_le_one fun z => by
    rw [hGt_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ01 p z)).trans
      ((norm_zeroAtInfty_apply_le _ _).trans (hG1 p))
  have hGt : ∀ p z, Gt p z ≠ 0 →
      heisDist 1 z ≤ R' ∧ ∀ q, δ / 2 < heisDist z (limitPoint (c p) (c q)) := by
    intro p z hz
    have hθ : θ p z ≠ 0 := fun h => hz (by rw [hGt_apply, h, zero_smul])
    have hG : G p z ≠ 0 := fun h => hz (by rw [hGt_apply, h, smul_zero])
    refine ⟨not_lt.1 fun h => hG (hGR' p z h), fun q => ?_⟩
    have h1 : δ / 2 < infDist z (Set.range fun q => limitPoint (c p) (c q)) := by
      by_contra h2
      apply hθ
      rw [hθ_apply]
      apply clampUnit_eq_zero
      rw [not_lt] at h2
      have : 2 * infDist z (Set.range fun q => limitPoint (c p) (c q)) / δ ≤ 1 := by
        rw [div_le_one hδ]
        linarith
      linarith
    exact h1.trans_le ((infDist_le_dist_of_mem (show limitPoint (c p) (c q) ∈
      Set.range fun q => limitPoint (c p) (c q) from ⟨q, rfl⟩)).trans_eq (dist_eq_heisDist _ _))
  have hloss : ∀ p, L p (G p) - L p (Gt p) ≤ η := by
    intro p
    set ν := variationMeasure (L p)
    have hc : HasCompactSupport ⇑(G p - Gt p) := by
      refine HasCompactSupport.intro (isCompact_closedBall (1 : Heis k) R') fun z hz => ?_
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hz
      rw [sub_apply, hGt_apply, hGR' p z hz, smul_zero, sub_zero]
    have hpt : ∀ z, ‖(G p - Gt p) z‖ ≤
        ∑ q, (closedBall (limitPoint (c p) (c q)) δ).indicator (1 : Heis k → ℝ) z := by
      intro z
      rw [sub_apply, hGt_apply, show G p z - θ p z • G p z = (1 - θ p z) • G p z by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 (le_of_abs_le (hθ01 p z)))]
      have hGz : ‖G p z‖ ≤ 1 := (norm_zeroAtInfty_apply_le _ z).trans (hG1 p)
      rw [hθ_apply]
      by_cases h1 : clampUnit (2 * infDist z (Set.range fun q => limitPoint (c p) (c q)) / δ - 1)
        = 1
      · rw [h1, sub_self, zero_mul]
        exact Finset.sum_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · have h2 : infDist z (Set.range fun q => limitPoint (c p) (c q)) < δ := by
          by_contra h3
          rw [not_lt] at h3
          refine h1 (clampUnit_eq_one ?_)
          rw [le_sub_iff_add_le, le_div_iff₀ hδ]
          linarith
        obtain ⟨y, ⟨q, rfl⟩, hy⟩ := (infDist_lt_iff (Set.range_nonempty _)).1 h2
        have h4 : (closedBall (limitPoint (c p) (c q)) δ).indicator (1 : Heis k → ℝ) z = 1 :=
          Set.indicator_of_mem (mem_closedBall.2 hy.le) _
        calc (1 - clampUnit (2 * infDist z (Set.range fun q => limitPoint (c p) (c q)) / δ - 1)) *
            ‖G p z‖ ≤ 1 * 1 :=
              mul_le_mul (sub_le_self _ (clampUnit_nonneg _)) hGz (norm_nonneg _) zero_le_one
          _ = (closedBall (limitPoint (c p) (c q)) δ).indicator (1 : Heis k → ℝ) z := by
              rw [h4, one_mul]
          _ ≤ ∑ q', (closedBall (limitPoint (c p) (c q')) δ).indicator (1 : Heis k → ℝ) z :=
              Finset.single_le_sum (f := fun q' =>
                (closedBall (limitPoint (c p) (c q')) δ).indicator (1 : Heis k → ℝ) z)
                (fun q' _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ q)
    have hint : ∀ q, Integrable ((closedBall (limitPoint (c p) (c q)) δ).indicator
        (1 : Heis k → ℝ)) ν := fun q =>
      (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
    have h1 := abs_apply_le_integral_norm (L p) hc
    have h2 : ∫ z, ‖(G p - Gt p) z‖ ∂ν ≤ ∑ q, ν.real (closedBall (limitPoint (c p) (c q)) δ) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
        (integrable_finsetSum _ fun q _ => hint q) (ae_of_all _ hpt)).trans (le_of_eq ?_)
      rw [integral_finsetSum _ fun q _ => hint q]
      exact Finset.sum_congr rfl fun q _ => integral_indicator_one measurableSet_closedBall
    have h3 : ∑ q, ν.real (closedBall (limitPoint (c p) (c q)) δ) ≤ ∑ _q : Fin P, η / P := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [measureReal_def]
      exact (ENNReal.toReal_lt_of_lt_ofReal (hN p q)).le
    have h4 : ∑ _q : Fin P, η / P = η := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← map_sub]
    linarith [le_abs_self (L p (G p - Gt p))]
  have hord : ∀ p q, (Tendsto (scaleGap (c p) (c q)) atTop atTop ∨
      ((∃ a₀, ∀ n, scaleGap (c p) (c q) n = a₀) ∧
        Tendsto (fun n => heisDist 1 (relativeCenter (c p) (c q) n)) atTop atTop)) →
      ∀ᶠ n in atTop, ∀ y, Gt p (coordinateMap (c p n).1 (c p n).2 y) ≠ 0 →
        Gt q (coordinateMap (c q n).1 (c q n).2 y) = 0 := by
    intro p q hcase
    have hfar : ∀ᶠ n in atTop, ∀ z, heisDist 1 z ≤ R' →
        (∀ q', δ / 2 < heisDist z (limitPoint (c p) (c q'))) →
        R' < heisDist 1 (dilation ((2 : ℝ) ^ (scaleGap (c p) (c q) n))
          (relativeCenter (c p) (c q) n * z)) := by
      rcases hcase with ha | ⟨⟨a₀, ha₀⟩, hD⟩
      · rcases hgood p q with hy | hD
        · filter_upwards [eventually_far_of_tendsto_center hk (R := R') (half_pos hδ) ha
            (tendsto_limitPoint hy)] with n hn z _ hz
          exact hn z (hz q)
        · have hK : ∀ᶠ n in atTop, (2 : ℝ) ^ (-scaleGap (c p) (c q) n) ≤ 1 :=
            (tendsto_two_zpow_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp ha)).eventually
              (eventually_le_nhds zero_lt_one)
          filter_upwards [eventually_far_of_bounded hk hR'0 hK hD] with n hn z hz _
          exact hn z hz
      · have hK : ∀ᶠ n in atTop, (2 : ℝ) ^ (-scaleGap (c p) (c q) n) ≤ (2 : ℝ) ^ (-a₀) :=
          Eventually.of_forall fun n => by rw [ha₀]
        filter_upwards [eventually_far_of_bounded hk hR'0 hK hD] with n hn z hz _
        exact hn z hz
    filter_upwards [hfar] with n hn y hy
    obtain ⟨h1, h2⟩ := hGt p _ hy
    have h3 := hn _ h1 h2
    rw [← coordinateMap_eq_dilation] at h3
    rw [hGt_apply, hGR' q _ h3, smul_zero]
  have hdisj : ∀ᶠ n in atTop, ∀ p q, p ≠ q → ∀ y,
      Gt p (coordinateMap (c p n).1 (c p n).2 y) = 0 ∨
        Gt q (coordinateMap (c q n).1 (c q n).2 y) = 0 := by
    have h : ∀ i : Fin P × Fin P, ∀ᶠ n in atTop, i.1 ≠ i.2 → ∀ y,
        Gt i.1 (coordinateMap (c i.1 n).1 (c i.1 n).2 y) = 0 ∨
          Gt i.2 (coordinateMap (c i.2 n).1 (c i.2 n).2 y) = 0 := by
      rintro ⟨p, q⟩
      by_cases hpq : p = q
      · exact Eventually.of_forall fun n h => absurd hpq h
      rcases horth p q hpq with ha | ha | hc
      · have hqp : Tendsto (scaleGap (c q) (c p)) atTop atTop :=
          (tendsto_neg_atBot_atTop.comp ha).congr fun n => by
            simp only [Function.comp, scaleGap]
            ring
        filter_upwards [hord q p (Or.inl hqp)] with n hn _ y
        by_cases h : Gt q (coordinateMap (c q n).1 (c q n).2 y) = 0
        · exact Or.inr h
        · exact Or.inl (hn y h)
      · filter_upwards [hord p q (Or.inl ha)] with n hn _ y
        by_cases h : Gt p (coordinateMap (c p n).1 (c p n).2 y) = 0
        · exact Or.inl h
        · exact Or.inr (hn y h)
      · filter_upwards [hord p q (Or.inr hc)] with n hn _ y
        by_cases h : Gt p (coordinateMap (c p n).1 (c p n).2 y) = 0
        · exact Or.inl h
        · exact Or.inr (hn y h)
    filter_upwards [eventually_all.2 h] with n hn p q hpq y
    exact hn (p, q) hpq y
  have hH : ∀ᶠ n in atTop,
      ‖∑ p, pullback (coordinateMap (c p n).1 (c p n).2) (Gt p)‖ ≤ 1 := by
    filter_upwards [hdisj] with n hn
    refine norm_zeroAtInfty_le zero_le_one fun y => ?_
    rw [finset_sum_apply_fields]
    show ‖∑ p, Gt p (coordinateMap (c p n).1 (c p n).2 y)‖ ≤ 1
    exact norm_sum_le_one_of_pairwise _ (fun p => (norm_zeroAtInfty_apply_le _ _).trans (hGt1 p))
      (fun p q hpq => hn p q hpq y)
  have hlim : Tendsto (fun n => Λ n (∑ p, pullback (coordinateMap (c p n).1 (c p n).2) (Gt p)))
      atTop (𝓝 (∑ p, L p (Gt p))) := by
    refine (tendsto_finsetSum (Finset.univ : Finset (Fin P)) fun p _ => hL p (Gt p)).congr
      fun n => ?_
    rw [map_sum]
    rfl
  have hle : ∑ p, L p (Gt p) ≤ M := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hH] with n hn
    exact (le_abs_self _).trans (((Λ n).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hM n)))
  calc ∑ p, ‖L p‖ ≤ ∑ p, (L p (Gt p) + 2 * η) :=
        Finset.sum_le_sum fun p _ => by linarith [hGL p, hloss p]
    _ = ∑ p, L p (Gt p) + 2 * P * η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ M + 3 * P * η := by nlinarith

theorem sum_norm_le_of_orthogonal (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M) {P : ℕ}
    (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k))
    (hL : ∀ p, IsProfile Λ (c p) (L p)) (hat : ∀ p y, variationMeasure (L p) {y} = 0)
    (horth : ∀ p q, p ≠ q → IsOrthogonal (c p) (c q)) : ∑ p, ‖L p‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg (Λ 0)).trans (hM 0)
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simpa using hM0
  obtain ⟨φ, hφ, hgood⟩ := exists_subseq_forall_mem (Finset.univ : Finset (Fin P × Fin P))
    (fun i φ => CenterDichotomy (c i.1 ∘ φ) (c i.2 ∘ φ))
    (fun i φ hφ => by
      obtain ⟨ψ, hψ, h⟩ := exists_subseq_centerDichotomy (c i.1 ∘ φ) (c i.2 ∘ φ)
      exact ⟨ψ, hψ, h⟩)
    (fun i φ ψ hψ h => h.comp hψ)
  have key : ∀ η > 0, ∑ p, ‖L p‖ ≤ M + 3 * P * η := fun η hη =>
    sum_norm_le_add_of_centerDichotomy hk (fun n => hM (φ n)) hP (fun p => c p ∘ φ) L
      (fun p => (hL p).comp hφ) hat (fun p q hpq => (horth p q hpq).comp hφ)
      (fun p q => hgood (p, q) (Finset.mem_univ _)) hη
  by_contra hcon
  rw [not_le] at hcon
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have h := key ((∑ p, ‖L p‖ - M) / (6 * P)) (by apply div_pos <;> linarith)
  have h2 : 3 * (P : ℝ) * ((∑ p, ‖L p‖ - M) / (6 * P)) = (∑ p, ‖L p‖ - M) / 2 := by
    field_simp
    ring
  linarith

end

end B0197
