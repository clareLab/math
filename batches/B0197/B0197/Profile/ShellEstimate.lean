module

public import B0197.Profile.ShellDiffuse

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ} [Fact (0 < k)]

theorem integrable_prod_mul_comparisonKernel (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (m : Measure (Heis k))
    [IsFiniteMeasure m] {σ : Heis k → HorizontalSpace k} (hσm : StronglyMeasurable σ)
    (hσ1 : ∀ y, ‖σ y‖ ≤ 1) (J : Finset ℤ) {κ : Heis k × Heis k → ℝ} (hκ : Continuous κ)
    {B : ℝ} (hB : ∀ p, |κ p| ≤ B) :
    Integrable (fun p : Heis k × Heis k =>
      κ p * comparisonKernel hk J p.2 p.1 (σ p.2) (σ p.1)) (m.prod m) :=
  integrable_mul_comparisonKernel hk J measurable_snd measurable_fst
    (hσm.comp_measurable measurable_snd) (hσm.comp_measurable measurable_fst)
    hκ.stronglyMeasurable hC0 hB hC (fun _ => hσ1 _) (fun _ => hσ1 _)

theorem integrable_section_mul_comparisonKernel (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (m : Measure (Heis k))
    [IsFiniteMeasure m] {σ : Heis k → HorizontalSpace k} (hσm : StronglyMeasurable σ)
    (hσ1 : ∀ y, ‖σ y‖ ≤ 1) (J : Finset ℤ) (x : Heis k) {κ : Heis k → ℝ} (hκ : Continuous κ)
    {B : ℝ} (hB : ∀ y, |κ y| ≤ B) :
    Integrable (fun y => κ y * comparisonKernel hk J y x (σ y) (σ x)) m :=
  integrable_mul_comparisonKernel hk J measurable_id measurable_const hσm
    stronglyMeasurable_const hκ.stronglyMeasurable hC0 hB hC hσ1 (fun _ => hσ1 x)

theorem abs_mul_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg ha0 hb0)]
  nlinarith

theorem exists_dyadic_small {X t : ℝ} (hX : 0 ≤ X) (ht : 0 < t) :
    ∃ a : ℤ, (2 : ℝ) ^ (a + 1) * X ≤ t := by
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show 0 < t / (X + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨-(p : ℤ) - 1, ?_⟩
  rw [show -(p : ℤ) - 1 + 1 = -(p : ℤ) by ring, zpow_neg, zpow_natCast, ← inv_pow,
    ← one_div]
  calc (1 / 2 : ℝ) ^ p * X ≤ t / (X + 1) * X := mul_le_mul_of_nonneg_right hp.le hX
    _ ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

theorem exists_dyadic_large (J : Finset ℤ) (a : ℤ) :
    ∃ N : ℕ, ∀ j ∈ J, scale j ≤ 4 * (2 : ℝ) ^ (a + (N : ℤ)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ j ∈ J, scale j) / (4 * (2 : ℝ) ^ a))
    (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N, fun j hj => ?_⟩
  have h1 : scale j ≤ ∑ j ∈ J, scale j :=
    Finset.single_le_sum (fun i _ => (scale_pos i).le) hj
  have hp : (0 : ℝ) < 4 * 2 ^ a := by positivity
  rw [div_lt_iff₀ hp] at hN
  rw [zpow_add₀ two_ne_zero, zpow_natCast]
  nlinarith

theorem exists_shell_estimate (hk : 0 < k) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (M α : ℝ), (∀ n, ‖Λ n‖ ≤ M) → 0 ≤ α →
      ProfileBound Λ α → ∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ J : Finset ℤ,
        |auxiliaryEnergy hk J (Λ n) - layerEnergy hk J (Λ n)| ≤
          C₁ * M ^ 2 * α / ε + C₂ * M * ε + δ := by
  obtain ⟨CE, hCE0, hCE⟩ := exists_comparison_bound hk
  obtain ⟨Cs, hCs0, hCs⟩ := exists_comparison_shell_bound hk
  obtain ⟨Cd, hCd0, hCd⟩ := exists_comparisonKernel_le_dist hk
  obtain ⟨N₀, hN₀⟩ := exists_covering_number hk
  refine ⟨20 * CE, (1 + 6 * N₀) * CE, by positivity, by positivity,
    fun Λ M α hM hα0 hα ε hε δ hδ => ?_⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (Λ 0)) (hM 0)
  set δ' := δ * ε / (20 * (M ^ 2 + 1)) with hδ'def
  have hδ' : 0 < δ' := by positivity
  have hev := exists_eventually_abs_apply_le hk hM hα hCE0
    (K := (2 + 32 * M / ε) * CE + Cs) (by positivity) hδ'
  filter_upwards [hev] with n hn
  intro J
  obtain ⟨σ, hσm, hσ1, hrep⟩ := exists_representation (Λ n)
  set m := variationMeasure (Λ n) with hmdef
  have hm : m.real Set.univ ≤ M := (variationMeasure_real_univ_le (Λ n)).trans (hM n)
  have hm0 : 0 ≤ m.real Set.univ := measureReal_nonneg
  set SJ := ∑ j ∈ J, (scale j)⁻¹ with hSJdef
  have hSJ : 0 ≤ SJ := Finset.sum_nonneg fun j _ => (inv_pos.2 (scale_pos j)).le
  refine le_of_forall_pos_le_add fun t ht => ?_
  obtain ⟨a, ha⟩ := exists_dyadic_small (show 0 ≤ Cd * SJ * M ^ 2 by positivity) ht
  obtain ⟨N, hJ⟩ := exists_dyadic_large J a
  set r : ℕ → ℝ := fun i => (2 : ℝ) ^ (a + (i : ℤ)) with hrdef
  have hr : ∀ i, 0 < r i := fun i => zpow_pos two_pos _
  set γ : ℕ → Heis k → ℝ := fun i => concentration m ε (r i) with hγdef
  have hγc : ∀ i, Continuous (γ i) := fun i => continuous_concentration m hε (hr i)
  have hγ0 : ∀ i y, 0 ≤ γ i y := fun i y => concentration_nonneg m ε (r i) y
  have hγ1 : ∀ i y, γ i y ≤ 1 := fun i y => concentration_le_one m ε (r i) y
  set w : ℕ → Heis k → Heis k → ℝ := fun i x y => shellWeight (r i) (heisDist x y) with hwdef
  have hwc : ∀ i, Continuous fun p : Heis k × Heis k => w i p.1 p.2 := fun i =>
    (continuous_shellWeight _).comp (continuous_fst.dist continuous_snd)
  have hwc' : ∀ i x, Continuous fun y => w i x y := fun i x =>
    (continuous_shellWeight _).comp (continuous_const.dist continuous_id)
  have hw0 : ∀ i x y, 0 ≤ w i x y := fun i x y =>
    shellWeight_nonneg (hr i) (heisDist_nonneg x y)
  have hw1 : ∀ i x y, w i x y ≤ 1 := fun i x y => shellWeight_le_one _ _
  set f : Heis k → Heis k → ℝ := fun x y => comparisonKernel hk J y x (σ y) (σ x) with hfdef
  have hsec : ∀ x (κ : Heis k → ℝ), Continuous κ → (∀ y, |κ y| ≤ 1) →
      Integrable (fun y => κ y * f x y) m := fun x κ hκ hb =>
    integrable_section_mul_comparisonKernel hk hCE0 hCE m hσm hσ1 J x hκ hb
  have hprod : ∀ κ : Heis k × Heis k → ℝ, Continuous κ → (∀ p, |κ p| ≤ 1) →
      Integrable (fun p : Heis k × Heis k => κ p * f p.1 p.2) (m.prod m) := fun κ hκ hb =>
    integrable_prod_mul_comparisonKernel hk hCE0 hCE m hσm hσ1 J hκ hb
  have hγ' : ∀ i y, 0 ≤ 1 - γ i y ∧ 1 - γ i y ≤ 1 := fun i y =>
    ⟨by linarith [hγ1 i y], by linarith [hγ0 i y]⟩
  set P1 : Heis k → ℝ := fun x => ∑ i ∈ Finset.range N,
    ∫ y, (w i x y * γ i y) * f x y ∂m with hP1def
  set P2 : Heis k → ℝ := fun x => ∑ i ∈ Finset.range N,
    ∫ y, (w i x y * γ i x * (1 - γ i y)) * f x y ∂m with hP2def
  set P3 : Heis k → ℝ := fun x => ∑ i ∈ Finset.range N,
    (1 - γ i x) * ∫ y, (w i x y * (1 - γ i y)) * f x y ∂m with hP3def
  set P4 : Heis k → ℝ := fun x =>
    ∫ y, (1 - ∑ i ∈ Finset.range N, w i x y) * f x y ∂m with hP4def
  have hsplit : ∀ x, ∫ y, f x y ∂m = P1 x + P2 x + P3 x + P4 x := fun x => by
    have hA : ∀ i, Integrable (fun y => (w i x y * γ i y) * f x y) m := fun i =>
      hsec x _ ((hwc' i x).mul (hγc i)) fun y =>
        abs_mul_le_one (hw0 i x y) (hw1 i x y) (hγ0 i y) (hγ1 i y)
    have hB : ∀ i, Integrable (fun y => (w i x y * γ i x * (1 - γ i y)) * f x y) m := fun i =>
      hsec x _ (((hwc' i x).mul continuous_const).mul (continuous_const.sub (hγc i))) fun y =>
        abs_mul_le_one (mul_nonneg (hw0 i x y) (hγ0 i x))
          (by nlinarith [hw0 i x y, hw1 i x y, hγ0 i x, hγ1 i x]) (hγ' i y).1 (hγ' i y).2
    have hC : ∀ i, Integrable (fun y => (w i x y * (1 - γ i y)) * f x y) m := fun i =>
      hsec x _ ((hwc' i x).mul (continuous_const.sub (hγc i))) fun y =>
        abs_mul_le_one (hw0 i x y) (hw1 i x y) (hγ' i y).1 (hγ' i y).2
    have hD : Integrable (fun y => (1 - ∑ i ∈ Finset.range N, w i x y) * f x y) m := by
      refine hsec x _ (continuous_const.sub (continuous_finsetSum _ fun i _ => hwc' i x))
        fun y => ?_
      have h1 : ∑ i ∈ Finset.range N, w i x y ≤ 1 := sum_shellWeight_le_one a N _
      have h0 : 0 ≤ ∑ i ∈ Finset.range N, w i x y := Finset.sum_nonneg fun i _ => hw0 i x y
      rw [abs_le]
      constructor <;> linarith
    have hpt : ∀ y, f x y = ∑ i ∈ Finset.range N, ((w i x y * γ i y) * f x y +
        (w i x y * γ i x * (1 - γ i y)) * f x y +
          (1 - γ i x) * ((w i x y * (1 - γ i y)) * f x y)) +
        (1 - ∑ i ∈ Finset.range N, w i x y) * f x y := fun y => by
      have h : ∑ i ∈ Finset.range N, ((w i x y * γ i y) * f x y +
          (w i x y * γ i x * (1 - γ i y)) * f x y +
            (1 - γ i x) * ((w i x y * (1 - γ i y)) * f x y)) =
          (∑ i ∈ Finset.range N, w i x y) * f x y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h]
      ring
    have hterm : ∀ i, ∫ y, ((w i x y * γ i y) * f x y +
        (w i x y * γ i x * (1 - γ i y)) * f x y +
          (1 - γ i x) * ((w i x y * (1 - γ i y)) * f x y)) ∂m =
        ∫ y, (w i x y * γ i y) * f x y ∂m +
          ∫ y, (w i x y * γ i x * (1 - γ i y)) * f x y ∂m +
            (1 - γ i x) * ∫ y, (w i x y * (1 - γ i y)) * f x y ∂m := fun i => by
      rw [integral_add (f := fun y => (w i x y * γ i y) * f x y +
          (w i x y * γ i x * (1 - γ i y)) * f x y)
        (g := fun y => (1 - γ i x) * ((w i x y * (1 - γ i y)) * f x y))
        ((hA i).add (hB i)) ((hC i).const_mul _), integral_add (hA i) (hB i),
        integral_const_mul]
    have hint : ∀ i ∈ Finset.range N, Integrable (fun y => (w i x y * γ i y) * f x y +
        (w i x y * γ i x * (1 - γ i y)) * f x y +
          (1 - γ i x) * ((w i x y * (1 - γ i y)) * f x y)) m := fun i _ =>
      ((hA i).add (hB i)).add ((hC i).const_mul _)
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add (integrable_finsetSum _ hint) hD,
      integral_finsetSum _ hint, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hFi : Integrable (fun x => ∫ y, f x y ∂m) m := by
    have h := (hprod (fun _ => 1) continuous_const fun _ => by norm_num).integral_prod_left
    simpa only [one_mul] using h
  have hκ2 : ∀ i, Continuous fun p : Heis k × Heis k => w i p.1 p.2 * γ i p.1 * (1 - γ i p.2) :=
    fun i => ((hwc i).mul ((hγc i).comp continuous_fst)).mul
      (continuous_const.sub ((hγc i).comp continuous_snd))
  have hκ2b : ∀ i (p : Heis k × Heis k), |w i p.1 p.2 * γ i p.1 * (1 - γ i p.2)| ≤ 1 :=
    fun i p => abs_mul_le_one (mul_nonneg (hw0 i p.1 p.2) (hγ0 i p.1))
      (by nlinarith [hw0 i p.1 p.2, hw1 i p.1 p.2, hγ0 i p.1, hγ1 i p.1]) (hγ' i p.2).1
        (hγ' i p.2).2
  have hκ3 : ∀ i, Continuous fun p : Heis k × Heis k => w i p.1 p.2 * (1 - γ i p.1) * γ i p.2 :=
    fun i => ((hwc i).mul (continuous_const.sub ((hγc i).comp continuous_fst))).mul
      ((hγc i).comp continuous_snd)
  have hκ3b : ∀ i (p : Heis k × Heis k), |w i p.1 p.2 * (1 - γ i p.1) * γ i p.2| ≤ 1 :=
    fun i p => abs_mul_le_one (mul_nonneg (hw0 i p.1 p.2) (hγ' i p.1).1)
      (by nlinarith [hw0 i p.1 p.2, hw1 i p.1 p.2, (hγ' i p.1).1, (hγ' i p.1).2])
        (hγ0 i p.2) (hγ1 i p.2)
  have hP2i : Integrable P2 m :=
    integrable_finsetSum _ fun i _ => ((hprod _ (hκ2 i) (hκ2b i)).integral_prod_left)
  have hQi : Integrable (fun x => P1 x + P3 x + P4 x) m :=
    (hFi.sub hP2i).congr (ae_of_all _ fun x => by
      show ∫ y, f x y ∂m - P2 x = _
      rw [hsplit x]
      ring)
  have e1 : ∫ x, ∫ y, f x y ∂m ∂m = ∫ x, (P1 x + P3 x + P4 x) ∂m + ∫ x, P2 x ∂m := by
    rw [← integral_add hQi hP2i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ y, f x y ∂m = _
    rw [hsplit x]
    ring
  have hb0 : 0 ≤ CE * α + δ' := by positivity
  have hG : ∀ i x, |Λ n (shellField hk m hε (hr i) J x (σ x))| ≤
      (CE * α + δ') * (2 / ε) * ∫ u, wideWeight (r i) (heisDist x u) ∂m := fun i x => by
    have hW : 0 ≤ ∫ u, wideWeight (r i) (heisDist x u) ∂m :=
      integral_nonneg fun u => wideWeight_nonneg (hr i) (heisDist_nonneg _ _)
    by_cases h0 : shellField hk m hε (hr i) J x (σ x) = 0
    · rw [h0, map_zero, abs_zero]
      positivity
    · have h1 := half_lt_integral_wideWeight hk m hε (hr i) J x (σ x) h0
      have h2 : |Λ n (shellField hk m hε (hr i) J x (σ x))| ≤ CE * α + δ' := by
        have h3 := hn x (a + i) (shellField hk m hε (hr i) J x (σ x))
          (norm_shellField_le hk hCE0 hCE m hε (hr i) J x (hσ1 x)) (fun y y' => ?_)
          (fun y hy => shellField_eq_zero hk m hε (hr i) J x (σ x) hy)
        · linarith
        · rw [zpow_neg]
          exact norm_shellField_sub_le hk hCE0 hCE hCs0 hCs m hm hε (hr i) J x (hσ1 x) y y'
      have h3 : 1 ≤ 2 / ε * ∫ u, wideWeight (r i) (heisDist x u) ∂m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        linarith
      calc |Λ n (shellField hk m hε (hr i) J x (σ x))| ≤ (CE * α + δ') * 1 := by
            rw [mul_one]
            exact h2
        _ ≤ (CE * α + δ') * (2 / ε * ∫ u, wideWeight (r i) (heisDist x u) ∂m) :=
            mul_le_mul_of_nonneg_left h3 hb0
        _ = _ := by ring
  have hsumW : ∀ x, ∑ i ∈ Finset.range N, ∫ u, wideWeight (r i) (heisDist x u) ∂m ≤ 5 * M :=
    fun x => by
      rw [← integral_finsetSum _ fun i _ => integrable_wideWeight m (r i) x]
      calc ∫ u, ∑ i ∈ Finset.range N, wideWeight (r i) (heisDist x u) ∂m ≤ ∫ _u, (5 : ℝ) ∂m :=
            integral_mono (integrable_finsetSum _ fun i _ => integrable_wideWeight m (r i) x)
              (integrable_const 5) fun u => sum_wideWeight_le a N _
        _ = m.real Set.univ * 5 := by rw [integral_const, smul_eq_mul]
        _ ≤ 5 * M := by nlinarith
  set A₁ := 10 * M * (CE * α + δ') / ε with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hcoef : ∀ (c : ℕ → ℝ), (∀ i, |c i| ≤ 1) → ∀ x,
      |∑ i ∈ Finset.range N, c i * Λ n (shellField hk m hε (hr i) J x (σ x))| ≤ A₁ := by
    intro c hc x
    calc |∑ i ∈ Finset.range N, c i * Λ n (shellField hk m hε (hr i) J x (σ x))| ≤
          ∑ i ∈ Finset.range N, (CE * α + δ') * (2 / ε) *
            ∫ u, wideWeight (r i) (heisDist x u) ∂m := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (hG i x)
      _ = (CE * α + δ') * (2 / ε) *
            ∑ i ∈ Finset.range N, ∫ u, wideWeight (r i) (heisDist x u) ∂m := by
          rw [Finset.mul_sum]
      _ ≤ (CE * α + δ') * (2 / ε) * (5 * M) :=
          mul_le_mul_of_nonneg_left (hsumW x) (by positivity)
      _ = A₁ := by
          rw [hA₁]
          field_simp
          ring
  have hP1 : ∀ x, |P1 x| ≤ A₁ := fun x => by
    have h := hcoef (fun _ => 1) (fun _ => by norm_num) x
    simp only [one_mul] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_shellField hk m hε (hr i) J x (σ x) hrep]
  have hP3 : ∀ x, |P3 x| ≤ (1 + 6 * N₀) * CE * ε := fun x =>
    abs_sum_diffuse_le hk hCE0 hCE hN₀ m hσ1 hε J a N x
  have hP4 : ∀ x, |P4 x| ≤ Cd * ((2 : ℝ) ^ (a + 1) * SJ) * m.real Set.univ := fun x =>
    abs_integral_truncation_le hk hCd0 hCd m hσ1 J a N hJ x
  set A₄ := Cd * ((2 : ℝ) ^ (a + 1) * SJ) with hA₄
  have hA₄0 : 0 ≤ A₄ := by positivity
  set A₃ := (1 + 6 * (N₀ : ℝ)) * CE * ε with hA₃
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hQ : |∫ x, (P1 x + P3 x + P4 x) ∂m| ≤ (A₁ + A₃ + A₄ * m.real Set.univ) *
      m.real Set.univ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hP1 x) (hP3 x))) (hP4 x))
  have hswap : ∀ i, ∫ x, ∫ y, (w i x y * γ i x * (1 - γ i y)) * f x y ∂m ∂m =
      ∫ x, ∫ y, (w i x y * (1 - γ i x) * γ i y) * f x y ∂m ∂m := fun i => by
    rw [integral_integral_swap (hprod _ (hκ2 i) (hκ2b i))]
    refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
    show (w i x y * γ i x * (1 - γ i y)) * f x y = (w i y x * (1 - γ i y) * γ i x) * f y x
    have hw : w i y x = w i x y := by
      show shellWeight (r i) (heisDist y x) = shellWeight (r i) (heisDist x y)
      rw [heisDist_comm]
    have hf : f y x = f x y := (comparisonKernel_symm hk J x y (σ x) (σ y)).symm
    rw [hw, hf]
    ring
  have hinner : ∀ i x, ∫ y, (w i x y * (1 - γ i x) * γ i y) * f x y ∂m =
      (1 - γ i x) * Λ n (shellField hk m hε (hr i) J x (σ x)) := fun i x => by
    rw [apply_shellField hk m hε (hr i) J x (σ x) hrep, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show (w i x y * (1 - γ i x) * γ i y) * f x y = (1 - γ i x) * ((w i x y * γ i y) * f x y)
    ring
  have hP2 : |∫ x, P2 x ∂m| ≤ A₁ * m.real Set.univ := by
    have hint3 : ∀ i ∈ Finset.range N,
        Integrable (fun x => ∫ y, (w i x y * (1 - γ i x) * γ i y) * f x y ∂m) m := fun i _ =>
      (hprod _ (hκ3 i) (hκ3b i)).integral_prod_left
    have e2 : ∫ x, P2 x ∂m = ∫ x, ∑ i ∈ Finset.range N,
        ∫ y, (w i x y * (1 - γ i x) * γ i y) * f x y ∂m ∂m := by
      rw [integral_finsetSum _ hint3, hP2def, integral_finsetSum _ fun i _ =>
        (hprod _ (hκ2 i) (hκ2b i)).integral_prod_left]
      exact Finset.sum_congr rfl fun i _ => hswap i
    rw [e2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Finset.sum_congr rfl fun i _ => hinner i x]
    exact hcoef (fun i => 1 - γ i x) (fun i => by
      rw [abs_le]
      constructor <;> linarith [hγ' i x]) x
  rw [auxiliaryEnergy_sub_layerEnergy_eq hk J (Λ n) hrep]
  show |∫ x, ∫ y, f x y ∂m ∂m| ≤ _
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have h20 : 20 * M ^ 2 * δ' / ε ≤ δ := by
    rw [hδ'def, div_le_iff₀ hε]
    have : 20 * M ^ 2 * (δ * ε / (20 * (M ^ 2 + 1))) = δ * ε * (M ^ 2 / (M ^ 2 + 1)) := by
      field_simp
    rw [this]
    have h1 : M ^ 2 / (M ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith [mul_pos hδ hε]
  have hA₁M : 2 * A₁ * M = 20 * CE * M ^ 2 * α / ε + 20 * M ^ 2 * δ' / ε := by
    rw [hA₁]
    field_simp
    ring
  have hX1 : A₁ * m.real Set.univ ≤ A₁ * M := mul_le_mul_of_nonneg_left hm hA₁0
  have hX3 : A₃ * m.real Set.univ ≤ A₃ * M := mul_le_mul_of_nonneg_left hm hA₃0
  have hX4 : A₄ * m.real Set.univ * m.real Set.univ ≤ A₄ * M ^ 2 := by
    have := mul_le_mul hm hm hm0 hM0
    nlinarith
  have hA₄M : A₄ * M ^ 2 ≤ t := by
    rw [hA₄]
    nlinarith
  have hexp : (A₁ + A₃ + A₄ * m.real Set.univ) * m.real Set.univ =
      A₁ * m.real Set.univ + A₃ * m.real Set.univ + A₄ * m.real Set.univ * m.real Set.univ := by
    ring
  have hfin : (1 + 6 * (N₀ : ℝ)) * CE * M * ε = A₃ * M := by
    rw [hA₃]
    ring
  linarith [hQ, hP2]

end

end B0197
