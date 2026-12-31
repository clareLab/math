module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Set Module

noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

def matrixApply {K : Type*} (W : K → ι → V) (ξ : ι → ℝ) (y : K) : V := ∑ i, ξ i • W y i

theorem norm_matrixApply_le {K : Type*} {W : K → ι → V} (hW : ∀ y i, ‖W y i‖ ≤ 1)
    (ξ : ι → ℝ) (y : K) : ‖matrixApply W ξ y‖ ≤ Fintype.card ι * ‖ξ‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖ξ i • W y i‖ ≤ ∑ _i : ι, ‖ξ‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hW y i) |>.trans (norm_le_pi_norm ξ i)
    _ = Fintype.card ι * ‖ξ‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem matrixApply_sub {K : Type*} (W : K → ι → V) (ξ η : ι → ℝ) (y : K) :
    matrixApply W ξ y - matrixApply W η y = matrixApply W (ξ - η) y := by
  simp only [matrixApply, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_smul]

theorem exists_kernel_unit [FiniteDimensional ℝ V] (hdim : finrank ℝ V < Fintype.card ι)
    {K : Type*} (W : K → ι → V) (y : K) :
    ∃ ξ : ι → ℝ, ‖ξ‖ = 1 ∧ matrixApply W ξ y = 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] V :=
    { toFun := fun ξ => matrixApply W ξ y
      map_add' := fun ξ η => by
        simp only [matrixApply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        simp only [matrixApply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := f)
    (by rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ0
  refine ⟨‖ξ‖⁻¹ • ξ, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
  have h : f (‖ξ‖⁻¹ • ξ) = 0 := by rw [map_smul, LinearMap.mem_ker.1 hξ, smul_zero]
  exact h

theorem exists_dense_net [Nonempty ι] {D : Set (ι → ℝ)} (hD : Dense D) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ T : Finset (ι → ℝ), (∀ v ∈ T, v ∈ D ∧ 1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2) ∧ T.Nonempty ∧
      ∀ ξ : ι → ℝ, ‖ξ‖ = 1 → ∃ v ∈ T, ‖ξ - v‖ < δ := by
  obtain ⟨t, hts, htf, htc⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : ι → ℝ) 1) (half_pos hδ)
  choose d hdD hdd using fun x : ι → ℝ => hD.exists_dist_lt x (half_pos hδ)
  have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  refine ⟨htf.toFinset.image d, fun v hv => ?_, ?_, fun ξ hξ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hx1 : ‖x‖ = 1 := by simpa using hts ((Finite.mem_toFinset _).1 hx)
    have h := hdd x
    rw [dist_eq_norm] at h
    refine ⟨hdD x, ?_, ?_⟩
    · have h2 := norm_sub_norm_le x (d x)
      linarith
    · have h2 := norm_sub_norm_le (d x) x
      rw [norm_sub_rev] at h2
      linarith
  · obtain ⟨ξ, hξ⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (htc hξ)
    exact ⟨d x, Finset.mem_image_of_mem d ((Finite.mem_toFinset _).2 hx)⟩
  · have hξs : ξ ∈ Metric.sphere (0 : ι → ℝ) 1 := by simpa using hξ
    obtain ⟨x, hx, hξx⟩ := mem_iUnion₂.1 (htc hξs)
    refine ⟨d x, Finset.mem_image_of_mem d ((Finite.mem_toFinset _).2 hx), ?_⟩
    have h1 : ‖ξ - x‖ < δ / 2 := by simpa [dist_eq_norm] using hξx
    have h2 : ‖x - d x‖ < δ / 2 := by
      have := hdd x
      rwa [dist_eq_norm] at this
    calc ‖ξ - d x‖ = ‖(ξ - x) + (x - d x)‖ := by congr 1; abel
      _ ≤ ‖ξ - x‖ + ‖x - d x‖ := norm_add_le _ _
      _ < δ := by linarith

theorem sum_indicator_disjointed_eq_one {K : Type*} {B : ℕ → Set K} {P : ℕ}
    (hB : ∀ y, ∃ n < P, y ∈ B n) (hBP : ∀ n, P ≤ n → B n = ∅) (y : K) :
    ∑ n ∈ Finset.range P, (disjointed B n).indicator (fun _ => (1 : ℝ)) y = 1 := by
  have hU : y ∈ ⋃ n, disjointed B n := by
    rw [iUnion_disjointed]
    obtain ⟨n, -, hn⟩ := hB y
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hU
  have hn₀P : n₀ < P := by
    by_contra h
    have := disjointed_subset B n₀ hn₀
    rw [hBP n₀ (not_lt.1 h)] at this
    exact this
  rw [Finset.sum_eq_single n₀ (fun n _ hn => indicator_of_notMem
    (fun hy => Set.disjoint_left.1 (disjoint_disjointed B hn) hy hn₀) _)
    (fun h => absurd (Finset.mem_range.2 hn₀P) h), indicator_of_mem hn₀]

theorem measurable_matrixApply {K : Type*} [MeasurableSpace K] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {W : K → ι → V}
    (hWm : ∀ i, Measurable fun y => W y i) (ξ : ι → ℝ) : Measurable (matrixApply W ξ) :=
  Finset.measurable_fun_sum _ fun i _ => (hWm i).const_smul (ξ i)

theorem exists_kernel_selection {K : Type*} [TopologicalSpace K] [CompactSpace K] [NormalSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nonempty ι]
    (hdim : finrank ℝ V < Fintype.card ι) {W : K → ι → V} (hWm : ∀ i, Measurable fun y => W y i)
    (hW : ∀ y i, ‖W y i‖ ≤ 1) {D : Set (ι → ℝ)} (hD : Dense D) (A : AddSubgroup C(K, ℝ))
    (hA1 : (1 : C(K, ℝ)) ∈ A) (hA : Dense (A : Set C(K, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (v : ℕ → ι → ℝ) (χ : ℕ → C(K, ℝ)),
      (∀ p < P, v p ∈ D ∧ 1 / 2 ≤ ‖v p‖ ∧ ‖v p‖ ≤ 2) ∧ (∀ p, χ p ∈ A) ∧
      (∑ p ∈ Finset.range P, χ p = 1) ∧
      ∑ p ∈ Finset.range P, ∫ y, |χ p y| * ‖matrixApply W (v p) y‖ ∂μ < ε ∧
      ∑ p ∈ Finset.range P, ∫ y, |χ p y| ∂μ ≤ μ.real univ + 1 := by
  set m := μ.real univ with hm
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact_mod_cast Fintype.card_pos
  set δ := min 1 (ε / (4 * (c * m + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hcδ : c * δ * m < ε / 2 := by
    have h1 : δ ≤ ε / (4 * (c * m + 1)) := min_le_right _ _
    have h2 : c * δ * m ≤ c * m * (ε / (4 * (c * m + 1))) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : c * m * (ε / (4 * (c * m + 1))) < ε / 2 := by
      have hpos : 0 < 4 * (c * m + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) hm0]
    linarith
  obtain ⟨T, hTD, hTne, hTnet⟩ := exists_dense_net hD hδ0 hδ1
  set Ls := T.toList with hLs
  set P := Ls.length with hP
  set v : ℕ → ι → ℝ := fun n => if h : n < P then Ls[n] else 0 with hv
  have hvT : ∀ n < P, v n ∈ T := fun n hn => by
    simp only [hv, hn, dite_true]
    exact Finset.mem_toList.1 (List.getElem_mem hn)
  have hTv : ∀ x ∈ T, ∃ n < P, v n = x := fun x hx => by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hx)
    exact ⟨n, hn, dite_eq_left_of_eq_true (eq_true hn)⟩
  have hP0 : 0 < P := by
    obtain ⟨x, hx⟩ := hTne
    obtain ⟨n, hn, -⟩ := hTv x hx
    omega
  let B : ℕ → Set K := fun n => if n < P then {y | ‖matrixApply W (v n) y‖ ≤ c * δ} else ∅
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    by_cases hn : n < P
    · simp only [B, hn, ite_true]
      exact measurableSet_le (measurable_matrixApply hWm _).norm measurable_const
    · simp only [B, hn, ite_false, MeasurableSet.empty]
  have hBP : ∀ n, P ≤ n → B n = ∅ := fun n hn => by simp [B, not_lt.2 hn]
  have hcover : ∀ y, ∃ n < P, y ∈ B n := by
    intro y
    obtain ⟨ξ, hξ1, hξ0⟩ := exists_kernel_unit hdim W y
    obtain ⟨x, hxT, hξx⟩ := hTnet ξ hξ1
    obtain ⟨n, hn, rfl⟩ := hTv x hxT
    refine ⟨n, hn, ?_⟩
    simp only [B, hn, ite_true]
    show ‖matrixApply W (v n) y‖ ≤ c * δ
    have h := norm_matrixApply_le hW (v n - ξ) y
    rw [← matrixApply_sub, hξ0, sub_zero, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left hξx.le (by positivity))
  set Bd := disjointed B with hBd
  have hBdm : ∀ n, MeasurableSet (Bd n) := MeasurableSet.disjointed hBm
  have hsum1 := sum_indicator_disjointed_eq_one hcover hBP
  set ind : ℕ → K → ℝ := fun n => (Bd n).indicator fun _ => (1 : ℝ) with hind
  have hind01 : ∀ n y, 0 ≤ ind n y ∧ ind n y ≤ 1 := fun n y => by
    by_cases hy : y ∈ Bd n
    · simp [hind, indicator_of_mem hy]
    · simp [hind, indicator_of_notMem hy]
  have hindm : ∀ n, Measurable (ind n) := fun n => measurable_const.indicator (hBdm n)
  have hBdsub : ∀ n y, ind n y ≠ 0 → ‖matrixApply W (v n) y‖ ≤ c * δ := fun n y hy => by
    have hy' : y ∈ Bd n := by
      by_contra h
      exact hy (by simp [hind, indicator_of_notMem h])
    have h2 := disjointed_subset B n hy'
    by_cases hn : n < P
    · simpa [B, hn] using h2
    · simp [B, hn] at h2
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
  set e := min ((1 : ℝ) / (2 * (P : ℝ))) (ε / (16 * c * (P : ℝ))) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  set η := e / (m + 1) with hη
  have hη0 : 0 < η := by positivity
  have hintb : ∀ f : K → ℝ, Measurable f → ∀ C : ℝ, (∀ y, |f y| ≤ C) → Integrable f μ :=
    fun f hf C hC => Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hC y))
  choose g hg using fun n => (Integrable.indicator (integrable_const (μ := μ) (1 : ℝ))
    (hBdm n)).exists_boundedContinuous_integral_sub_le hη0
  choose a haA hag using fun n => hA.exists_dist_lt (g n).toContinuousMap hη0
  have herr : ∀ n, ∫ y, |a n y - ind n y| ∂μ ≤ e := by
    intro n
    have hi1 : Integrable (fun y => |a n y - ind n y|) μ :=
      hintb _ (continuous_abs.measurable.comp ((a n).continuous.measurable.sub (hindm n)))
        (‖a n‖ + 1) fun y => by
        rw [abs_abs]
        refine (abs_sub _ _).trans (add_le_add ((a n).norm_coe_le_norm y) ?_)
        rw [abs_of_nonneg (hind01 n y).1]
        exact (hind01 n y).2
    have hi2 : Integrable (fun y => ‖ind n y - g n y‖) μ :=
      ((Integrable.indicator (integrable_const (μ := μ) (1 : ℝ)) (hBdm n)).sub (hg n).2).norm
    calc ∫ y, |a n y - ind n y| ∂μ ≤ ∫ y, (η + ‖ind n y - g n y‖) ∂μ := by
            refine integral_mono hi1 ((integrable_const η).add hi2) fun y => ?_
            have h1 : |a n y - g n y| ≤ η := by
              have := ContinuousMap.dist_apply_le_dist (f := (g n).toContinuousMap) (g := a n) y
              rw [Real.dist_eq, abs_sub_comm] at this
              exact this.trans (hag n).le
            have h2 := abs_sub_le (a n y) (g n y) (ind n y)
            rw [Real.norm_eq_abs, abs_sub_comm (ind n y)]
            simp only
            linarith
        _ = η * m + ∫ y, ‖ind n y - g n y‖ ∂μ := by
            rw [integral_add (integrable_const η) hi2, integral_const, smul_eq_mul, mul_comm]
        _ ≤ η * m + η := add_le_add le_rfl (hg n).1
        _ = e := by rw [hη]; field_simp
  have hiabs : ∀ n, Integrable (fun y => |a n y - ind n y|) μ := fun n =>
    hintb _ (continuous_abs.measurable.comp ((a n).continuous.measurable.sub (hindm n)))
      (‖a n‖ + 1) fun y => by
        rw [abs_abs]
        refine (abs_sub _ _).trans (add_le_add ((a n).norm_coe_le_norm y) ?_)
        rw [abs_of_nonneg (hind01 n y).1]
        exact (hind01 n y).2
  set Q := (Finset.range P).erase 0 with hQ
  have h0P : 0 ∈ Finset.range P := Finset.mem_range.2 hP0
  set χ : ℕ → C(K, ℝ) := fun n => if n = 0 then 1 - ∑ p ∈ Q, a p else a n with hχ
  set err : ℕ → K → ℝ := fun n y =>
    if n = 0 then ∑ p ∈ Q, |a p y - ind p y| else |a n y - ind n y| with herrdef
  have herr0 : ∀ n y, 0 ≤ err n y := fun n y => by
    by_cases hn : n = 0
    · simp only [herrdef, hn, ite_true]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · simp only [herrdef, hn, ite_false]
      exact abs_nonneg _
  have herri : ∀ n, Integrable (err n) μ := fun n => by
    by_cases hn : n = 0
    · have h : err n = fun y => ∑ p ∈ Q, |a p y - ind p y| := by
        funext y
        simp only [herrdef, hn, ite_true]
      rw [h]
      exact integrable_finsetSum _ fun p _ => hiabs p
    · have h : err n = fun y => |a n y - ind n y| := by
        funext y
        simp only [herrdef, hn, ite_false]
      rw [h]
      exact hiabs n
  have hχb : ∀ n y, |χ n y| ≤ ind n y + err n y := by
    intro n y
    by_cases hn : n = 0
    · have hs := hsum1 y
      rw [← Finset.add_sum_erase _ _ h0P] at hs
      have e1 : χ n y = 1 - ∑ p ∈ Q, a p y := by
        simp [hχ, hn, ContinuousMap.sum_apply]
      have e2 : err n y = ∑ p ∈ Q, |a p y - ind p y| := by simp only [herrdef, hn, ite_true]
      rw [e1, e2, hn]
      have e3 : 1 - ∑ p ∈ Q, a p y = ind 0 y - ∑ p ∈ Q, (a p y - ind p y) := by
        rw [Finset.sum_sub_distrib]
        linarith
      rw [e3]
      refine (abs_sub _ _).trans (add_le_add (abs_of_nonneg (hind01 0 y).1).le ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    · have e1 : χ n y = a n y := by simp [hχ, hn]
      have e2 : err n y = |a n y - ind n y| := by simp only [herrdef, hn, ite_false]
      rw [e1, e2]
      calc |a n y| = |ind n y + (a n y - ind n y)| := by ring_nf
        _ ≤ |ind n y| + |a n y - ind n y| := abs_add_le _ _
        _ = ind n y + |a n y - ind n y| := by rw [abs_of_nonneg (hind01 n y).1]
  have hW2 : ∀ n < P, ∀ y, ‖matrixApply W (v n) y‖ ≤ 2 * c := fun n hn y =>
    (norm_matrixApply_le hW _ y).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hTD _ (hvT n hn)).2.2 (by positivity))
  have hpt1 : ∀ y, ∑ n ∈ Finset.range P, |χ n y| * ‖matrixApply W (v n) y‖ ≤
      c * δ + 2 * c * ∑ n ∈ Finset.range P, err n y := by
    intro y
    calc ∑ n ∈ Finset.range P, |χ n y| * ‖matrixApply W (v n) y‖
        ≤ ∑ n ∈ Finset.range P, (ind n y * (c * δ) + err n y * (2 * c)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_range.1 hn
          refine (mul_le_mul_of_nonneg_right (hχb n y) (norm_nonneg _)).trans ?_
          rw [add_mul]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hW2 n hn' y) (herr0 n y))
          by_cases h0 : ind n y = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hBdsub n y h0) (hind01 n y).1
      _ = c * δ + 2 * c * ∑ n ∈ Finset.range P, err n y := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1 y, ← Finset.sum_mul]
          ring
  have hpt2 : ∀ y, ∑ n ∈ Finset.range P, |χ n y| ≤
      1 + ∑ n ∈ Finset.range P, err n y := by
    intro y
    calc ∑ n ∈ Finset.range P, |χ n y| ≤ ∑ n ∈ Finset.range P, (ind n y + err n y) :=
          Finset.sum_le_sum fun n _ => hχb n y
      _ = 1 + ∑ n ∈ Finset.range P, err n y := by rw [Finset.sum_add_distrib, hsum1 y]
  have hP3 : ∑ n ∈ Finset.range P, ∫ y, err n y ∂μ ≤ 2 * P * e := by
    rw [← Finset.add_sum_erase _ _ h0P]
    have e0 : ∫ y, err 0 y ∂μ = ∑ p ∈ Q, ∫ y, |a p y - ind p y| ∂μ := by
      rw [← integral_finsetSum _ fun p _ => hiabs p]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [herrdef, ite_true])
    have e1 : ∑ n ∈ Q, ∫ y, err n y ∂μ = ∑ p ∈ Q, ∫ y, |a p y - ind p y| ∂μ :=
      Finset.sum_congr rfl fun n hn => integral_congr_ae (Eventually.of_forall fun y => by
        simp only [herrdef, Finset.ne_of_mem_erase hn, ite_false])
    have hQc : (Q.card : ℝ) ≤ P := by
      rw [hQ, Finset.card_erase_of_mem h0P, Finset.card_range]
      exact_mod_cast Nat.sub_le P 1
    have hb : ∑ p ∈ Q, ∫ y, |a p y - ind p y| ∂μ ≤ P * e :=
      (Finset.sum_le_sum fun p _ => herr p).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hQc he0.le)
    rw [e0, e1]
    linarith
  have hχm : ∀ n, Measurable (χ n) := fun n => (χ n).continuous.measurable
  refine ⟨P, v, χ, fun p hp => hTD _ (hvT p hp), fun p => ?_, ?_, ?_, ?_⟩
  · by_cases hp : p = 0
    · simp only [hχ, hp, ite_true]
      exact A.sub_mem hA1 (A.sum_mem fun q _ => haA q)
    · simp only [hχ, hp, ite_false]
      exact haA p
  · rw [← Finset.add_sum_erase _ _ h0P]
    have hQs : ∑ n ∈ Q, χ n = ∑ n ∈ Q, a n :=
      Finset.sum_congr rfl fun n hn => by simp only [hχ, Finset.ne_of_mem_erase hn, ite_false]
    rw [hQs]
    simp only [hχ, ite_true]
    abel
  · have hi : ∀ n ∈ Finset.range P, Integrable
        (fun y => |χ n y| * ‖matrixApply W (v n) y‖) μ := fun n hn =>
      hintb _ (continuous_abs.measurable.comp (hχm n) |>.mul
        (measurable_matrixApply hWm _).norm) (‖χ n‖ * (2 * c)) fun y => by
          rw [abs_mul, abs_abs, abs_norm]
          exact mul_le_mul ((χ n).norm_coe_le_norm y) (hW2 n (Finset.mem_range.1 hn) y)
            (norm_nonneg _) (norm_nonneg _)
    rw [← integral_finsetSum _ hi]
    have hir : Integrable (fun y => c * δ + 2 * c * ∑ n ∈ Finset.range P, err n y) μ :=
      (integrable_const _).add ((integrable_finsetSum _ fun n _ => herri n).const_mul _)
    calc ∫ y, ∑ n ∈ Finset.range P, |χ n y| * ‖matrixApply W (v n) y‖ ∂μ
        ≤ ∫ y, (c * δ + 2 * c * ∑ n ∈ Finset.range P, err n y) ∂μ :=
          integral_mono (integrable_finsetSum _ hi) hir hpt1
      _ = c * δ * m + 2 * c * ∑ n ∈ Finset.range P, ∫ y, err n y ∂μ := by
          rw [integral_add (integrable_const _)
            ((integrable_finsetSum _ fun n _ => herri n).const_mul _), integral_const,
            integral_const_mul, integral_finsetSum _ fun n _ => herri n, smul_eq_mul, hm]
          ring
      _ < ε := by
          have h1 : 2 * c * ∑ n ∈ Finset.range P, ∫ y, err n y ∂μ ≤ 2 * c * (2 * P * e) :=
            mul_le_mul_of_nonneg_left hP3 (by positivity)
          have h2 : e ≤ ε / (16 * c * P) := min_le_right _ _
          have h3 : 2 * c * (2 * P * e) ≤ ε / 4 := by
            have h4 : 2 * c * (2 * P * e) = 4 * (c * P) * e := by ring
            rw [h4]
            calc 4 * (c * P) * e ≤ 4 * (c * P) * (ε / (16 * c * P)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = ε / 4 := by field_simp; ring
          linarith
  · have hi : ∀ n ∈ Finset.range P, Integrable (fun y => |χ n y|) μ := fun n _ =>
      hintb _ (continuous_abs.measurable.comp (hχm n)) ‖χ n‖ fun y => by
        rw [abs_abs]
        exact (χ n).norm_coe_le_norm y
    rw [← integral_finsetSum _ hi]
    have hir : Integrable (fun y => 1 + ∑ n ∈ Finset.range P, err n y) μ :=
      (integrable_const _).add (integrable_finsetSum _ fun n _ => herri n)
    calc ∫ y, ∑ n ∈ Finset.range P, |χ n y| ∂μ
        ≤ ∫ y, (1 + ∑ n ∈ Finset.range P, err n y) ∂μ :=
          integral_mono (integrable_finsetSum _ hi) hir hpt2
      _ = m + ∑ n ∈ Finset.range P, ∫ y, err n y ∂μ := by
          rw [integral_add (integrable_const _) (integrable_finsetSum _ fun n _ => herri n),
            integral_const, integral_finsetSum _ fun n _ => herri n, smul_eq_mul, mul_one, hm]
      _ ≤ μ.real univ + 1 := by
          have h2 : e ≤ 1 / (2 * P) := min_le_left _ _
          have h3 : 2 * P * e ≤ 1 := by
            calc 2 * P * e ≤ 2 * P * (1 / (2 * P)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = 1 := by field_simp
          rw [← hm]
          linarith

end

end B0197
