module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

@[expose] public section

namespace B0197

open MeasureTheory Set Metric Filter Topology

noncomputable section

variable {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem exists_half_net (E : Submodule ℝ Z) [FiniteDimensional ℝ E] :
    ∃ (N : ℕ) (e : Fin N → Z), (∀ j, e j ∈ E ∧ ‖e j‖ = 1) ∧
      ∀ v ∈ E, v ≠ 0 → ∃ j, ‖v - ‖v‖ • e j‖ ≤ ‖v‖ / 2 := by
  obtain ⟨t, hts, hcover⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun x => ball x (1 / 2)) fun x _ => ball_mem_nhds x (by norm_num)
  refine ⟨t.card, fun j => ((t.equivFin.symm j : E) : Z), fun j => ⟨(t.equivFin.symm j : E).2, ?_⟩,
    fun v hv hv0 => ?_⟩
  · have := hts _ (t.equivFin.symm j).2
    rw [mem_sphere_zero_iff_norm] at this
    exact this
  · set w : E := ‖v‖⁻¹ • ⟨v, hv⟩
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hw : w ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hvpos.ne'
    obtain ⟨x, hxt, hxw⟩ := mem_iUnion₂.1 (hcover hw)
    refine ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 : ‖w - x‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact hxw
    have h2 : v - ‖v‖ • (x : Z) = ‖v‖ • ((w : Z) - x) := by
      simp only [w, Submodule.coe_smul, smul_sub, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
    rw [h2, norm_smul, norm_norm]
    have h3 : ‖(w : Z) - x‖ = ‖w - x‖ := rfl
    rw [h3]
    nlinarith

variable {N : ℕ} (e : Fin N → Z)

def IsNear (j : Fin N) (v : Z) : Prop := ‖v - ‖v‖ • e j‖ ≤ ‖v‖ / 2

def selectSet (j : Fin N) : Set Z := {v | IsNear e j v ∧ ∀ i < j, ¬ IsNear e i v}

def chosenPoint (v : Z) : Z := ∑ j, (selectSet e j).indicator (fun _ => e j) v

def greedyStep (v : Z) : Z := v - ‖v‖ • chosenPoint e v

theorem selectSet_unique {v : Z} {i j : Fin N} (hi : v ∈ selectSet e i) (hj : v ∈ selectSet e j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

theorem exists_mem_selectSet {v : Z} (h : ∃ j, IsNear e j v) : ∃ j, v ∈ selectSet e j := by
  classical
  set s := Finset.univ.filter fun j => IsNear e j v
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.1 (s.min'_mem hs)).2, fun i hi hni => ?_⟩
  exact absurd (s.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hni⟩)) (not_le.2 hi)

theorem sum_indicator_eq_of_mem {F : Type*} [AddCommMonoid F] (f : Fin N → F) {v : Z} {j : Fin N}
    (hj : v ∈ selectSet e j) :
    ∑ i, (selectSet e i).indicator (fun _ => f i) v = f j := by
  rw [Finset.sum_eq_single j (fun i _ hij => indicator_of_notMem
    (fun hi => hij (selectSet_unique e hi hj)) _) (fun h => absurd (Finset.mem_univ j) h),
    indicator_of_mem hj]

theorem sum_indicator_eq_zero {F : Type*} [AddCommMonoid F] (f : Fin N → F) {v : Z}
    (h : ∀ j, v ∉ selectSet e j) : ∑ i, (selectSet e i).indicator (fun _ => f i) v = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _

theorem norm_greedyStep_le (E : Submodule ℝ Z) (hnet : ∀ v ∈ E, v ≠ 0 → ∃ j, IsNear e j v)
    {v : Z} (hv : v ∈ E) : ‖greedyStep e v‖ ≤ ‖v‖ / 2 := by
  by_cases h0 : v = 0
  · rw [greedyStep, h0, norm_zero, zero_smul, sub_zero, norm_zero, zero_div]
  · obtain ⟨j, hj⟩ := exists_mem_selectSet e (hnet v hv h0)
    rw [greedyStep, chosenPoint, sum_indicator_eq_of_mem e e hj]
    exact hj.1

theorem greedyStep_mem (E : Submodule ℝ Z) (he : ∀ j, e j ∈ E) {v : Z} (hv : v ∈ E) :
    greedyStep e v ∈ E := by
  refine E.sub_mem hv (E.smul_mem _ (E.sum_mem fun j _ => ?_))
  by_cases hj : v ∈ selectSet e j
  · rw [indicator_of_mem hj]
    exact he j
  · rw [indicator_of_notMem hj]
    exact E.zero_mem

def chosenLift (y : Fin N → W) (v : Z) : W := ∑ j, (selectSet e j).indicator (fun _ => y j) v

theorem apply_chosenLift (T : W →L[ℝ] Z) {y : Fin N → W} (hy : ∀ j, T (y j) = e j) (v : Z) :
    T (chosenLift e y v) = chosenPoint e v := by
  rw [chosenLift, chosenPoint, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : v ∈ selectSet e j
  · rw [indicator_of_mem hj, indicator_of_mem hj, hy]
  · rw [indicator_of_notMem hj, indicator_of_notMem hj, map_zero]

omit [NormedSpace ℝ W] in
theorem norm_chosenLift_le {y : Fin N → W} (hy : ∀ j, ‖y j‖ ≤ 1) (v : Z) :
    ‖chosenLift e y v‖ ≤ 1 := by
  by_cases h : ∃ j, v ∈ selectSet e j
  · obtain ⟨j, hj⟩ := h
    rw [chosenLift, sum_indicator_eq_of_mem e y hj]
    exact hy j
  · simp only [not_exists] at h
    rw [chosenLift, sum_indicator_eq_zero e y h, norm_zero]
    exact zero_le_one

variable {α : Type*} [MeasurableSpace α]

theorem measurableSet_preimage_selectSet {f : α → Z} (hf : StronglyMeasurable f) (j : Fin N) :
    MeasurableSet (f ⁻¹' selectSet e j) := by
  have hnear : ∀ i, MeasurableSet {a | IsNear e i (f a)} := fun i => by
    have h1 : StronglyMeasurable fun a => ‖f a - ‖f a‖ • e i‖ :=
      (hf.sub (hf.norm.smul stronglyMeasurable_const)).norm
    exact measurableSet_le h1.measurable (hf.norm.measurable.div_const 2)
  have e1 : f ⁻¹' selectSet e j =
      {a | IsNear e j (f a)} ∩ ⋂ (i : Fin N) (_ : i < j), {a | IsNear e i (f a)}ᶜ := by
    ext a
    simp only [mem_preimage, mem_inter_iff, mem_iInter, mem_compl_iff]
    rfl
  rw [e1]
  exact (hnear j).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hnear i).compl)

theorem stronglyMeasurable_sum_indicator {F : Type*} [NormedAddCommGroup F] (y : Fin N → F)
    {f : α → Z} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun a => ∑ j, (selectSet e j).indicator (fun _ => y j) (f a) := by
  have e1 : (fun a => ∑ j, (selectSet e j).indicator (fun _ => y j) (f a)) =
      fun a => ∑ j, (f ⁻¹' selectSet e j).indicator (fun _ => y j) a := by
    funext a
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f a ∈ selectSet e j
    · rw [indicator_of_mem h, indicator_of_mem (show a ∈ f ⁻¹' selectSet e j from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show a ∉ f ⁻¹' selectSet e j from h)]
  rw [e1]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    stronglyMeasurable_const.indicator (measurableSet_preimage_selectSet e hf j)

theorem stronglyMeasurable_iterate_greedyStep {f : α → Z} (hf : StronglyMeasurable f) (p : ℕ) :
    StronglyMeasurable fun a => (greedyStep e)^[p] (f a) := by
  induction p with
  | zero => simpa using hf
  | succ p ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.sub (ih.norm.smul (stronglyMeasurable_sum_indicator e e ih))

theorem exists_stronglyMeasurable_lift (T : W →L[ℝ] Z) (E : Submodule ℝ Z)
    [FiniteDimensional ℝ E] (hlift : ∀ v ∈ E, ∃ y, T y = v ∧ ‖y‖ ≤ ‖v‖) {φ : α → Z}
    (hφ : StronglyMeasurable φ) (hφE : ∀ a, φ a ∈ E) :
    ∃ ψ : α → W, StronglyMeasurable ψ ∧ (∀ a, T (ψ a) = φ a) ∧ ∀ a, ‖ψ a‖ ≤ 3 * ‖φ a‖ := by
  classical
  obtain ⟨N, e, he, hnet⟩ := exists_half_net E
  choose y hy using fun j => hlift (e j) (he j).1
  have hy1 : ∀ j, ‖y j‖ ≤ 1 := fun j => (hy j).2.trans (he j).2.le
  set b := Module.finBasis ℝ E
  choose z hz using fun i => hlift (b i : Z) (b i).2
  set L₀ : E →ₗ[ℝ] W := b.constr ℝ z
  have hTL₀ : T.toLinearMap ∘ₗ L₀ = E.subtype := b.ext fun i => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, ContinuousLinearMap.coe_coe, (hz i).1,
      Submodule.subtype_apply]
  have hTL : ∀ v : E, T (L₀ v) = v := fun v => LinearMap.congr_fun hTL₀ v
  set L : E →L[ℝ] W := LinearMap.toContinuousLinearMap L₀
  set C := ‖L‖
  have hC : 0 ≤ C := norm_nonneg L
  obtain ⟨P, hP⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (C + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hCP : C * (1 / 2) ^ P ≤ 1 := by
    have h1 : C * (1 / 2) ^ P ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hP.le hC
    have h2 : C * (1 / (C + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  set u : ℕ → α → Z := fun p a => (greedyStep e)^[p] (φ a)
  have hu_succ : ∀ p a, u (p + 1) a = greedyStep e (u p a) := fun p a =>
    Function.iterate_succ_apply' _ _ _
  have hu_mem : ∀ p a, u p a ∈ E := by
    intro p a
    induction p with
    | zero => exact hφE a
    | succ p ih =>
      rw [hu_succ]
      exact greedyStep_mem e E (fun j => (he j).1) ih
  have hu_norm : ∀ p a, ‖u p a‖ ≤ (1 / 2) ^ p * ‖φ a‖ := by
    intro p a
    induction p with
    | zero => simp [u]
    | succ p ih =>
      rw [hu_succ]
      refine (norm_greedyStep_le e E (fun v hv hv0 => hnet v hv hv0) (hu_mem p a)).trans ?_
      rw [pow_succ]
      linarith
  have hu_meas : ∀ p, StronglyMeasurable (u p) := stronglyMeasurable_iterate_greedyStep e hφ
  have hsub : StronglyMeasurable fun a => (⟨u P a, hu_mem P a⟩ : E) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).1 (hu_meas P)
  refine ⟨fun a => ∑ p ∈ Finset.range P, ‖u p a‖ • chosenLift e y (u p a) +
    L ⟨u P a, hu_mem P a⟩, ?_, fun a => ?_, fun a => ?_⟩
  · refine (Finset.stronglyMeasurable_fun_sum _ fun p _ => ?_).add
      (L.continuous.comp_stronglyMeasurable hsub)
    exact (hu_meas p).norm.smul (stronglyMeasurable_sum_indicator e y (hu_meas p))
  · have h1 : ∀ p, ‖u p a‖ • T (chosenLift e y (u p a)) = u p a - u (p + 1) a := fun p => by
      rw [apply_chosenLift e T (fun j => (hy j).1), hu_succ, greedyStep, sub_sub_cancel]
    rw [map_add, map_sum]
    simp only [map_smul, h1]
    rw [Finset.sum_range_sub', show T (L ⟨u P a, hu_mem P a⟩) = u P a from hTL _]
    simp [u]
  · have h1 : ‖∑ p ∈ Finset.range P, ‖u p a‖ • chosenLift e y (u p a)‖ ≤ 2 * ‖φ a‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Finset.range P, ‖‖u p a‖ • chosenLift e y (u p a)‖ ≤
            ∑ p ∈ Finset.range P, (1 / 2) ^ p * ‖φ a‖ := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_smul, norm_norm]
            calc ‖u p a‖ * ‖chosenLift e y (u p a)‖ ≤ ‖u p a‖ * 1 :=
                  mul_le_mul_of_nonneg_left (norm_chosenLift_le e hy1 _) (norm_nonneg _)
              _ ≤ (1 / 2) ^ p * ‖φ a‖ := by rw [mul_one]; exact hu_norm p a
        _ = (∑ p ∈ Finset.range P, (1 / 2 : ℝ) ^ p) * ‖φ a‖ := by rw [Finset.sum_mul]
        _ ≤ 2 * ‖φ a‖ := mul_le_mul_of_nonneg_right (sum_geometric_two_le P) (norm_nonneg _)
    have h2 : ‖L ⟨u P a, hu_mem P a⟩‖ ≤ ‖φ a‖ := by
      refine (L.le_opNorm _).trans ?_
      have h3 : ‖(⟨u P a, hu_mem P a⟩ : E)‖ = ‖u P a‖ := rfl
      rw [h3]
      calc C * ‖u P a‖ ≤ C * ((1 / 2) ^ P * ‖φ a‖) := mul_le_mul_of_nonneg_left (hu_norm P a) hC
        _ = (C * (1 / 2) ^ P) * ‖φ a‖ := by ring
        _ ≤ 1 * ‖φ a‖ := mul_le_mul_of_nonneg_right hCP (norm_nonneg _)
        _ = ‖φ a‖ := one_mul _
    calc ‖∑ p ∈ Finset.range P, ‖u p a‖ • chosenLift e y (u p a) + L ⟨u P a, hu_mem P a⟩‖ ≤
          2 * ‖φ a‖ + ‖φ a‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 3 * ‖φ a‖ := by ring

end

end B0197
