module

public import SelbergOrthogonality.TwistPrimitive.Witness

@[expose] public section

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Selberg

variable {P M : Type*} [Fintype P] [Fintype M]

theorem norm_le_one_of_mem_unitCube {y : P → ℝ} (hy : y ∈ unitCube P) : ‖y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have := hy i (mem_univ _)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨this.1, this.2⟩

theorem volume_mul_le_of_diam (E : Set (P → ℝ)) (hE : MeasurableSet E) (hEc : E ⊆ unitCube P)
    (A : (M → ℝ) →L[ℝ] (P → ℝ)) {h ε δ : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hA : ∀ s : M → ℝ, ‖s‖ ≤ h → ‖A s‖ ≤ δ)
    (hdiam : ∀ y s s', ‖s‖ ≤ h → ‖s'‖ ≤ h → y + A s ∈ E → y + A s' ∈ E → ‖s - s'‖ ≤ ε) :
    ENNReal.ofReal ((2 * h) ^ Fintype.card M) * volume E ≤
      ENNReal.ofReal ((2 * ε) ^ Fintype.card M) *
        ENNReal.ofReal ((2 * (1 + δ)) ^ Fintype.card P) := by
  set B := closedBall (0 : M → ℝ) h with hB
  set f : (M → ℝ) → (P → ℝ) → ℝ≥0∞ := fun s y => E.indicator 1 (y + A s) with hf
  have hmeas : Measurable (Function.uncurry f) :=
    (measurable_one.indicator hE).comp
      (measurable_snd.add (A.continuous.measurable.comp measurable_fst))
  have h1 : ∫⁻ s in B, ∫⁻ y, f s y = ENNReal.ofReal ((2 * h) ^ Fintype.card M) * volume E := by
    have : ∀ s, ∫⁻ y, f s y = volume E := by
      intro s
      rw [hf]
      simp only
      rw [lintegral_add_right_eq_self (fun y => E.indicator (1 : (P → ℝ) → ℝ≥0∞) y) (A s),
        lintegral_indicator_one hE]
    simp_rw [this]
    rw [setLIntegral_const, hB, Real.volume_pi_closedBall _ hh, mul_comm]
  have h2 : ∫⁻ s in B, ∫⁻ y, f s y = ∫⁻ y, ∫⁻ s in B, f s y :=
    lintegral_lintegral_swap hmeas.aemeasurable
  set K := closedBall (0 : P → ℝ) (1 + δ) with hK
  have h3 : ∀ y, ∫⁻ s in B, f s y ≤
      K.indicator (fun _ => ENNReal.ofReal ((2 * ε) ^ Fintype.card M)) y := by
    intro y
    have hS : MeasurableSet {s : M → ℝ | y + A s ∈ E} :=
      hE.preimage (measurable_const.add A.continuous.measurable)
    have e : (fun s => f s y) = {s : M → ℝ | y + A s ∈ E}.indicator 1 := by
      funext s
      simp only [hf, indicator, Pi.one_apply]
      rfl
    rw [e, lintegral_indicator_one hS, Measure.restrict_apply hS]
    by_cases hne : ({s : M → ℝ | y + A s ∈ E} ∩ B).Nonempty
    · obtain ⟨s₀, hs₀E, hs₀B⟩ := hne
      have hs₀ : ‖s₀‖ ≤ h := by simpa [hB] using hs₀B
      have hyK : y ∈ K := by
        rw [hK, mem_closedBall, dist_zero_right]
        have a1 := norm_le_one_of_mem_unitCube (hEc hs₀E)
        have a2 := hA s₀ hs₀
        calc ‖y‖ = ‖(y + A s₀) - A s₀‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖y + A s₀‖ + ‖A s₀‖ := norm_sub_le _ _
          _ ≤ 1 + δ := by linarith
      rw [indicator_of_mem hyK]
      calc volume ({s : M → ℝ | y + A s ∈ E} ∩ B) ≤ volume (closedBall s₀ ε) := by
            refine measure_mono fun s hs => ?_
            have hsB : ‖s‖ ≤ h := by simpa [hB] using hs.2
            rw [mem_closedBall, dist_eq_norm]
            exact hdiam y s s₀ hsB hs₀ hs.1 hs₀E
        _ = _ := Real.volume_pi_closedBall _ hε
    · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
      exact zero_le
  rw [← h1, h2]
  calc ∫⁻ y, ∫⁻ s in B, f s y
      ≤ ∫⁻ y, K.indicator (fun _ => ENNReal.ofReal ((2 * ε) ^ Fintype.card M)) y :=
        lintegral_mono h3
    _ = ENNReal.ofReal ((2 * ε) ^ Fintype.card M) * volume K := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    _ = _ := by
        rw [hK, Real.volume_pi_closedBall _ (by linarith)]

theorem pi_unif_le_of_diam (E : Set (P → ℝ)) (hE : MeasurableSet E) (hEc : E ⊆ unitCube P)
    (A : (M → ℝ) →L[ℝ] (P → ℝ)) {h ε δ : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hA : ∀ s : M → ℝ, ‖s‖ ≤ h → ‖A s‖ ≤ δ)
    (hdiam : ∀ y s s', ‖s‖ ≤ h → ‖s'‖ ≤ h → y + A s ∈ E → y + A s' ∈ E → ‖s - s'‖ ≤ ε) :
    Measure.pi (fun _ : P => unif) E ≤
      ENNReal.ofReal ((ε / h) ^ Fintype.card M * (1 + δ) ^ Fintype.card P) := by
  have hmain := volume_mul_le_of_diam E hE hEc A hh.le hε hδ hA hdiam
  have hvol : volume E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (hEc.trans fun y hy =>
      mem_closedBall_zero_iff.2 (norm_le_one_of_mem_unitCube hy)))
    rw [Real.volume_pi_closedBall _ zero_le_one]
    exact ENNReal.ofReal_ne_top
  rw [pi_unif_eq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE,
    inter_eq_left.2 hEc]
  have h2h : (0 : ℝ) < (2 * h) ^ Fintype.card M := by positivity
  rw [← ENNReal.ofReal_toReal hvol] at hmain ⊢
  rw [← ENNReal.ofReal_mul h2h.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  have h2 : ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card P = ENNReal.ofReal ((2⁻¹ : ℝ) ^ Fintype.card P) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set v := (volume E).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have e1 : (2 * ε) ^ Fintype.card M = (2 * h) ^ Fintype.card M * (ε / h) ^ Fintype.card M := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : (2 * (1 + δ)) ^ Fintype.card P = 2 ^ Fintype.card P * (1 + δ) ^ Fintype.card P :=
    mul_pow _ _ _
  rw [e1, e2] at hmain
  have hv' : v ≤ (ε / h) ^ Fintype.card M * (2 ^ Fintype.card P * (1 + δ) ^ Fintype.card P) := by
    rw [mul_assoc] at hmain
    exact le_of_mul_le_mul_left hmain h2h
  calc (2⁻¹ : ℝ) ^ Fintype.card P * v
      ≤ (2⁻¹ : ℝ) ^ Fintype.card P *
          ((ε / h) ^ Fintype.card M * (2 ^ Fintype.card P * (1 + δ) ^ Fintype.card P)) :=
        mul_le_mul_of_nonneg_left hv' (by positivity)
    _ = (ε / h) ^ Fintype.card M * (1 + δ) ^ Fintype.card P := by
        rw [show (2⁻¹ : ℝ) ^ Fintype.card P *
            ((ε / h) ^ Fintype.card M * (2 ^ Fintype.card P * (1 + δ) ^ Fintype.card P)) =
            ((2⁻¹ : ℝ) * 2) ^ Fintype.card P * ((ε / h) ^ Fintype.card M *
              (1 + δ) ^ Fintype.card P) by rw [mul_pow]; ring]
        norm_num

def dirMap {ι : Type*} (S : Finset ι) (v : M → ι → ℝ) : (M → ℝ) →L[ℝ] (↥(S : Set ι) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s i => ∑ j, s j * v j i
      map_add' := fun s s' => by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c s => by
        funext i
        simp [Finset.mul_sum, mul_assoc] }

theorem dirMap_apply {ι : Type*} (S : Finset ι) (v : M → ι → ℝ) (s : M → ℝ)
    (i : ↥(S : Set ι)) : dirMap S v s i = ∑ j, s j * v j i := rfl

theorem infinitePi_le_of_diam {ι : Type*} [Countable ι] [DecidableEq ι] (S : Finset ι)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (hEc : ∀ y ∈ E, ∀ i, |y i| ≤ 1)
    (v : M → ι → ℝ) (hv : ∀ j i, i ∉ S → v j i = 0) {h ε δ : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hA : ∀ s : M → ℝ, ‖s‖ ≤ h → ∀ i, |∑ j, s j * v j i| ≤ δ)
    (hdiam : ∀ (y : ι → ℝ) (s s' : M → ℝ), ‖s‖ ≤ h → ‖s'‖ ≤ h →
      (y + fun i => ∑ j, s j * v j i) ∈ E → (y + fun i => ∑ j, s' j * v j i) ∈ E →
        ‖s - s'‖ ≤ ε) :
    Measure.infinitePi (fun _ : ι => unif) E ≤
      ENNReal.ofReal ((ε / h) ^ Fintype.card M * (1 + δ) ^ S.card) := by
  refine infinitePi_le_of_slice S hE fun x => ?_
  set mg : (↥(S : Set ι) → ℝ) → ι → ℝ :=
    fun u i => if hi : i ∈ (S : Set ι) then u ⟨i, hi⟩ else x i with hmg
  have hmgm : Measurable mg := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ (S : Set ι)
    · simp only [hmg, hi, dite_true]
      exact measurable_pi_apply _
    · simp only [hmg, hi, dite_false]
      exact measurable_const
  have hadd : ∀ (u : ↥(S : Set ι) → ℝ) (s : M → ℝ),
      mg (u + dirMap S v s) = mg u + fun i => ∑ j, s j * v j i := by
    intro u s
    funext i
    by_cases hi : i ∈ S
    · simp only [hmg, Pi.add_apply, Finset.mem_coe, hi, dite_true]
      rfl
    · have : ∀ j, v j i = 0 := fun j => hv j i hi
      simp [hmg, hi, this]
  have hcard : Fintype.card ↥(S : Set ι) = S.card := by simp
  rw [← hcard]
  refine pi_unif_le_of_diam _ (hE.preimage hmgm) ?_ (dirMap S v) hh hε hδ ?_ ?_
  · intro u hu i _
    have := hEc _ hu i
    simp only [hmg, i.2, dite_true, Subtype.coe_eta] at this
    exact abs_le.1 this
  · intro s hs
    refine (pi_norm_le_iff_of_nonneg hδ).2 fun i => ?_
    rw [Real.norm_eq_abs, dirMap_apply]
    exact hA s hs i
  · intro u s s' hs hs' h1 h2
    have h1' : mg (u + dirMap S v s) ∈ E := h1
    have h2' : mg (u + dirMap S v s') ∈ E := h2
    rw [hadd] at h1' h2'
    exact hdiam (mg u) s s' hs hs' h1' h2'

end Selberg
