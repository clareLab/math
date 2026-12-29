module

public import B0182.HostKra.DualHull
public import B0182.HostKra.Seminorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate ENNReal

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [MeasurableConstVAdd Γ X]

def IsDualLimit (μ : Measure X) (H : AddSubgroup Γ) [Fintype H] (s : ℕ) (u : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a ∈ convexHull ℝ (dualFunctions (X := X) H s),
    eLpNorm (u - a) 2 μ < ENNReal.ofReal ε

variable {μ : Measure X}

omit [MeasurableConstVAdd Γ X] in
theorem isDualLimit_of_mem {H : AddSubgroup Γ} [Fintype H] {s : ℕ} {a : X → ℂ}
    (ha : a ∈ convexHull ℝ (dualFunctions (X := X) H s)) : IsDualLimit μ H s a :=
  fun ε hε => ⟨a, ha, by simpa using hε⟩

omit [MeasurableConstVAdd Γ X] in
theorem isDualLimit_one (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    IsDualLimit μ H s fun _ => 1 :=
  isDualLimit_of_mem (subset_convexHull ℝ _ (one_mem_dualFunctions H s))

theorem IsDualLimit.anti {H K : AddSubgroup Γ} [Fintype H] [Fintype K] (hHK : H ≤ K) {s : ℕ}
    {u : X → ℂ} (hu : IsDualLimit μ K s u) : IsDualLimit μ H s u := fun ε hε => by
  obtain ⟨a, ha, h⟩ := hu ε hε
  exact ⟨a, convexHull_dualFunctions_anti hHK s ha, h⟩

theorem IsDualLimit.conj {H : AddSubgroup Γ} [Fintype H] {s : ℕ} {u : X → ℂ}
    (hum : Measurable u) (hu : IsDualLimit μ H s u) :
    IsDualLimit μ H s fun x => conj (u x) := fun ε hε => by
  obtain ⟨a, ha, h⟩ := hu ε hε
  refine ⟨_, conj_mem_convexHull_dualFunctions H s ha, ?_⟩
  have ham : Measurable a := (convexHull_dualFunctions_subset H s ha).1
  have hc := Complex.continuous_conj.measurable
  have hm : Measurable ((fun x => conj (u x)) - fun x => conj (a x)) :=
    (hc.comp hum).sub (hc.comp ham)
  rw [eLpNorm_congr_norm_ae (g := u - a) hm.aestronglyMeasurable
    (hum.sub ham).aestronglyMeasurable (ae_of_all _ fun x => by simp [← map_sub])]
  exact h

theorem IsDualLimit.vadd [VAddInvariantMeasure Γ X μ] {H : AddSubgroup Γ} [Fintype H] {s : ℕ}
    {u : X → ℂ} (hum : Measurable u) (hu : IsDualLimit μ H s u) (γ : Γ) :
    IsDualLimit μ H s fun x => u (γ +ᵥ x) := fun ε hε => by
  obtain ⟨a, ha, h⟩ := hu ε hε
  refine ⟨_, vadd_mem_convexHull_dualFunctions H s γ ha, ?_⟩
  have ham : Measurable a := (convexHull_dualFunctions_subset H s ha).1
  have e := eLpNorm_comp_measurePreserving (p := 2) (hum.sub ham).aestronglyMeasurable
    (measurePreserving_vadd γ μ)
  rw [← e] at h
  exact h

theorem IsDualLimit.mul {H : AddSubgroup Γ} [Fintype H] {s : ℕ} {u u' : X → ℂ}
    (hu1 : u ∈ unitBallFunctions X) (hu'1 : u' ∈ unitBallFunctions X)
    (hu : IsDualLimit μ H s u) (hu' : IsDualLimit μ H s u') :
    IsDualLimit μ H s (u * u') := fun ε hε => by
  obtain ⟨a, ha, h⟩ := hu (ε / 2) (by positivity)
  obtain ⟨a', ha', h'⟩ := hu' (ε / 2) (by positivity)
  refine ⟨a * a', mul_mem_convexHull_dualFunctions H s ha ha', ?_⟩
  have ha1 := convexHull_dualFunctions_subset H s ha
  have ha'1 := convexHull_dualFunctions_subset H s ha'
  have e : u * u' - a * a' = (fun x => u x * (u' x - a' x)) + fun x => (u x - a x) * a' x := by
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    ring
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
  have b1 : eLpNorm (fun x => u x * (u' x - a' x)) 2 μ ≤ eLpNorm (u' - a') 2 μ := by
    refine eLpNorm_mono (hu1.1.mul (hu'1.1.sub ha'1.1)).aestronglyMeasurable fun x => ?_
    rw [norm_mul, Pi.sub_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu1.2 x)
  have b2 : eLpNorm (fun x => (u x - a x) * a' x) 2 μ ≤ eLpNorm (u - a) 2 μ := by
    refine eLpNorm_mono ((hu1.1.sub ha1.1).mul ha'1.1).aestronglyMeasurable fun x => ?_
    rw [norm_mul, Pi.sub_apply]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha'1.2 x)
  calc eLpNorm (fun x => u x * (u' x - a' x)) 2 μ + eLpNorm (fun x => (u x - a x) * a' x) 2 μ
      ≤ eLpNorm (u' - a') 2 μ + eLpNorm (u - a) 2 μ := add_le_add b1 b2
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h' h
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem IsDualLimit.prod {H : AddSubgroup Γ} [Fintype H] {s : ℕ} {ι : Type*} (S : Finset ι)
    {u : ι → X → ℂ} (hu1 : ∀ i ∈ S, u i ∈ unitBallFunctions X)
    (hu : ∀ i ∈ S, IsDualLimit μ H s (u i)) :
    IsDualLimit μ H s (fun x => ∏ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isDualLimit_one (μ := μ) H s
  | insert j S hj ih =>
    have hS1 : (fun x => ∏ i ∈ S, u i x) ∈ unitBallFunctions X :=
      ⟨Finset.measurable_prod _ fun i hi => (hu1 i (mem_insert_of_mem hi)).1, fun x => by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun i hi => (hu1 i (mem_insert_of_mem hi)).2 x⟩
    have e : (fun x => ∏ i ∈ insert j S, u i x) = u j * fun x => ∏ i ∈ S, u i x := by
      funext x
      rw [prod_insert hj, Pi.mul_apply]
    rw [e]
    exact IsDualLimit.mul (hu1 j (mem_insert_self j S)) hS1 (hu j (mem_insert_self j S))
      (ih (fun i hi => hu1 i (mem_insert_of_mem hi)) fun i hi => hu i (mem_insert_of_mem hi))

theorem norm_integral_mul_le_of_eLpNorm_lt [IsProbabilityMeasure μ] {w g : X → ℂ}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C) (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {ε : ℝ} (hgε : eLpNorm g 2 μ < ENNReal.ofReal ε) :
    ‖∫ x, w x * g x ∂μ‖ ≤ C * ε := by
  have hgi : Integrable g μ := integrable_of_bound hg hB
  have h1 : ∫ x, ‖g x‖ ∂μ < ε := by
    rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm]
    · exact ENNReal.toReal_lt_of_lt_ofReal
        ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans_lt hgε)
    · exact hg.aestronglyMeasurable
  calc ‖∫ x, w x * g x ∂μ‖ ≤ ∫ x, ‖w x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖g x‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          (hgi.norm.const_mul C) (ae_of_all _ fun x => ?_)
        show ‖w x * g x‖ ≤ C * ‖g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    _ = C * ∫ x, ‖g x‖ ∂μ := integral_const_mul _ _
    _ ≤ C * ε := mul_le_mul_of_nonneg_left h1.le hC0

variable [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ X μ]

theorem IsDualLimit.norm_integral_mul_pow_le {H : AddSubgroup Γ} [Fintype H] {t : ℕ}
    {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) {u : X → ℂ}
    (hu1 : u ∈ unitBallFunctions X) (hu : IsDualLimit μ H (t + 1) u) :
    ‖∫ x, w x * u x ∂μ‖ ^ 2 ^ (t + 1) ≤ Statements.cubeAverage μ H (t + 1) w := by
  set N : ℕ := 2 ^ (t + 1) with hN
  have hN0 : N ≠ 0 := by positivity
  set c := Statements.cubeAverage μ H (t + 1) w with hc
  classical
  have hc0 : 0 ≤ c := cubeAverage_nonneg H t hw hC
  set c' : ℝ := c ^ ((N : ℝ))⁻¹ with hc'
  have hc'0 : 0 ≤ c' := Real.rpow_nonneg hc0 _
  have hc'N : c' ^ N = c := Real.rpow_inv_natCast_pow hc0 hN0
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC'w : ∀ x, ‖w x‖ ≤ C' := fun x => (hC x).trans (le_max_left _ _)
  have hint : ∀ b ∈ unitBallFunctions X, Integrable (fun x => w x * b x) μ := fun b hb =>
    integrable_of_bound (hw.mul hb.1) (C := C' * 1) fun x => by
      rw [norm_mul]
      exact mul_le_mul (hC'w x) (hb.2 x) (norm_nonneg _) hC'0
  have key : ∀ ε : ℝ, 0 < ε → ‖∫ x, w x * u x ∂μ‖ ≤ c' + C' * ε := by
    intro ε hε
    obtain ⟨a, ha, haε⟩ := hu ε hε
    have ha1 := convexHull_dualFunctions_subset H (t + 1) ha
    have hA : ‖∫ x, w x * a x ∂μ‖ ≤ c' := by
      have h := norm_integral_mul_le_of_mem_convexHull (μ := μ) H hw hC ha
      rw [← hc, ← hc'N] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc'0 hN0).1 h
    have hD : ‖∫ x, w x * (u - a) x ∂μ‖ ≤ C' * ε :=
      norm_integral_mul_le_of_eLpNorm_lt hC'0 hC'w (hu1.1.sub ha1.1) (B := 2)
        (fun x => (norm_sub_le _ _).trans (by linarith [hu1.2 x, ha1.2 x])) haε
    have e : ∫ x, w x * u x ∂μ = ∫ x, w x * a x ∂μ + ∫ x, w x * (u - a) x ∂μ := by
      rw [← integral_add (hint a ha1) ?_]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.sub_apply]
        ring
      · exact integrable_of_bound (hw.mul (hu1.1.sub ha1.1)) (C := C' * 2) fun x => by
          rw [norm_mul]
          exact mul_le_mul (hC'w x) ((norm_sub_le _ _).trans (by linarith [hu1.2 x, ha1.2 x]))
            (norm_nonneg _) hC'0
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hA hD)
  have hle : ‖∫ x, w x * u x ∂μ‖ ≤ c' := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (ε / (C' + 1)) (by positivity)
    refine h.trans (add_le_add le_rfl ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [← hc'N]
  exact pow_le_pow_left₀ (norm_nonneg _) hle N

theorem norm_integral_mul_pow_le_ghkPow (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {t : ℕ} {w : X → ℂ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) {u : X → ℂ} (hu1 : u ∈ unitBallFunctions X)
    (hu : ∀ n, IsDualLimit μ (E n) (t + 1) u) :
    ‖∫ x, w x * u x ∂μ‖ ^ 2 ^ (t + 1) ≤ Statements.ghkPow (Γ := Γ) μ (t + 1) w :=
  ge_of_tendsto (tendsto_cubeAverage_ghkPow E hE hcover t hw hC)
    (Eventually.of_forall fun n => (hu n).norm_integral_mul_pow_le hw hC hu1)

theorem integral_mul_eq_zero_of_ghkPow_eq_zero (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {t : ℕ} {w : X → ℂ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) (hw0 : Statements.ghkPow (Γ := Γ) μ (t + 1) w = 0)
    {u : X → ℂ} (hu1 : u ∈ unitBallFunctions X) (hu : ∀ n, IsDualLimit μ (E n) (t + 1) u) :
    ∫ x, w x * u x ∂μ = 0 := by
  have h := norm_integral_mul_pow_le_ghkPow E hE hcover hw hC hu1 hu
  rw [hw0] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff (by positivity) |>.1
    (le_antisymm h (by positivity)))

end B0182
