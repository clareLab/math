module

public import B0135.Entropy.Patterns
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

namespace B0135

open MeasureTheory Finset

variable {Γ A : Type*}

open Classical in
noncomputable def extendPattern [Nonempty A] (W : Finset Γ) (b : W → A) : Γ → A :=
  fun h => if hh : h ∈ W then b ⟨h, hh⟩ else Classical.arbitrary A

theorem extendPattern_restrictPattern [Nonempty A] (W : Finset Γ) (x : Γ → A) :
    ∀ w ∈ W, extendPattern W (restrictPattern W x) w = x w := by
  intro w hw
  rw [extendPattern, dite_eq_left hw]
  rfl

theorem apply_extendPattern_restrictPattern [Nonempty A] {W : Finset Γ}
    {F : (Γ → A) → ℝ} (hF : ∀ x y, (∀ w ∈ W, x w = y w) → F x = F y) (x : Γ → A) :
    F (extendPattern W (restrictPattern W x)) = F x :=
  hF _ _ (extendPattern_restrictPattern W x)

theorem measurable_restrictPattern [MeasurableSpace A] (W : Finset Γ) :
    Measurable (restrictPattern W : (Γ → A) → W → A) :=
  measurable_pi_iff.2 fun w => measurable_pi_apply (w : Γ)

theorem integral_eq_sum_patterns [DecidableEq Γ] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (μ : Measure (Γ → A)) [IsProbabilityMeasure μ] (W : Finset Γ)
    {F : (Γ → A) → ℝ} (hF : ∀ x y, (∀ w ∈ W, x w = y w) → F x = F y) :
    ∫ x, F x ∂μ = ∑ b : W → A, (μ (cylinder W b)).toReal * F (extendPattern W b) := by
  have h1 : ∫ x, F x ∂μ = ∫ b, F (extendPattern W b) ∂(μ.map (restrictPattern W)) := by
    rw [integral_map (measurable_restrictPattern W).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (apply_extendPattern_restrictPattern hF x).symm)
  rw [h1, integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (measurable_restrictPattern W)
    (MeasurableSet.singleton b)]
  congr 3
  ext x
  simp [mem_cylinder_iff]

theorem sum_eq_sum_patterns [DecidableEq Γ] [Group Γ] [Fintype A] [Nonempty A] {V : Type*}
    [Fintype V] [MulAction Γ V] (φ : V → A) (W : Finset Γ) {F : (Γ → A) → ℝ}
    (hF : ∀ x y, (∀ w ∈ W, x w = y w) → F x = F y) :
    ∑ v, F (nameOn φ v) =
      ∑ b : W → A, ({v | nameOn φ v ∈ cylinder W b}.ncard : ℝ) * F (extendPattern W b) := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset V) (fun v => restrictPattern W (nameOn φ v))]
  refine sum_congr rfl fun b _ => ?_
  have hfib : ∀ v ∈ (Finset.univ : Finset V).filter
      (fun v => restrictPattern W (nameOn φ v) = b), F (nameOn φ v) = F (extendPattern W b) := by
    intro v hv
    rw [(Finset.mem_filter.1 hv).2.symm, apply_extendPattern_restrictPattern hF]
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, ncard_setOf_eq_card_filter]
  congr 3
  ext v
  simp [mem_cylinder_iff]

theorem abs_average_sub_integral_le [DecidableEq Γ] [Group Γ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (μ : Measure (Γ → A))
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] [Nonempty V] [MulAction Γ V] (W : Finset Γ)
    {ε : ℝ} {φ : V → A} (hφ : φ ∈ measureMicrostatesOn V μ W ε) {F : (Γ → A) → ℝ}
    (hF : ∀ x y, (∀ w ∈ W, x w = y w) → F x = F y) (hF1 : ∀ x, |F x| ≤ 1) :
    |(∑ v, F (nameOn φ v)) / Fintype.card V - ∫ x, F x ∂μ| ≤
      Fintype.card (W → A) * ε := by
  rw [sum_eq_sum_patterns φ W hF, integral_eq_sum_patterns μ W hF, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hV : (Nat.card V : ℝ) = Fintype.card V := by rw [Nat.card_eq_fintype_card]
  calc ∑ b : W → A, |({v | nameOn φ v ∈ cylinder W b}.ncard : ℝ) * F (extendPattern W b) /
        Fintype.card V - (μ (cylinder W b)).toReal * F (extendPattern W b)|
      ≤ ∑ _b : W → A, ε := by
        refine sum_le_sum fun b _ => ?_
        have h := hφ b
        unfold frequencyOn at h
        rw [hV] at h
        rw [mul_div_right_comm, ← sub_mul, abs_mul]
        have h0 : 0 ≤ ε := (abs_nonneg _).trans h.le
        calc |({v | nameOn φ v ∈ cylinder W b}.ncard : ℝ) / Fintype.card V -
              (μ (cylinder W b)).toReal| * |F (extendPattern W b)|
            ≤ ε * 1 := mul_le_mul h.le (hF1 _) (abs_nonneg _) h0
          _ = ε := mul_one ε
    _ = Fintype.card (W → A) * ε := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem nameOn_smul {Γ V A : Type*} [Group Γ] [MulAction Γ V] (φ : V → A) (k : Γ) (x : V) :
    nameOn φ (k • x) = shift k (nameOn φ x) := by
  funext g
  simp [nameOn, shift, mul_inv_rev, mul_smul]

theorem sum_shift_nameOn {Γ V A : Type*} [Group Γ] [MulAction Γ V] [Fintype V] (φ : V → A)
    (F : (Γ → A) → ℝ) (k : Γ) : ∑ x, F (shift k (nameOn φ x)) = ∑ x, F (nameOn φ x) := by
  simp_rw [← nameOn_smul]
  exact Fintype.sum_equiv (MulAction.toPerm k) _ _ fun x => rfl

noncomputable def cylinderIndicator {Γ A : Type*} (W : Finset Γ) (a : W → A) :
    (Γ → A) → ℝ :=
  (cylinder W a).indicator fun _ => 1

open Classical in
theorem cylinderIndicator_apply {Γ A : Type*} (W : Finset Γ) (a : W → A) (x : Γ → A) :
    cylinderIndicator W a x = if x ∈ cylinder W a then 1 else 0 := by
  unfold cylinderIndicator
  by_cases hx : x ∈ cylinder W a <;> simp [hx]

theorem frequencyOn_eq_sum_div {Γ V A : Type*} [Group Γ] [MulAction Γ V] [Fintype V]
    (φ : V → A) (W : Finset Γ) (a : W → A) :
    frequencyOn φ W a = (∑ x, cylinderIndicator W a (nameOn φ x)) / Fintype.card V := by
  classical
  unfold frequencyOn
  rw [ncard_setOf_eq_card_filter, Finset.natCast_card_filter, Nat.card_eq_fintype_card]
  simp only [cylinderIndicator_apply]

end B0135
