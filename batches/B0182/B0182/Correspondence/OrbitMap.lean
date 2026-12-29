module

public import B0182.HostKra.DualMinimal
public import B0182.HostKra.Factor
public import B0182.HostKra.Order
public import B0182.Correspondence.Limit

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ComplexConjugate ENNReal

attribute [local instance] shiftAction

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [MeasurableConstVAdd Γ X]

noncomputable def orbitMap (u : X → ℂ) (x : X) : Γ → closedBall (0 : ℂ) 1 := fun γ =>
  ⟨radialRetraction (u (γ +ᵥ x)), mem_closedBall_zero_iff.2 (norm_radialRetraction_le _)⟩

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem orbitMap_vadd (u : X → ℂ) (γ : Γ) (x : X) :
    orbitMap u (γ +ᵥ x) = γ +ᵥ orbitMap (Γ := Γ) u x := by
  funext δ
  change orbitMap u (γ +ᵥ x) δ = orbitMap u x (δ + γ)
  simp only [orbitMap, vadd_vadd]

theorem measurable_orbitMap {u : X → ℂ} (hu : Measurable u) :
    Measurable (orbitMap (Γ := Γ) u) :=
  measurable_pi_iff.2 fun γ => (continuous_radialRetraction.measurable.comp
    (hu.comp (measurable_const_vadd γ))).subtype_mk

omit [MeasurableConstVAdd Γ X] in
theorem coe_orbitMap_apply {u : X → ℂ} (hu1 : u ∈ unitBallFunctions X) (x : X) (γ : Γ) :
    (orbitMap u x γ : ℂ) = u (γ +ᵥ x) :=
  radialRetraction_of_norm_le (hu1.2 _)

section Span

variable (μ : Measure X) (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (s : ℕ)

def dualLimitFunctions : Set (X → ℂ) :=
  {M | M ∈ unitBallFunctions X ∧ ∀ n, IsDualLimit μ (E n) s M}

variable {μ E s}

theorem mul_mem_dualLimitFunctions {M M' : X → ℂ} (hM : M ∈ dualLimitFunctions μ E s)
    (hM' : M' ∈ dualLimitFunctions μ E s) : M * M' ∈ dualLimitFunctions μ E s := by
  refine ⟨⟨hM.1.1.mul hM'.1.1, fun x => ?_⟩, fun n => (hM.2 n).mul hM.1 hM'.1 (hM'.2 n)⟩
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_mul (hM.1.2 x) (hM'.1.2 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem conj_mem_dualLimitFunctions {M : X → ℂ} (hM : M ∈ dualLimitFunctions μ E s) :
    (fun x => conj (M x)) ∈ dualLimitFunctions μ E s :=
  ⟨conj_mem_unitBallFunctions hM.1, fun n => (hM.2 n).conj hM.1.1⟩

omit [MeasurableConstVAdd Γ X] in
theorem one_mem_dualLimitFunctions : (fun _ => (1 : ℂ)) ∈ dualLimitFunctions μ E s :=
  ⟨⟨measurable_const, fun _ => by simp⟩, fun n => isDualLimit_one (E n) s⟩

theorem mul_mem_span_dualLimitFunctions {F F' : X → ℂ}
    (hF : F ∈ Submodule.span ℂ (dualLimitFunctions μ E s))
    (hF' : F' ∈ Submodule.span ℂ (dualLimitFunctions μ E s)) :
    F * F' ∈ Submodule.span ℂ (dualLimitFunctions μ E s) := by
  induction hF using Submodule.span_induction with
  | mem M hM =>
    induction hF' using Submodule.span_induction with
    | mem M' hM' => exact Submodule.subset_span (mul_mem_dualLimitFunctions hM hM')
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem conj_mem_span_dualLimitFunctions {F : X → ℂ}
    (hF : F ∈ Submodule.span ℂ (dualLimitFunctions μ E s)) :
    (fun x => conj (F x)) ∈ Submodule.span ℂ (dualLimitFunctions μ E s) := by
  induction hF using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (conj_mem_dualLimitFunctions hM)
  | zero =>
    convert Submodule.zero_mem (Submodule.span ℂ (dualLimitFunctions μ E s)) using 1
    funext x
    simp
  | add a b _ _ ha hb =>
    have e : (fun x => conj ((a + b) x)) = (fun x => conj (a x)) + fun x => conj (b x) := by
      funext x
      simp
    rw [e]
    exact add_mem ha hb
  | smul c a _ ha =>
    have e : (fun x => conj ((c • a) x)) = conj c • fun x => conj (a x) := by
      funext x
      simp
    rw [e]
    exact Submodule.smul_mem _ _ ha

omit [MeasurableConstVAdd Γ X] in
theorem measurable_bound_of_mem_span {F : X → ℂ}
    (hF : F ∈ Submodule.span ℂ (dualLimitFunctions μ E s)) :
    Measurable F ∧ ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by
  induction hF using Submodule.span_induction with
  | mem M hM => exact ⟨hM.1.1, 1, hM.1.2⟩
  | zero => exact ⟨measurable_const, 0, fun _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ham, Ca, hCa⟩ := ha
    obtain ⟨hbm, Cb, hCb⟩ := hb
    exact ⟨ham.add hbm, Ca + Cb, fun x => (norm_add_le _ _).trans (add_le_add (hCa x) (hCb x))⟩
  | smul c a _ ha =>
    obtain ⟨ham, Ca, hCa⟩ := ha
    refine ⟨ham.const_smul c, ‖c‖ * Ca, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hCa x) (norm_nonneg _)

variable [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ X μ]

theorem integral_mul_eq_zero_of_mem_span (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
    {t : ℕ} {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C)
    (hw0 : Statements.ghkPow (Γ := Γ) μ (t + 1) w = 0) {F : X → ℂ}
    (hF : F ∈ Submodule.span ℂ (dualLimitFunctions μ E (t + 1))) :
    ∫ x, w x * F x ∂μ = 0 := by
  have hint : ∀ G : X → ℂ, Measurable G → (∃ B : ℝ, ∀ x, ‖G x‖ ≤ B) →
      Integrable (fun x => w x * G x) μ := fun G hG ⟨B, hB⟩ =>
    integrable_of_bound (hw.mul hG) (C := max C 0 * B) fun x => by
      rw [norm_mul]
      exact mul_le_mul ((hC x).trans (le_max_left _ _)) (hB x) (norm_nonneg _)
        (le_max_right _ _)
  induction hF using Submodule.span_induction with
  | mem M hM => exact integral_mul_eq_zero_of_ghkPow_eq_zero E hE hcover hw hC hw0 hM.1 hM.2
  | zero => simp
  | add a b ha' hb' ha hb =>
    obtain ⟨ham, hab⟩ := measurable_bound_of_mem_span ha'
    obtain ⟨hbm, hbb⟩ := measurable_bound_of_mem_span hb'
    have e : (fun x => w x * (a + b) x) = fun x => w x * a x + w x * b x := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [e, integral_add (hint a ham hab) (hint b hbm hbb), ha, hb, add_zero]
  | smul c a _ ha =>
    have e : (fun x => w x * (c • a) x) = fun x => c * (w x * a x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, integral_const_mul, ha, mul_zero]

end Span

end B0182
