module

public import B0182.HostKra.Seminorm
public import B0057.Gowers.Phase
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

theorem norm_expect_mul_conj_pow_le_gowersAvg {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (f : G → ℂ) (P : G → UnitAddCircle)
    (hP : B0057.Statements.IsNonclassicalPoly s P) :
    ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ^ 2 ^ (s + 1) ≤
      (B0057.gowersAvg (s + 1) f).re := by
  set g : G → ℂ := fun x => f x * conj (AddCircle.toCircle (P x) : ℂ) with hg
  let F : (Fin (s + 1) → Bool) → G → ℂ := fun ω => if ω = fun _ => false then g else fun _ => 1
  have hF : ∀ ω, ω ≠ (fun _ => false) → ∀ x, ‖F ω x‖ ≤ 1 := by
    intro ω hω x
    simp [F, hω]
  have hin : B0057.gowersInner (s + 1) F = 𝔼 x, g x := by
    simp only [B0057.gowersInner, B0057.cubeProduct]
    refine Finset.expect_congr rfl fun x _ => ?_
    have : ∀ h : Fin (s + 1) → G, ∏ ω, B0057.conjPow #{i | ω i}
        (F ω (x + B0057.cubeSum ω h)) = g x := by
      intro h
      rw [prod_eq_single (fun _ => false)]
      · simp [F, B0057.cubeSum, B0057.conjPow_zero]
      · intro ω _ hω
        simp [F, hω, B0057.conjPow]
      · intro h'
        exact absurd (mem_univ _) h'
    simp only [this, Fintype.expect_const]
  have key := B0057.norm_gowersInner_pow_le s (fun _ => false) F hF
  rw [hin] at key
  have hFω : F (fun _ => false) = g := by simp [F]
  rw [hFω, hg, B0057.gowersAvg_mul_conj_toCircle f P hP,
    B0057.norm_gowersAvg (Nat.le_add_left 1 s)] at key
  exact key

theorem measurable_toCircle_comp {X : Type*} [MeasurableSpace X] {P : X → UnitAddCircle}
    (hP : Measurable P) : Measurable fun x => (AddCircle.toCircle (P x) : ℂ) :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp hP

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem gowersAvg_eq_expect_cubeProduct (H : AddSubgroup Γ) [Fintype H] (s : ℕ) (f : X → ℂ)
    (x : X) :
    B0057.gowersAvg s (fun y : H => f ((y : Γ) +ᵥ x)) =
      𝔼 y : H, 𝔼 h : Fin s → H, cubeProduct f (fun i => (h i : Γ)) ((y : Γ) +ᵥ x) := by
  simp only [B0057.gowersAvg, B0057.gowersInner,
    B0057.cubeProduct, cubeProduct, B0057.conjPow]
  refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun h _ => ?_
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 2
  rw [vadd_vadd]
  congr 1
  rw [show ((y + B0057.cubeSum ω h : H) : Γ) =
    H.subtype (y + B0057.cubeSum ω h) from rfl, map_add,
    B0057.cubeSum, map_sum, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  split_ifs <;> simp

theorem cubeAverage_eq_integral_gowersAvg [IsFiniteMeasure μ] (H : AddSubgroup Γ) [Fintype H]
    (s : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Statements.cubeAverage μ H s f =
      ∫ x, (B0057.gowersAvg s fun y : H => f ((y : Γ) +ᵥ x)).re ∂μ := by
  have hm : ∀ (h : Fin s → H) (y : Γ),
      Measurable fun x => cubeProduct f (fun i => (h i : Γ)) (y +ᵥ x) := fun h y =>
    (measurable_cubeProduct hf _).comp (measurable_const_vadd y)
  have hi : ∀ (h : Fin s → H) (y : Γ),
      Integrable (fun x => cubeProduct f (fun i => (h i : Γ)) (y +ᵥ x)) μ := fun h y =>
    integrable_of_bound (hm h y) fun x => norm_cubeProduct_le hC _ _
  have hint : Integrable (fun x => 𝔼 y : H, 𝔼 h : Fin s → H,
      cubeProduct f (fun i => (h i : Γ)) ((y : Γ) +ᵥ x)) μ :=
    integrable_expect _ _ fun y _ => integrable_expect _ _ fun h _ => hi h y
  simp_rw [gowersAvg_eq_expect_cubeProduct]
  have hre := integral_re (𝕜 := ℂ) hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_expect (univ : Finset H) _ fun y _ =>
    integrable_expect univ _ fun h _ => hi h (y : Γ)]
  have inner : ∀ y : H, ∫ x, 𝔼 h : Fin s → H, cubeProduct f (fun i => (h i : Γ)) ((y : Γ) +ᵥ x) ∂μ =
      𝔼 h : Fin s → H, ∫ x, cubeProduct f (fun i => (h i : Γ)) x ∂μ := by
    intro y
    rw [integral_expect _ _ fun h _ => hi h y]
    refine Finset.expect_congr rfl fun h _ => ?_
    exact integral_vadd_eq_self (μ := μ) (fun x => cubeProduct f (fun i => (h i : Γ)) x)
  simp_rw [inner]
  rw [expect_const univ_nonempty]
  rfl

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem coe_add_sum_vadd (H : AddSubgroup Γ) {ι : Type*} (y : H) (S : Finset ι) (h : ι → H)
    (x : X) : ((y + ∑ i ∈ S, h i : H) : Γ) +ᵥ x = (∑ i ∈ S, (h i : Γ)) +ᵥ ((y : Γ) +ᵥ x) := by
  rw [vadd_vadd]
  congr 1
  rw [show ((y + ∑ i ∈ S, h i : H) : Γ) = H.subtype (y + ∑ i ∈ S, h i) from rfl, map_add,
    map_sum, add_comm]
  rfl

theorem ae_isNonclassicalPoly (H : AddSubgroup Γ) [Fintype H] {k : ℕ} {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ k P) :
    ∀ᵐ x ∂μ, B0057.Statements.IsNonclassicalPoly k
      fun y : H => P ((y : Γ) +ᵥ x) := by
  simp only [B0057.Statements.IsNonclassicalPoly]
  refine ae_all_iff.2 fun h => ae_all_iff.2 fun y => ?_
  have := (measurePreserving_vadd (y : Γ) μ).quasiMeasurePreserving.ae
    (hP.2 fun i => (h i : Γ))
  filter_upwards [this] with x hx
  unfold B0057.Statements.cubeDiff
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) hx
  simp only [coe_add_sum_vadd]

theorem norm_integral_mul_conj_pow_le_cubeAverage [IsProbabilityMeasure μ] (H : AddSubgroup Γ)
    [Fintype H] {k : ℕ} {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {P : X → UnitAddCircle} (hP : Statements.IsPolynomial Γ μ k P) :
    ‖∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ‖ ^ 2 ^ (k + 1) ≤
      Statements.cubeAverage μ H (k + 1) f := by
  set g : X → ℂ := fun x => f x * conj (AddCircle.toCircle (P x) : ℂ) with hg
  have hgm : Measurable g :=
    hf.mul (Complex.continuous_conj.measurable.comp (measurable_toCircle_comp hP.1))
  have hgC : ∀ x, ‖g x‖ ≤ C := by
    intro x
    rw [hg, norm_mul, Complex.norm_conj, B0057.norm_toCircle, mul_one]
    exact hC x
  set N : ℕ := 2 ^ (k + 1) with hN
  set A : X → ℂ := orbitAverage H g with hA
  have hAm : Measurable A := measurable_orbitAverage H hgm
  have hAC : ∀ x, ‖A x‖ ≤ C := norm_orbitAverage_le H hgC
  set B : X → ℝ := fun x => (B0057.gowersAvg (k + 1)
    fun y : H => f ((y : Γ) +ᵥ x)).re with hB
  have hBm : Measurable B := by
    have e : B = fun x => (𝔼 y : H, 𝔼 h : Fin (k + 1) → H,
        cubeProduct f (fun i => (h i : Γ)) ((y : Γ) +ᵥ x)).re := by
      funext x
      simp only [hB, gowersAvg_eq_expect_cubeProduct]
    rw [e]
    exact Complex.measurable_re.comp (measurable_expect _ fun y => measurable_expect _ fun h =>
      (measurable_cubeProduct hf _).comp (measurable_const_vadd _))
  have hBC : ∀ x, ‖B x‖ ≤ C ^ Fintype.card (Fin (k + 1) → Bool) := by
    intro x
    simp only [hB, gowersAvg_eq_expect_cubeProduct, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_expect_le_expect_norm _ _).trans ?_
    refine (expect_le_expect fun y _ => (norm_expect_le_expect_norm _ _).trans
      (expect_le_expect fun h _ => norm_cubeProduct_le hC _ _)).trans ?_
    simp only [Fintype.expect_const, le_refl]
  have hpt : ∀ᵐ x ∂μ, ‖A x‖ ^ N ≤ B x := by
    filter_upwards [ae_isNonclassicalPoly H hP] with x hx
    exact norm_expect_mul_conj_pow_le_gowersAvg (fun y : H => f ((y : Γ) +ᵥ x))
      (fun y : H => P ((y : Γ) +ᵥ x)) hx
  have hAi : Integrable (fun x => ‖A x‖) μ :=
    integrable_of_bound hAm.norm fun x => by rw [norm_norm]; exact hAC x
  have hANi : Integrable (fun x => ‖A x‖ ^ N) μ :=
    integrable_of_bound (hAm.norm.pow_const N) (C := C ^ N) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAC x) N
  have hBi : Integrable B μ := integrable_of_bound hBm hBC
  have jensen : (∫ x, ‖A x‖ ∂μ) ^ N ≤ ∫ x, ‖A x‖ ^ N ∂μ :=
    (convexOn_pow N).map_integral_le (continuous_pow N).continuousOn isClosed_Ici
      (ae_of_all _ fun x => norm_nonneg (A x)) hAi hANi
  calc ‖∫ x, g x ∂μ‖ ^ N = ‖∫ x, A x ∂μ‖ ^ N := by
        rw [hA, integral_orbitAverage H hgm hgC]
    _ ≤ (∫ x, ‖A x‖ ∂μ) ^ N :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) N
    _ ≤ ∫ x, ‖A x‖ ^ N ∂μ := jensen
    _ ≤ ∫ x, B x ∂μ := integral_mono_ae hANi hBi hpt
    _ = Statements.cubeAverage μ H (k + 1) f :=
        (cubeAverage_eq_integral_gowersAvg H (k + 1) hf hC).symm

end B0182
