module

public import B0182.HostKra.Correlation

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

section Expectation

theorem expect_mul_expect_add {A : Type*} [AddCommGroup A] [Fintype A] (f g : A → ℂ) :
    (𝔼 a, f a) * (𝔼 b, g b) = 𝔼 t, 𝔼 a, f a * g (a + t) := by
  rw [Finset.expect_mul]
  have e : ∀ a, f a * 𝔼 b, g b = 𝔼 t, f a * g (a + t) := fun a => by
    rw [Finset.mul_expect]
    exact (Fintype.expect_equiv (Equiv.addLeft a) _ _ fun t => rfl).symm
  rw [expect_congr rfl fun a _ => e a]
  exact Finset.expect_comm _ _ _

theorem expect_eq_expect_expect_add {A B : Type*} [AddCommGroup A] [Fintype A] [Fintype B]
    [Nonempty B] (ι : B → A) (f : A → ℂ) : 𝔼 a, f a = 𝔼 t, 𝔼 b, f (ι b + t) := by
  rw [Finset.expect_comm]
  have e : ∀ b, 𝔼 t, f (ι b + t) = 𝔼 a, f a := fun b =>
    Fintype.expect_equiv (Equiv.addLeft (ι b)) _ _ fun t => rfl
  rw [expect_congr rfl fun b _ => e b, Fintype.expect_const]

end Expectation

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X]

theorem vadd_sum_ite_add {s : ℕ} (ω : Fin s → Bool) (a b c : Fin s → Γ)
    (hc : ∀ i, c i = a i + b i) (x : X) :
    (∑ i, if ω i then c i else 0) +ᵥ x =
      (∑ i, if ω i then b i else 0) +ᵥ ((∑ i, if ω i then a i else 0) +ᵥ x) := by
  rw [vadd_vadd, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hc i]
  split_ifs <;> simp [add_comm]

noncomputable def dualFunction (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    (G : (Fin s → Bool) → X → ℂ) (x : X) : ℂ :=
  𝔼 h : Fin s → H, ∏ ω ∈ univ.erase (fun _ => false),
    B0057.conjPow #{i | ω i} (G ω ((∑ i, if ω i then (h i : Γ) else 0) +ᵥ x))

theorem norm_dualFunction_le (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    {G : (Fin s → Bool) → X → ℂ} (hG : ∀ ω x, ‖G ω x‖ ≤ 1) (x : X) :
    ‖dualFunction H G x‖ ≤ 1 :=
  B0057.norm_expect_le_one _ fun _ =>
    B0057.norm_prod_le_one _ _ fun ω _ => by
      rw [B0057.norm_conjPow]
      exact hG ω _

theorem conj_dualFunction (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    (G : (Fin s → Bool) → X → ℂ) (x : X) :
    conj (dualFunction H G x) = dualFunction H (fun ω y => conj (G ω y)) x := by
  simp only [dualFunction, conj_expect, map_prod, ← B0057.conjPow_conj]

theorem dualFunction_vadd (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    (G : (Fin s → Bool) → X → ℂ) (γ : Γ) (x : X) :
    dualFunction H G (γ +ᵥ x) = dualFunction H (fun ω y => G ω (γ +ᵥ y)) x := by
  refine expect_congr rfl fun h _ => prod_congr rfl fun ω _ => ?_
  dsimp only
  rw [vadd_vadd, vadd_vadd, add_comm γ]

theorem dualFunction_const_one (H : AddSubgroup Γ) [Fintype H] {s : ℕ} (x : X) :
    dualFunction H (fun (_ : Fin s → Bool) (_ : X) => (1 : ℂ)) x = 1 := by
  have e : ∀ k : ℕ, B0057.conjPow k (1 : ℂ) = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [B0057.conjPow_succ, ih, map_one]
  simp only [dualFunction, e, prod_const_one, Fintype.expect_const]

theorem dualFunction_mul (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    (G G' : (Fin s → Bool) → X → ℂ) (x : X) :
    dualFunction H G x * dualFunction H G' x =
      𝔼 t : Fin s → H, dualFunction H
        (fun ω y => G ω y * G' ω ((∑ i, if ω i then (t i : Γ) else 0) +ᵥ y)) x := by
  unfold dualFunction
  rw [expect_mul_expect_add]
  refine expect_congr rfl fun t _ => expect_congr rfl fun h _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  rw [← B0057.conjPow_mul,
    vadd_sum_ite_add ω (fun i => (h i : Γ)) (fun i => (t i : Γ)) (fun i => ((h + t) i : Γ))
      (fun i => by simp) x]

theorem dualFunction_eq_expect_of_le {H K : AddSubgroup Γ} [Fintype H] [Fintype K]
    (hHK : H ≤ K) {s : ℕ} (G : (Fin s → Bool) → X → ℂ) (x : X) :
    dualFunction K G x = 𝔼 t : Fin s → K, dualFunction H
      (fun ω y => G ω ((∑ i, if ω i then (t i : Γ) else 0) +ᵥ y)) x := by
  unfold dualFunction
  rw [expect_eq_expect_expect_add (fun (h : Fin s → H) i => (⟨h i, hHK (h i).2⟩ : K))]
  refine expect_congr rfl fun t _ => expect_congr rfl fun h _ => prod_congr rfl fun ω _ => ?_
  rw [vadd_sum_ite_add ω (fun i => (h i : Γ)) (fun i => (t i : Γ))
    (fun i => (((fun i => (⟨h i, hHK (h i).2⟩ : K)) + t) i : Γ)) (fun i => by simp) x]

theorem prod_update_eq_mul {s : ℕ} (G : (Fin s → Bool) → X → ℂ) (w : X → ℂ)
    (h : Fin s → Γ) (x : X) :
    ∏ ω, B0057.conjPow #{i | ω i}
      (Function.update G (fun _ => false) w ω ((∑ i, if ω i then h i else 0) +ᵥ x)) =
    w x * ∏ ω ∈ univ.erase (fun _ => false), B0057.conjPow #{i | ω i}
      (G ω ((∑ i, if ω i then h i else 0) +ᵥ x)) := by
  rw [← mul_prod_erase univ _ (mem_univ (fun _ => false))]
  congr 1
  · simp [B0057.conjPow_zero]
  · refine prod_congr rfl fun ω hω => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hω)]

theorem coe_add_cubeSum_vadd (H : AddSubgroup Γ) [Fintype H] {s : ℕ} (y : H)
    (ω : Fin s → Bool) (h : Fin s → H) (x : X) :
    ((y + B0057.cubeSum ω h : H) : Γ) +ᵥ x =
      (∑ i, if ω i then (h i : Γ) else 0) +ᵥ ((y : Γ) +ᵥ x) := by
  rw [vadd_vadd]
  congr 1
  rw [show ((y + B0057.cubeSum ω h : H) : Γ) =
    H.subtype (y + B0057.cubeSum ω h) from rfl, map_add,
    B0057.cubeSum, map_sum, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  split_ifs <;> simp

theorem orbitAverage_mul_dualFunction (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    (G : (Fin s → Bool) → X → ℂ) (w : X → ℂ) (x : X) :
    orbitAverage H (fun z => w z * dualFunction H G z) x =
      B0057.gowersInner s
        (fun ω (y : H) => Function.update G (fun _ => false) w ω ((y : Γ) +ᵥ x)) := by
  simp only [orbitAverage, B0057.gowersInner, B0057.cubeProduct,
    coe_add_cubeSum_vadd, dualFunction, Finset.mul_expect]
  refine expect_congr rfl fun y _ => expect_congr rfl fun h _ => ?_
  rw [prod_update_eq_mul]

variable [MeasurableSpace X] [MeasurableConstVAdd Γ X] {μ : Measure X}

theorem measurable_dualFunction (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    {G : (Fin s → Bool) → X → ℂ} (hG : ∀ ω, Measurable (G ω)) :
    Measurable (dualFunction H G) := by
  unfold dualFunction
  refine measurable_expect _ fun h => Finset.measurable_prod _ fun ω _ => ?_
  exact (Complex.continuous_conj.measurable.iterate _).comp
    ((hG ω).comp (measurable_const_vadd _))

theorem integral_mul_dualFunction_self (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x * dualFunction H (fun (_ : Fin s → Bool) => f) x ∂μ =
      𝔼 h : Fin s → H, ∫ x, cubeProduct f (fun i => (h i : Γ)) x ∂μ := by
  have hi : ∀ h : Fin s → H, Integrable (cubeProduct f (fun i => (h i : Γ))) μ := fun h =>
    integrable_of_bound (measurable_cubeProduct hf _) fun x => norm_cubeProduct_le hC _ _
  rw [← integral_expect _ _ fun h _ => hi h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [dualFunction, Finset.mul_expect, cubeProduct]
  refine expect_congr rfl fun h _ => ?_
  have e := prod_update_eq_mul (fun (_ : Fin s → Bool) => f) f (fun i => (h i : Γ)) x
  rw [Function.update_eq_self] at e
  exact e.symm

variable [VAddInvariantMeasure Γ X μ]

theorem norm_integral_mul_dualFunction_pow_le [IsProbabilityMeasure μ] (H : AddSubgroup Γ)
    [Fintype H] {t : ℕ} {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C)
    {G : (Fin (t + 1) → Bool) → X → ℂ} (hG : ∀ ω, Measurable (G ω))
    (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) :
    ‖∫ x, w x * dualFunction H G x ∂μ‖ ^ 2 ^ (t + 1) ≤
      Statements.cubeAverage μ H (t + 1) w := by
  set N : ℕ := 2 ^ (t + 1) with hN
  set Φ : X → ℂ := fun x => w x * dualFunction H G x with hΦ
  have hΦm : Measurable Φ := hw.mul (measurable_dualFunction H hG)
  have hΦC : ∀ x, ‖Φ x‖ ≤ C := fun x => by
    simp only [hΦ, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dualFunction_le H hG1 x)).trans (hC x)
  set A : X → ℂ := orbitAverage H Φ with hA
  have hAm : Measurable A := measurable_orbitAverage H hΦm
  have hAC : ∀ x, ‖A x‖ ≤ C := norm_orbitAverage_le H hΦC
  set B : X → ℝ := fun x => (B0057.gowersAvg (t + 1)
    fun y : H => w ((y : Γ) +ᵥ x)).re with hB
  have hBm : Measurable B := by
    have e : B = fun x => (𝔼 y : H, 𝔼 h : Fin (t + 1) → H,
        cubeProduct w (fun i => (h i : Γ)) ((y : Γ) +ᵥ x)).re := by
      funext x
      simp only [hB, gowersAvg_eq_expect_cubeProduct]
    rw [e]
    exact Complex.measurable_re.comp (measurable_expect _ fun y => measurable_expect _ fun h =>
      (measurable_cubeProduct hw _).comp (measurable_const_vadd _))
  have hBC : ∀ x, ‖B x‖ ≤ C ^ Fintype.card (Fin (t + 1) → Bool) := by
    intro x
    simp only [hB, gowersAvg_eq_expect_cubeProduct, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_expect_le_expect_norm _ _).trans ?_
    refine (expect_le_expect fun y _ => (norm_expect_le_expect_norm _ _).trans
      (expect_le_expect fun h _ => norm_cubeProduct_le hC _ _)).trans ?_
    simp only [Fintype.expect_const, le_refl]
  have hpt : ∀ x, ‖A x‖ ^ N ≤ B x := by
    intro x
    have hF : ∀ ω, ω ≠ (fun _ => false) → ∀ y : H,
        ‖Function.update G (fun _ => false) w ω ((y : Γ) +ᵥ x)‖ ≤ 1 := by
      intro ω hω y
      rw [Function.update_of_ne hω]
      exact hG1 ω _
    have key := B0057.norm_gowersInner_pow_le t (fun _ => false)
      (fun ω (y : H) => Function.update G (fun _ => false) w ω ((y : Γ) +ᵥ x)) hF
    simp only [Function.update_self] at key
    rw [B0057.norm_gowersAvg (Nat.le_add_left 1 t)] at key
    rw [hA, hΦ, orbitAverage_mul_dualFunction]
    exact key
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
  calc ‖∫ x, Φ x ∂μ‖ ^ N = ‖∫ x, A x ∂μ‖ ^ N := by
        rw [hA, integral_orbitAverage H hΦm hΦC]
    _ ≤ (∫ x, ‖A x‖ ∂μ) ^ N :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) N
    _ ≤ ∫ x, ‖A x‖ ^ N ∂μ := jensen
    _ ≤ ∫ x, B x ∂μ := integral_mono hANi hBi hpt
    _ = Statements.cubeAverage μ H (t + 1) w :=
        (cubeAverage_eq_integral_gowersAvg H (t + 1) hw hC).symm

end B0182
