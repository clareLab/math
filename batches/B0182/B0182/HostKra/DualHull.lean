module

public import B0182.HostKra.Dual
public import B0182.HostKra.Monotone
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

section Convex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem mem_convexHull_of_affine {s : Set E} {t : Set F} (Φ : E → F)
    (hΦ : ∀ a b (θ κ : ℝ), θ + κ = 1 → Φ (θ • a + κ • b) = θ • Φ a + κ • Φ b)
    (hst : ∀ a ∈ s, Φ a ∈ convexHull ℝ t) {a : E} (ha : a ∈ convexHull ℝ s) :
    Φ a ∈ convexHull ℝ t := by
  have hc : Convex ℝ (Φ ⁻¹' convexHull ℝ t) := by
    intro a ha b hb θ κ hθ hκ hθκ
    simp only [Set.mem_preimage]
    rw [hΦ a b θ κ hθκ]
    exact convex_convexHull ℝ t ha hb hθ hκ hθκ
  exact convexHull_min (fun a ha => hst a ha) hc ha

end Convex

theorem expect_mem_of_convex {X ι : Type*} [Fintype ι] [Nonempty ι] {S : Set (X → ℂ)}
    (hS : Convex ℝ S) (F : ι → X → ℂ) (hF : ∀ i, F i ∈ S) : (fun x => 𝔼 i, F i x) ∈ S := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := hS.sum_mem (t := univ) (w := fun _ => ((Fintype.card ι : ℝ))⁻¹) (z := F)
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => hF i)
  convert h using 1
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Fintype.expect_eq_sum_div_card,
    ← Finset.mul_sum]
  push_cast
  ring

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [MeasurableConstVAdd Γ X]

def dualFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ) : Set (X → ℂ) :=
  {f | ∃ G : (Fin s → Bool) → X → ℂ, (∀ ω, Measurable (G ω)) ∧ (∀ ω x, ‖G ω x‖ ≤ 1) ∧
    f = dualFunction H G}

def unitBallFunctions (X : Type*) [MeasurableSpace X] : Set (X → ℂ) :=
  {f | Measurable f ∧ ∀ x, ‖f x‖ ≤ 1}

theorem convex_unitBallFunctions : Convex ℝ (unitBallFunctions X) := by
  intro a ha b hb θ κ hθ hκ hθκ
  refine ⟨(ha.1.const_smul θ).add (hb.1.const_smul κ), fun x => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  calc ‖(θ : ℂ) * a x + (κ : ℂ) * b x‖ ≤ θ * ‖a x‖ + κ * ‖b x‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hθ,
          Real.norm_of_nonneg hκ]
    _ ≤ θ * 1 + κ * 1 := by gcongr <;> [exact ha.2 x; exact hb.2 x]
    _ = 1 := by rw [mul_one, mul_one, hθκ]

theorem dualFunctions_subset_unitBallFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    dualFunctions (X := X) H s ⊆ unitBallFunctions X := by
  rintro _ ⟨G, hGm, hG1, rfl⟩
  exact ⟨measurable_dualFunction H hGm, norm_dualFunction_le H hG1⟩

theorem convexHull_dualFunctions_subset (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    convexHull ℝ (dualFunctions (X := X) H s) ⊆ unitBallFunctions X :=
  convexHull_min (dualFunctions_subset_unitBallFunctions H s) convex_unitBallFunctions

omit [MeasurableConstVAdd Γ X] in
theorem one_mem_dualFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    (fun _ : X => (1 : ℂ)) ∈ dualFunctions H s := by
  refine ⟨fun _ _ => 1, fun _ => measurable_const, fun _ _ => by simp, ?_⟩
  funext x
  exact (dualFunction_const_one H x).symm

theorem dualFunctions_subset_convexHull_of_le {H K : AddSubgroup Γ} [Fintype H] [Fintype K]
    (hHK : H ≤ K) (s : ℕ) :
    dualFunctions (X := X) K s ⊆ convexHull ℝ (dualFunctions H s) := by
  rintro _ ⟨G, hGm, hG1, rfl⟩
  have e : dualFunction K G = fun x => 𝔼 t : Fin s → K, dualFunction H
      (fun ω y => G ω ((∑ i, if ω i then (t i : Γ) else 0) +ᵥ y)) x :=
    funext fun x => dualFunction_eq_expect_of_le hHK G x
  rw [e]
  refine expect_mem_of_convex (convex_convexHull ℝ _) _ fun t => subset_convexHull ℝ _ ?_
  exact ⟨_, fun ω => (hGm ω).comp (measurable_const_vadd _), fun ω y => hG1 ω _, rfl⟩

theorem convexHull_dualFunctions_anti {H K : AddSubgroup Γ} [Fintype H] [Fintype K]
    (hHK : H ≤ K) (s : ℕ) :
    convexHull ℝ (dualFunctions (X := X) K s) ⊆ convexHull ℝ (dualFunctions H s) :=
  convexHull_min (dualFunctions_subset_convexHull_of_le hHK s) (convex_convexHull ℝ _)

theorem vadd_mem_convexHull_dualFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ) (γ : Γ)
    {a : X → ℂ} (ha : a ∈ convexHull ℝ (dualFunctions H s)) :
    (fun x => a (γ +ᵥ x)) ∈ convexHull ℝ (dualFunctions H s) := by
  refine mem_convexHull_of_affine (fun a x => a (γ +ᵥ x)) (fun _ _ _ _ _ => rfl) ?_ ha
  rintro _ ⟨G, hGm, hG1, rfl⟩
  refine subset_convexHull ℝ _ ⟨fun ω y => G ω (γ +ᵥ y),
    fun ω => (hGm ω).comp (measurable_const_vadd _), fun ω y => hG1 ω _, ?_⟩
  funext x
  exact dualFunction_vadd H G γ x

omit [MeasurableConstVAdd Γ X] in
theorem conj_mem_convexHull_dualFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {a : X → ℂ} (ha : a ∈ convexHull ℝ (dualFunctions H s)) :
    (fun x => conj (a x)) ∈ convexHull ℝ (dualFunctions H s) := by
  refine mem_convexHull_of_affine (fun a x => conj (a x)) (fun a b θ κ _ => ?_) ?_ ha
  · funext x
    simp [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
  rintro _ ⟨G, hGm, hG1, rfl⟩
  refine subset_convexHull ℝ _ ⟨fun ω y => conj (G ω y),
    fun ω => Complex.continuous_conj.measurable.comp (hGm ω), fun ω y => by simpa using hG1 ω y,
    ?_⟩
  funext x
  exact conj_dualFunction H G x

theorem mul_mem_dualFunctions_convexHull (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {a b : X → ℂ} (ha : a ∈ dualFunctions H s) (hb : b ∈ dualFunctions H s) :
    a * b ∈ convexHull ℝ (dualFunctions H s) := by
  obtain ⟨G, hGm, hG1, rfl⟩ := ha
  obtain ⟨G', hGm', hG1', rfl⟩ := hb
  have e : dualFunction H G * dualFunction H G' = fun x => 𝔼 t : Fin s → H, dualFunction H
      (fun ω y => G ω y * G' ω ((∑ i, if ω i then (t i : Γ) else 0) +ᵥ y)) x :=
    funext fun x => dualFunction_mul H G G' x
  rw [e]
  refine expect_mem_of_convex (convex_convexHull ℝ _) _ fun t => subset_convexHull ℝ _ ?_
  refine ⟨fun ω y => G ω y * G' ω ((∑ i, if ω i then (t i : Γ) else 0) +ᵥ y),
    fun ω => (hGm ω).mul ((hGm' ω).comp (measurable_const_vadd _)), fun ω y => ?_, rfl⟩
  dsimp only
  rw [norm_mul]
  exact (mul_le_mul (hG1 ω y) (hG1' ω _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem mul_mem_convexHull_dualFunctions (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {a b : X → ℂ} (ha : a ∈ convexHull ℝ (dualFunctions H s))
    (hb : b ∈ convexHull ℝ (dualFunctions H s)) :
    a * b ∈ convexHull ℝ (dualFunctions H s) := by
  have hlin : ∀ c : X → ℂ, ∀ a b (θ κ : ℝ), θ + κ = 1 →
      (θ • a + κ • b) * c = θ • (a * c) + κ • (b * c) := fun c a b θ κ _ => by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  refine mem_convexHull_of_affine (fun a => a * b) (hlin b) (fun a ha' => ?_) ha
  have hcomm : ∀ c : X → ℂ, ∀ a b (θ κ : ℝ), θ + κ = 1 →
      c * (θ • a + κ • b) = θ • (c * a) + κ • (c * b) := fun c a b θ κ _ => by
    rw [mul_add, mul_smul_comm, mul_smul_comm]
  exact mem_convexHull_of_affine (fun b => a * b) (hcomm a)
    (fun b hb' => mul_mem_dualFunctions_convexHull H s ha' hb') hb

variable {μ : Measure X} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ X μ]

theorem norm_integral_mul_le_of_mem_convexHull (H : AddSubgroup Γ) [Fintype H] {t : ℕ}
    {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) {a : X → ℂ}
    (ha : a ∈ convexHull ℝ (dualFunctions H (t + 1))) :
    ‖∫ x, w x * a x ∂μ‖ ^ 2 ^ (t + 1) ≤ Statements.cubeAverage μ H (t + 1) w := by
  set N : ℕ := 2 ^ (t + 1) with hN
  have hN0 : N ≠ 0 := by positivity
  set c := Statements.cubeAverage μ H (t + 1) w with hc
  classical
  have hc0 : 0 ≤ c := cubeAverage_nonneg H t hw hC
  set c' : ℝ := c ^ ((N : ℝ))⁻¹ with hc'
  have hc'0 : 0 ≤ c' := Real.rpow_nonneg hc0 _
  have hc'N : c' ^ N = c := Real.rpow_inv_natCast_pow hc0 hN0
  have hint : ∀ b ∈ unitBallFunctions X, Integrable (fun x => w x * b x) μ := fun b hb =>
    integrable_of_bound (hw.mul hb.1) (C := C * 1) fun x => by
      rw [norm_mul]
      exact mul_le_mul (hC x) (hb.2 x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  set S : Set (X → ℂ) := {b | b ∈ unitBallFunctions X ∧ ‖∫ x, w x * b x ∂μ‖ ≤ c'} with hS
  have hSc : Convex ℝ S := by
    intro a ha b hb θ κ hθ hκ hθκ
    refine ⟨convex_unitBallFunctions ha.1 hb.1 hθ hκ hθκ, ?_⟩
    have e : ∫ x, w x * (θ • a + κ • b) x ∂μ =
        θ * ∫ x, w x * a x ∂μ + κ * ∫ x, w x * b x ∂μ := by
      have e1 : (fun x => w x * (θ • a + κ • b) x) =
          fun x => (θ : ℂ) * (w x * a x) + (κ : ℂ) * (w x * b x) := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        ring
      rw [e1, integral_add ((hint a ha.1).const_mul _) ((hint b hb.1).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [e]
    calc ‖(θ : ℂ) * ∫ x, w x * a x ∂μ + (κ : ℂ) * ∫ x, w x * b x ∂μ‖
        ≤ θ * ‖∫ x, w x * a x ∂μ‖ + κ * ‖∫ x, w x * b x ∂μ‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hθ,
            Real.norm_of_nonneg hκ]
      _ ≤ θ * c' + κ * c' := by gcongr <;> [exact ha.2; exact hb.2]
      _ = c' := by rw [← add_mul, hθκ, one_mul]
  have hsub : dualFunctions H (t + 1) ⊆ S := by
    rintro _ ⟨G, hGm, hG1, rfl⟩
    refine ⟨⟨measurable_dualFunction H hGm, norm_dualFunction_le H hG1⟩, ?_⟩
    have h := norm_integral_mul_dualFunction_pow_le (μ := μ) H hw hC hGm hG1
    rw [← hc, ← hc'N] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc'0 hN0).1 h
  have hmem := convexHull_min hsub hSc ha
  rw [← hc'N]
  exact pow_le_pow_left₀ (norm_nonneg _) hmem.2 N

end B0182
