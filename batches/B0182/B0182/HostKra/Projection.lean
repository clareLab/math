module

public import B0182.HostKra.Average
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

theorem mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

section Schwarz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem integrable_conj_mul {a b : X → ℂ} (ha : Measurable a) (hb : Measurable b) {A B : ℝ}
    (haA : ∀ x, ‖a x‖ ≤ A) (hbB : ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun x => conj (a x) * b x) μ :=
  integrable_of_bound ((Complex.continuous_conj.measurable.comp ha).mul hb) (C := A * B)
    fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (haA x) (hbB x) (norm_nonneg _) ((norm_nonneg _).trans (haA x))

omit [IsFiniteMeasure μ] in
theorem integral_conj_mul_self (q : X → ℂ) :
    ∫ x, conj (q x) * q x ∂μ = ((∫ x, ‖q x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show conj (q x) * q x = ((‖q x‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

theorem sq_integral_mul_le {F G : X → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ x, ‖F x‖ ≤ C) (hGC : ∀ x, ‖G x‖ ≤ C) :
    (∫ x, F x * G x ∂μ) ^ 2 ≤ (∫ x, F x ^ 2 ∂μ) * ∫ x, G x ^ 2 ∂μ := by
  have iF : Integrable (fun x => F x ^ 2) μ :=
    integrable_of_bound (hF.pow_const 2) (C := C ^ 2) fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFC x) 2
  have iG : Integrable (fun x => G x ^ 2) μ :=
    integrable_of_bound (hG.pow_const 2) (C := C ^ 2) fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGC x) 2
  have iFG : Integrable (fun x => F x * G x) μ :=
    integrable_of_bound (hF.mul hG) (C := C * C) fun x => by
      rw [norm_mul]
      exact mul_le_mul (hFC x) (hGC x) (norm_nonneg _) ((norm_nonneg _).trans (hFC x))
  have key : ∀ t : ℝ, 0 ≤ (∫ x, F x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, F x * G x ∂μ) * t +
      ∫ x, G x ^ 2 ∂μ := by
    intro t
    have p : (fun x => (t * F x - G x) ^ 2) =
        fun x => ((t * t) * F x ^ 2 + (-2 * t) * (F x * G x)) + G x ^ 2 :=
      funext fun x => by ring
    have e : ∫ x, (t * F x - G x) ^ 2 ∂μ = (∫ x, F x ^ 2 ∂μ) * (t * t) +
        (-2 * ∫ x, F x * G x ∂μ) * t + ∫ x, G x ^ 2 ∂μ := by
      have i₁ : Integrable (fun x => (t * t) * F x ^ 2 + (-2 * t) * (F x * G x)) μ :=
        (iF.const_mul _).add (iFG.const_mul _)
      rw [p, integral_add i₁ iG,
        integral_add (iF.const_mul _) (iFG.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun x => sq_nonneg _
  have h := discrim_le_zero key
  rw [discrim] at h
  nlinarith [h]

theorem norm_integral_conj_mul_le {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) (hgC : ∀ x, ‖g x‖ ≤ C) :
    ‖∫ x, conj (f x) * g x ∂μ‖ ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h₁ : ‖∫ x, conj (f x) * g x ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [norm_mul, Complex.norm_conj]
  have h₂ := sq_integral_mul_le (μ := μ) hf.norm hg.norm (C := C)
    (fun x => by rw [norm_norm]; exact hfC x) (fun x => by rw [norm_norm]; exact hgC x)
  have h₀ : 0 ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine h₁.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact (abs_of_nonneg h₀).symm.trans_le (Real.abs_le_sqrt h₂)

theorem norm_expect_integral_conj_mul_sq_le {ι : Type*} [Fintype ι] {f g : ι → X → ℂ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) {C : ℝ}
    (hfC : ∀ i x, ‖f i x‖ ≤ C) (hgC : ∀ i x, ‖g i x‖ ≤ C) :
    ‖𝔼 i, ∫ x, conj (f i x) * g i x ∂μ‖ ^ 2 ≤
      (𝔼 i, ∫ x, ‖f i x‖ ^ 2 ∂μ) * 𝔼 i, ∫ x, ‖g i x‖ ^ 2 ∂μ := by
  have e₁ : ∀ i, √(∫ x, ‖f i x‖ ^ 2 ∂μ) ^ 2 = ∫ x, ‖f i x‖ ^ 2 ∂μ := fun i =>
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have e₂ : ∀ i, √(∫ x, ‖g i x‖ ^ 2 ∂μ) ^ 2 = ∫ x, ‖g i x‖ ^ 2 ∂μ := fun i =>
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have h₁ : ‖𝔼 i, ∫ x, conj (f i x) * g i x ∂μ‖ ≤
      𝔼 i, √(∫ x, ‖f i x‖ ^ 2 ∂μ) * √(∫ x, ‖g i x‖ ^ 2 ∂μ) :=
    (norm_expect_le_expect_norm _ _).trans (expect_le_expect fun i _ =>
      norm_integral_conj_mul_le (hf i) (hg i) (hfC i) (hgC i))
  have h₂ := expect_mul_sq_le_sq_mul_sq univ (fun i => √(∫ x, ‖f i x‖ ^ 2 ∂μ))
    (fun i => √(∫ x, ‖g i x‖ ^ 2 ∂μ))
  simp only [e₁, e₂] at h₂
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂

end Schwarz

section Average

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] (H K : AddSubgroup Γ) [Fintype H]
  [Fintype K]

theorem orbitAverage_orbitAverage_of_le (hHK : H ≤ K) (g : X → ℂ) :
    orbitAverage H (orbitAverage K g) = orbitAverage K g := by
  funext x
  simp only [orbitAverage, vadd_vadd]
  have key : ∀ h : H, 𝔼 k : K, g (((k : Γ) + (h : Γ)) +ᵥ x) = 𝔼 k : K, g ((k : Γ) +ᵥ x) := by
    intro h
    refine Fintype.expect_equiv (Equiv.addRight (⟨h, hHK h.2⟩ : K)) _ _ fun k => ?_
    simp
  simp_rw [key]
  exact expect_const univ_nonempty _

theorem orbitAverage_sub (f g : X → ℂ) :
    orbitAverage H (f - g) = orbitAverage H f - orbitAverage H g := by
  funext x
  simp only [orbitAverage, Pi.sub_apply, expect_sub_distrib]

end Average

section SelfAdjoint

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsFiniteMeasure μ]
  (H K : AddSubgroup Γ) [Fintype H] [Fintype K]

theorem integral_conj_mul_orbitAverage_comm {u w : X → ℂ} (hu : Measurable u)
    (hw : Measurable w) {C D : ℝ} (huC : ∀ x, ‖u x‖ ≤ C) (hwD : ∀ x, ‖w x‖ ≤ D) :
    ∫ x, conj (u x) * orbitAverage H w x ∂μ = ∫ x, conj (orbitAverage H u x) * w x ∂μ := by
  have hb : ∀ γ δ : Γ, Integrable (fun x => conj (u (γ +ᵥ x)) * w (δ +ᵥ x)) μ := fun γ δ =>
    integrable_conj_mul (hu.comp (measurable_const_vadd γ)) (hw.comp (measurable_const_vadd δ))
      (fun x => huC _) (fun x => hwD _)
  have e₁ : ∀ x, conj (u x) * orbitAverage H w x =
      𝔼 h : H, conj (u ((0 : Γ) +ᵥ x)) * w ((h : Γ) +ᵥ x) := by
    intro x
    simp only [orbitAverage, mul_expect, zero_vadd]
  have e₂ : ∀ x, conj (orbitAverage H u x) * w x =
      𝔼 h : H, conj (u ((h : Γ) +ᵥ x)) * w ((0 : Γ) +ᵥ x) := by
    intro x
    simp only [orbitAverage, conj_expect, expect_mul, zero_vadd]
  rw [integral_congr_ae (ae_of_all _ e₁), integral_congr_ae (ae_of_all _ e₂),
    integral_expect _ _ fun h _ => hb _ _, integral_expect _ _ fun h _ => hb _ _]
  have shift : ∀ h : H, ∫ x, conj (u ((0 : Γ) +ᵥ x)) * w ((h : Γ) +ᵥ x) ∂μ =
      ∫ x, conj (u ((-(h : Γ)) +ᵥ x)) * w ((0 : Γ) +ᵥ x) ∂μ := by
    intro h
    have := integral_vadd_eq_self (μ := μ)
      (fun x => conj (u ((-(h : Γ)) +ᵥ x)) * w ((0 : Γ) +ᵥ x)) (g := (h : Γ))
    simp only [neg_vadd_vadd, zero_vadd] at this ⊢
    exact this
  simp_rw [shift]
  refine Fintype.expect_equiv (Equiv.neg H) _ _ fun h => ?_
  simp

theorem integral_conj_mul_orbitAverage_sub (hHK : H ≤ K) {u v : X → ℂ} (hu : Measurable u)
    (hv : Measurable v) {C D : ℝ} (huC : ∀ x, ‖u x‖ ≤ C) (hvD : ∀ x, ‖v x‖ ≤ D) :
    ∫ x, conj (u x) * (orbitAverage H v x - orbitAverage K v x) ∂μ =
      ∫ x, conj (orbitAverage H u x - orbitAverage K u x) *
        (orbitAverage H v x - orbitAverage K v x) ∂μ := by
  have hq : Measurable (orbitAverage H v - orbitAverage K v) :=
    (measurable_orbitAverage H hv).sub (measurable_orbitAverage K hv)
  have hqD : ∀ x, ‖(orbitAverage H v - orbitAverage K v) x‖ ≤ D + D := fun x =>
    (norm_sub_le _ _).trans
      (add_le_add (norm_orbitAverage_le H hvD x) (norm_orbitAverage_le K hvD x))
  have pH : orbitAverage H (orbitAverage H v - orbitAverage K v) =
      orbitAverage H v - orbitAverage K v := by
    rw [orbitAverage_sub, orbitAverage_orbitAverage H H le_rfl,
      orbitAverage_orbitAverage_of_le H K hHK]
  have pK : orbitAverage K (orbitAverage H v - orbitAverage K v) = 0 := by
    rw [orbitAverage_sub, orbitAverage_orbitAverage H K hHK,
      orbitAverage_orbitAverage K K le_rfl, sub_self]
  have e₁ := integral_conj_mul_orbitAverage_comm (μ := μ) H hu hq huC hqD
  have e₂ := integral_conj_mul_orbitAverage_comm (μ := μ) K hu hq huC hqD
  rw [pH] at e₁
  rw [pK] at e₂
  have i₁ := integrable_conj_mul (μ := μ) (measurable_orbitAverage H hu) hq
    (norm_orbitAverage_le H huC) hqD
  have i₂ := integrable_conj_mul (μ := μ) (measurable_orbitAverage K hu) hq
    (norm_orbitAverage_le K huC) hqD
  have split : ∀ x, conj (orbitAverage H u x - orbitAverage K u x) *
      (orbitAverage H v x - orbitAverage K v x) =
        conj (orbitAverage H u x) * (orbitAverage H v - orbitAverage K v) x -
          conj (orbitAverage K u x) * (orbitAverage H v - orbitAverage K v) x := fun x => by
    rw [map_sub, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae (ae_of_all _ split), integral_sub i₁ i₂, ← e₁, ← e₂]
  simp

theorem norm_sq_expect_integral_sub_le (hHK : H ≤ K) {ι : Type*} [Fintype ι]
    {u v : ι → X → ℂ} (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) {C : ℝ}
    (huC : ∀ i x, ‖u i x‖ ≤ C) (hvC : ∀ i x, ‖v i x‖ ≤ C) :
    ‖𝔼 i, ∫ x, conj (u i x) * (orbitAverage H (v i) x - orbitAverage K (v i) x) ∂μ‖ ^ 2 ≤
      ‖𝔼 i, ∫ x, conj (u i x) * (orbitAverage H (u i) x - orbitAverage K (u i) x) ∂μ‖ *
        ‖𝔼 i, ∫ x, conj (v i x) * (orbitAverage H (v i) x - orbitAverage K (v i) x) ∂μ‖ := by
  have eL : ∀ i, ∫ x, conj (u i x) * (orbitAverage H (v i) x - orbitAverage K (v i) x) ∂μ =
      ∫ x, conj (orbitAverage H (u i) x - orbitAverage K (u i) x) *
        (orbitAverage H (v i) x - orbitAverage K (v i) x) ∂μ := fun i =>
    integral_conj_mul_orbitAverage_sub H K hHK (hu i) (hv i) (huC i) (hvC i)
  have e₁ : ∀ i, ∫ x, conj (u i x) * (orbitAverage H (u i) x - orbitAverage K (u i) x) ∂μ =
      ((∫ x, ‖orbitAverage H (u i) x - orbitAverage K (u i) x‖ ^ 2 ∂μ : ℝ) : ℂ) := fun i =>
    (integral_conj_mul_orbitAverage_sub H K hHK (hu i) (hu i) (huC i) (huC i)).trans
      (integral_conj_mul_self (fun x => orbitAverage H (u i) x - orbitAverage K (u i) x))
  have e₂ : ∀ i, ∫ x, conj (v i x) * (orbitAverage H (v i) x - orbitAverage K (v i) x) ∂μ =
      ((∫ x, ‖orbitAverage H (v i) x - orbitAverage K (v i) x‖ ^ 2 ∂μ : ℝ) : ℂ) := fun i =>
    (integral_conj_mul_orbitAverage_sub H K hHK (hv i) (hv i) (hvC i) (hvC i)).trans
      (integral_conj_mul_self (fun x => orbitAverage H (v i) x - orbitAverage K (v i) x))
  rw [expect_congr rfl fun i _ => eL i, expect_congr rfl fun i _ => e₁ i,
    expect_congr rfl fun i _ => e₂ i, ← Complex.ofReal_expect, ← Complex.ofReal_expect,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (expect_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _),
    Real.norm_of_nonneg (expect_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)]
  have bu : ∀ i x, ‖orbitAverage H (u i) x - orbitAverage K (u i) x‖ ≤ C + C := fun i x =>
    (norm_sub_le _ _).trans
      (add_le_add (norm_orbitAverage_le H (huC i) x) (norm_orbitAverage_le K (huC i) x))
  have bv : ∀ i x, ‖orbitAverage H (v i) x - orbitAverage K (v i) x‖ ≤ C + C := fun i x =>
    (norm_sub_le _ _).trans
      (add_le_add (norm_orbitAverage_le H (hvC i) x) (norm_orbitAverage_le K (hvC i) x))
  exact norm_expect_integral_conj_mul_sq_le
    (fun i => (measurable_orbitAverage H (hu i)).sub (measurable_orbitAverage K (hu i)))
    (fun i => (measurable_orbitAverage H (hv i)).sub (measurable_orbitAverage K (hv i))) bu bv

end SelfAdjoint

end B0182
