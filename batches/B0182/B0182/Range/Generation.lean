module

public import B0182.HostKra.DualLimit
public import B0182.Correspondence.InverseAbramov

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

theorem conj_toCircle_sub (Q R : UnitAddCircle) :
    conj (AddCircle.toCircle (Q - R) : ℂ) =
      conj (AddCircle.toCircle Q : ℂ) * (AddCircle.toCircle R : ℂ) := by
  rw [sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : Set (X → UnitAddCircle)}

theorem integral_mul_indicator_eq_zero (hPm : ∀ R ∈ P, Measurable R) {w : X → ℂ}
    (hw : Measurable w) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C) {A : Set X}
    (hA : MeasurableSet A) (h : ∀ R ∈ P, ∫ x, w x * (AddCircle.toCircle (R x) : ℂ) ∂μ = 0)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle),
      (∀ i, R i ∈ P) ∧ eLpNorm (fun x => A.indicator (fun _ => (1 : ℂ)) x -
        ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ < ENNReal.ofReal ε) :
    ∫ x, w x * A.indicator (fun _ => (1 : ℂ)) x ∂μ = 0 := by
  set I := ∫ x, w x * A.indicator (fun _ => (1 : ℂ)) x ∂μ with hI
  have key : ∀ ε : ℝ, 0 < ε → ‖I‖ ≤ C * ε := by
    intro ε hε
    obtain ⟨n, c, R, hR, hlt⟩ := happ ε hε
    set S : X → ℂ := fun x => ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ) with hS
    have hRm : ∀ i, Measurable fun x => (AddCircle.toCircle (R i x) : ℂ) := fun i =>
      measurable_toCircle_comp (hPm _ (hR i))
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => measurable_const.mul (hRm i)
    have hSB : ∀ x, ‖S x‖ ≤ ∑ i, ‖c i‖ := fun x => by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, Circle.norm_coe, mul_one]
    have hIm : Measurable (A.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hA
    have hIB : ∀ x, ‖A.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := fun x => by
      by_cases hx : x ∈ A <;> simp [hx]
    have hzero : ∫ x, w x * S x ∂μ = 0 := by
      have hint : ∀ i, Integrable (fun x => w x * (c i * (AddCircle.toCircle (R i x) : ℂ))) μ :=
        fun i => integrable_of_bound (hw.mul (measurable_const.mul (hRm i)))
          (C := C * ‖c i‖) fun x => by
            rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
            nlinarith [hC x, norm_nonneg (c i), norm_nonneg (w x)]
      simp only [hS, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have e : (fun x => w x * (c i * (AddCircle.toCircle (R i x) : ℂ))) =
          fun x => c i * (w x * (AddCircle.toCircle (R i x) : ℂ)) := by
        funext x
        ring
      rw [e, integral_const_mul, h _ (hR i), mul_zero]
    have hbound : ‖∫ x, w x * (A.indicator (fun _ => (1 : ℂ)) x - S x) ∂μ‖ ≤ C * ε :=
      norm_integral_mul_le_of_eLpNorm_lt hC0 hC (hIm.sub hSm) (B := 1 + ∑ i, ‖c i‖)
        (fun x => (norm_sub_le _ _).trans (add_le_add (hIB x) (hSB x))) hlt
    have hi1 : Integrable (fun x => w x * (A.indicator (fun _ => (1 : ℂ)) x - S x)) μ :=
      integrable_of_bound (hw.mul (hIm.sub hSm)) (C := C * (1 + ∑ i, ‖c i‖)) fun x => by
        rw [norm_mul]
        exact mul_le_mul (hC x) ((norm_sub_le _ _).trans (add_le_add (hIB x) (hSB x)))
          (norm_nonneg _) hC0
    have hi2 : Integrable (fun x => w x * S x) μ :=
      integrable_of_bound (hw.mul hSm) (C := C * ∑ i, ‖c i‖) fun x => by
        rw [norm_mul]
        exact mul_le_mul (hC x) (hSB x) (norm_nonneg _) hC0
    have h3 := integral_add hi1 hi2
    rw [hzero, add_zero] at h3
    have e : I = ∫ x, w x * (A.indicator (fun _ => (1 : ℂ)) x - S x) ∂μ := by
      rw [hI, ← h3]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [e]
    exact hbound
  by_contra hne
  have hpos : 0 < ‖I‖ := norm_pos_iff.2 hne
  have hC1 : 0 < C + 1 := by linarith
  have h1 := key (‖I‖ / (C + 1)) (div_pos hpos hC1)
  rw [mul_div_assoc', le_div_iff₀ hC1] at h1
  nlinarith

theorem ae_eq_zero_of_generateFrom (hPm : ∀ R ∈ P, Measurable R)
    (hP0 : (fun _ => (0 : UnitAddCircle)) ∈ P) (hPsub : ∀ Q ∈ P, ∀ R ∈ P, Q - R ∈ P)
    {u : X → ℂ} (hu : Measurable u) {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C)
    (horth : ∀ Q ∈ P, ∫ x, u x * conj (AddCircle.toCircle (Q x) : ℂ) ∂μ = 0)
    {G : Set (Set X)} (hGm : ∀ A ∈ G, MeasurableSet A)
    (happ : ∀ A ∈ G, ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle),
      (∀ i, R i ∈ P) ∧ eLpNorm (fun x => A.indicator (fun _ => (1 : ℂ)) x -
        ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ < ENNReal.ofReal ε)
    (hgen : ∀ B, MeasurableSet B →
      ∃ B', MeasurableSet[MeasurableSpace.generateFrom G] B' ∧ B =ᵐ[μ] B') :
    u =ᵐ[μ] 0 := by
  set C' := max C 0
  have hC' : ∀ x, ‖u x‖ ≤ C' := fun x => (hC x).trans (le_max_left _ _)
  have hC0 : 0 ≤ C' := le_max_right _ _
  set F : (X → UnitAddCircle) → X → ℂ := fun Q x => u x * conj (AddCircle.toCircle (Q x) : ℂ)
    with hF
  have hFm : ∀ Q ∈ P, Measurable (F Q) := fun Q hQ =>
    hu.mul (Complex.continuous_conj.measurable.comp (measurable_toCircle_comp (hPm Q hQ)))
  have hFB : ∀ Q x, ‖F Q x‖ ≤ C' := fun Q x => by
    simp only [hF, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    exact hC' x
  have hFi : ∀ Q ∈ P, Integrable (F Q) μ := fun Q hQ => integrable_of_bound (hFm Q hQ) (hFB Q)
  let D : Set X → Prop := fun B => MeasurableSet B ∧ ∀ Q ∈ P, ∫ x in B, F Q x ∂μ = 0
  have hstep : ∀ B, D B → ∀ A ∈ G, D (B ∩ A) := by
    intro B hB A hA
    refine ⟨hB.1.inter (hGm A hA), fun Q hQ => ?_⟩
    have hw : Measurable (B.indicator (F Q)) := (hFm Q hQ).indicator hB.1
    have hwB : ∀ x, ‖B.indicator (F Q) x‖ ≤ C' := fun x => by
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        exact hFB Q x
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        exact hC0
    have h := integral_mul_indicator_eq_zero hPm hw hC0 hwB (hGm A hA) (fun R hR => by
      have e : (fun x => B.indicator (F Q) x * (AddCircle.toCircle (R x) : ℂ)) =
          B.indicator (F (Q - R)) := by
        funext x
        by_cases hx : x ∈ B
        · simp only [Set.indicator_of_mem hx, hF, Pi.sub_apply, conj_toCircle_sub]
          ring
        · simp only [Set.indicator_of_notMem hx, zero_mul]
      rw [e, integral_indicator hB.1]
      exact hB.2 _ (hPsub Q hQ R hR)) (happ A hA)
    have e : (fun x => B.indicator (F Q) x * A.indicator (fun _ => (1 : ℂ)) x) =
        (B ∩ A).indicator (F Q) := by
      funext x
      by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;> simp [hxB, hxA]
    rw [e, integral_indicator (hB.1.inter (hGm A hA))] at h
    exact h
  have huniv : D Set.univ := ⟨MeasurableSet.univ, fun Q hQ => by
    rw [Measure.restrict_univ]
    exact horth Q hQ⟩
  have hpi : ∀ t (ht : t ∈ generatePiSystem G), ∀ B, D B → D (B ∩ t) := by
    intro t ht
    induction ht using generatePiSystem_induction with
    | base s hs => exact fun B hB => hstep B hB s hs
    | inter s t _ _ _ ihs iht =>
      intro B hB
      rw [← Set.inter_assoc]
      exact iht _ (ihs B hB)
  have hdyn : ∀ t (ht : MeasurableSet[MeasurableSpace.generateFrom G] t), D t := by
    refine MeasurableSpace.induction_on_inter (C := fun t _ => D t)
      (s := generatePiSystem G) generateFrom_generatePiSystem_eq.symm
      (isPiSystem_generatePiSystem G) ⟨MeasurableSet.empty, fun Q _ => by simp⟩
      (fun t ht => by simpa using hpi t ht Set.univ huniv) ?_ ?_
    · intro t _ ht
      refine ⟨ht.1.compl, fun Q hQ => ?_⟩
      rw [setIntegral_compl ht.1 (hFi Q hQ), horth Q hQ, ht.2 Q hQ, sub_zero]
    · intro f hd _ hf
      refine ⟨MeasurableSet.iUnion fun i => (hf i).1, fun Q hQ => ?_⟩
      have hs := hasSum_integral_iUnion (fun i => (hf i).1) hd (hFi Q hQ).integrableOn
      have e : (fun n => ∫ x in f n, F Q x ∂μ) = fun _ => 0 := funext fun n => (hf n).2 Q hQ
      rw [e] at hs
      exact hs.unique hasSum_zero
  refine (integrable_of_bound hu hC').ae_eq_zero_of_forall_setIntegral_eq_zero fun B hB _ => ?_
  obtain ⟨B', hB', hBB'⟩ := hgen B hB
  have h := (hdyn B' hB').2 _ hP0
  rw [setIntegral_congr_set hBB']
  simpa [hF] using h

end B0182
