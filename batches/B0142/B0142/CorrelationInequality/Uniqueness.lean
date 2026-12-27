module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

@[expose] public section

namespace B0142

open MeasureTheory Real Set Filter BoundedContinuousFunction
open scoped ENNReal

theorem ext_of_lintegral_exp_eq {ι : Type*} [Fintype ι] {ν₁ ν₂ : Measure (ι → ℝ)}
    (h₁ : ∀ᵐ t ∂ν₁, ∀ i, 0 ≤ t i) (h₂ : ∀ᵐ t ∂ν₂, ∀ i, 0 ≤ t i)
    (hfin : ∫⁻ t, ENNReal.ofReal (exp (-∑ i, t i)) ∂ν₁ < ∞)
    (heq : ∀ a : ι → ℝ, (∀ i, 1 ≤ a i) →
      ∫⁻ t, ENNReal.ofReal (exp (-∑ i, a i * t i)) ∂ν₁ =
        ∫⁻ t, ENNReal.ofReal (exp (-∑ i, a i * t i)) ∂ν₂) : ν₁ = ν₂ := by
  classical
  set w : (ι → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (exp (-∑ i, t i)) with hw
  have hwm : Measurable w := by fun_prop
  have hone : ∀ ν : Measure (ι → ℝ),
      ∫⁻ t, ENNReal.ofReal (exp (-∑ i, (fun _ ↦ (1 : ℝ)) i * t i)) ∂ν = ∫⁻ t, w t ∂ν := by
    intro ν
    simp [w]
  have hfin₂ : ∫⁻ t, w t ∂ν₂ < ∞ := by
    rw [← hone, ← heq _ (fun _ ↦ le_rfl), hone]
    exact hfin
  have : IsFiniteMeasure (ν₁.withDensity w) := isFiniteMeasure_withDensity hfin.ne
  have : IsFiniteMeasure (ν₂.withDensity w) := isFiniteMeasure_withDensity hfin₂.ne
  set h : ℝ → ℝ := fun x ↦ max x 0 + exp (min x 0) - 1 with hh
  have hcont_h : Continuous h := by fun_prop
  have hh_ge : ∀ x, -1 ≤ h x := fun x ↦ by
    have h1 := exp_pos (min x 0)
    have h2 := le_max_right x 0
    simp only [hh]
    linarith
  have hh_pos : ∀ x, 0 ≤ x → h x = x := fun x hx ↦ by
    simp [hh, max_eq_left hx, min_eq_right hx]
  have hh_neg : ∀ x, x < 0 → h x < 0 := fun x hx ↦ by
    have h1 := exp_lt_one_iff.mpr hx
    simp only [hh, max_eq_right hx.le, min_eq_left hx.le]
    linarith
  have hh_inj : Function.Injective h := by
    intro x y hxy
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rwa [hh_pos x hx, hh_pos y hy] at hxy
    · linarith [hh_pos x hx, hh_neg y hy]
    · linarith [hh_pos y hy, hh_neg x hx]
    · simp only [hh, max_eq_right hx.le, min_eq_left hx.le, max_eq_right hy.le,
        min_eq_left hy.le] at hxy
      exact exp_injective (by linarith)
  have hbound : ∀ (k : ι → ℕ) (t : ι → ℝ),
      ‖exp (-∑ i, (k i : ℝ) * h (t i))‖ ≤ exp (∑ i, (k i : ℝ)) := by
    intro k t
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := hh_ge (t i)
    have hk : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
    nlinarith
  set g : (ι → ℕ) → ((ι → ℝ) →ᵇ ℝ) := fun k ↦
    ofNormedAddCommGroup (fun t ↦ exp (-∑ i, (k i : ℝ) * h (t i))) (by fun_prop)
      (exp (∑ i, (k i : ℝ))) (hbound k) with hg
  have hg_mul : ∀ k l, g k * g l = g (k + l) := by
    intro k l
    ext t
    simp only [hg, FunLike.coe_mul, coe_ofNormedAddCommGroup, Pi.mul_apply, Pi.add_apply,
      Nat.cast_add]
    rw [← exp_add]
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hg_zero : g 0 = 1 := by
    ext t
    simp [hg]
  set S : Submodule ℝ ((ι → ℝ) →ᵇ ℝ) := Submodule.span ℝ (Set.range g) with hS
  have hS_mul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      induction hy using Submodule.span_induction with
      | mem y hy' =>
        obtain ⟨k, rfl⟩ := hx'
        obtain ⟨l, rfl⟩ := hy'
        rw [hg_mul]
        exact Submodule.subset_span ⟨_, rfl⟩
      | zero => simp
      | add y z _ _ hy hz =>
        rw [mul_add]
        exact S.add_mem hy hz
      | smul c y _ hy =>
        rw [mul_smul_comm]
        exact S.smul_mem c hy
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact S.add_mem hx hz
    | smul c x _ hx =>
      rw [smul_mul_assoc]
      exact S.smul_mem c hx
  have hS_one : (1 : (ι → ℝ) →ᵇ ℝ) ∈ S := by
    rw [← hg_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  let A₀ : Subalgebra ℝ ((ι → ℝ) →ᵇ ℝ) := S.toSubalgebra hS_one hS_mul
  let A : StarSubalgebra ℝ ((ι → ℝ) →ᵇ ℝ) :=
    { A₀ with
      star_mem' := fun {a} ha ↦ by
        have hstar : star a = a := by
          ext t
          simp
        rw [hstar]
        exact ha }
  have hmemA : ∀ f, f ∈ A ↔ f ∈ S := fun f ↦ Iff.rfl
  have hsep : (A.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    refine ⟨_, ⟨toContinuousMapStarₐ ℝ (g (Pi.single i 1)), ?_, rfl⟩, ?_⟩
    · exact StarSubalgebra.mem_map.mpr
        ⟨g (Pi.single i 1), (hmemA _).mpr (Submodule.subset_span ⟨_, rfl⟩), rfl⟩
    · intro hcontra
      apply hi
      apply hh_inj
      have h3 : exp (-h (x i)) = exp (-h (y i)) := by
        simpa [hg, Pi.single_apply] using hcontra
      have h4 := exp_injective h3
      linarith
  have hint : ∀ ν : Measure (ι → ℝ), (∀ᵐ t ∂ν, ∀ i, 0 ≤ t i) → ∀ k : ι → ℕ,
      ∫ t, g k t ∂(ν.withDensity w) =
        (∫⁻ t, ENNReal.ofReal (exp (-∑ i, ((k i : ℝ) + 1) * t i)) ∂ν).toReal := by
    intro ν hν k
    simp only [hg, coe_ofNormedAddCommGroup]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ (exp_pos _).le)
      (by fun_prop : Continuous fun t : ι → ℝ ↦
        exp (-∑ i, (k i : ℝ) * h (t i))).aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hwm (by fun_prop)]
    congr 1
    refine lintegral_congr_ae (hν.mono fun t ht ↦ ?_)
    simp only [Pi.mul_apply, hw]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    simp only [hh_pos _ (ht _), add_mul, one_mul, Finset.sum_add_distrib]
    ring
  have hsame : ν₁.withDensity w = ν₂.withDensity w := by
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep fun f hf ↦ ?_
    have hf' : f ∈ S := (hmemA f).mp hf
    clear hf
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hint ν₁ h₁, hint ν₂ h₂, heq _ (fun i ↦ by simp)]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable _) (y.integrable _),
        integral_add (x.integrable _) (y.integrable _), hx, hy]
    | smul c x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
      rw [hx]
  have hw0 : ∀ t, w t ≠ 0 := fun t ↦ by simp [hw, exp_pos]
  have hwtop : ∀ t, w t ≠ ∞ := fun t ↦ ENNReal.ofReal_ne_top
  rw [← withDensity_inv_same hwm (ae_of_all ν₁ hw0) (ae_of_all ν₁ hwtop), hsame,
    withDensity_inv_same hwm (ae_of_all ν₂ hw0) (ae_of_all ν₂ hwtop)]

end B0142
