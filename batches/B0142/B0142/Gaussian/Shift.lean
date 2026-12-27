module

public import B0142.Ehrhard.Functional
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem lintegral_pi_succ (n : ℕ) {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫⁻ x, ∫⁻ s, g (Fin.cons s x) ∂gaussianReal 0 1 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
  have hm := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurable
  rw [← hmp.lintegral_comp hg,
    lintegral_prod_symm (fun p ↦ g ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p))
      (hg.comp hm).aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero']

theorem lintegral_gaussianReal_comp_add (x : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h (x + z) ∂gaussianReal 0 1 =
      ∫⁻ y, h y * ENNReal.ofReal (exp (x * y - x ^ 2 / 2)) ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (x + ·) = gaussianReal x 1 := by
    rw [gaussianReal_map_const_add]
    simp
  rw [← lintegral_map hh (measurable_const_add x), hmap, gaussianReal_of_var_ne_zero x one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hh,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (g := fun y ↦ h y * ENNReal.ofReal (exp (x * y - x ^ 2 / 2)))
      (hh.mul (by fun_prop))]
  refine lintegral_congr fun y ↦ ?_
  have hp : gaussianPDFReal x 1 y = gaussianPDFReal 0 1 y * exp (x * y - x ^ 2 / 2) := by
    rw [gaussianPDFReal, gaussianPDFReal]
    rw [mul_assoc _ (rexp _) (rexp _), ← exp_add]
    congr 2
    push_cast
    ring
  simp only [Pi.mul_apply, gaussianPDF, hp,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  ring

theorem cons_add_cons {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) :
    (Fin.cons a u : Fin (n + 1) → ℝ) + Fin.cons b v = Fin.cons (a + b) (u + v) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp

theorem lintegral_pi_comp_add (n : ℕ) : ∀ (x : Fin n → ℝ) {h : (Fin n → ℝ) → ℝ≥0∞},
    Measurable h →
    ∫⁻ z, h (x + z) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫⁻ y, h y * ENNReal.ofReal (exp (∑ i, (x i * y i - x i ^ 2 / 2)))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  induction n with
  | zero =>
    intro x h hh
    have hpi : (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) = Measure.dirac isEmptyElim :=
      Measure.pi_of_empty _
    rw [hpi, lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, exp_zero, ENNReal.ofReal_one, mul_one]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro x h hh
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hmc : ∀ (w : Fin n → ℝ), Measurable fun t : ℝ ↦ h (Fin.cons t w) := fun w ↦
      hh.comp (by fun_prop)
    have hmc' : ∀ t : ℝ, Measurable fun w : Fin n → ℝ ↦ h (Fin.cons t w) := fun t ↦
      hh.comp (by fun_prop)
    have hcons : Measurable fun p : ℝ × (Fin n → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
      fun_prop
    rw [lintegral_pi_succ n (g := fun z ↦ h (x + z)) (hh.comp (measurable_const_add x))]
    have step1 : ∀ z : Fin n → ℝ, ∫⁻ s, h (x + Fin.cons s z) ∂gaussianReal 0 1 =
        ∫⁻ t, h (Fin.cons t (Fin.tail x + z)) * ENNReal.ofReal (exp (x 0 * t - x 0 ^ 2 / 2))
          ∂gaussianReal 0 1 := by
      intro z
      have : ∀ s, h (x + Fin.cons s z) = h (Fin.cons (x 0 + s) (Fin.tail x + z)) := by
        intro s
        conv_lhs => rw [hx]
        rw [cons_add_cons]
      simp_rw [this]
      exact lintegral_gaussianReal_comp_add (x 0) (hmc _)
    simp_rw [step1]
    have hF : Measurable (Function.uncurry fun (z : Fin n → ℝ) (t : ℝ) ↦
        h (Fin.cons t (Fin.tail x + z)) * ENNReal.ofReal (exp (x 0 * t - x 0 ^ 2 / 2))) := by
      refine (hh.comp ?_).mul (by fun_prop)
      fun_prop
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have step2 : ∀ t : ℝ, ∫⁻ z, h (Fin.cons t (Fin.tail x + z)) *
        ENNReal.ofReal (exp (x 0 * t - x 0 ^ 2 / 2))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
        ∫⁻ y, h (Fin.cons t y) * ENNReal.ofReal (exp (∑ i, (Fin.tail x i * y i -
          Fin.tail x i ^ 2 / 2))) * ENNReal.ofReal (exp (x 0 * t - x 0 ^ 2 / 2))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      intro t
      rw [lintegral_mul_const _ (f := fun z ↦ h (Fin.cons t (Fin.tail x + z)))
        ((hmc' t).comp (measurable_const_add _)),
        ih (Fin.tail x) (hmc' t), lintegral_mul_const _
          (f := fun y ↦ h (Fin.cons t y) * ENNReal.ofReal (exp (∑ i, (Fin.tail x i * y i -
            Fin.tail x i ^ 2 / 2)))) ((hmc' t).mul (by fun_prop))]
    simp_rw [step2]
    have hG : Measurable fun y : Fin (n + 1) → ℝ ↦
        h y * ENNReal.ofReal (exp (∑ i, (x i * y i - x i ^ 2 / 2))) :=
      hh.mul (by fun_prop)
    rw [lintegral_pi_succ n hG]
    have hH : Measurable (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦
        h (Fin.cons t y) * ENNReal.ofReal (exp (∑ i, (Fin.tail x i * y i -
          Fin.tail x i ^ 2 / 2))) * ENNReal.ofReal (exp (x 0 * t - x 0 ^ 2 / 2))) := by
      refine ((hh.comp hcons).mul (by fun_prop)).mul (by fun_prop)
    rw [lintegral_lintegral_swap hH.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun t ↦ ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3
    ring

end B0142
