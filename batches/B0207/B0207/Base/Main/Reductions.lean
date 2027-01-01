module

public import B0207.Base.Main.Propositions
public import B0207.Base.CStar.SelfAdjointDual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0207

open Filter Topology DiscreteHeisenberg Statements ComplexConjugate

theorem HasDistortionLE.mono {α Y : Type*} [Sub Y] {d : α → α → ℝ} {N : Y → ℝ} {E F : Set α}
    {f : α → Y} {D : ℝ} (h : HasDistortionLE d N F f D) (hEF : E ⊆ F) :
    HasDistortionLE d N E f D := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun x hx y hy => h x (hEF hx) y (hEF hy)⟩

theorem HasDistortionLE.map {α Y Z : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] {d : α → α → ℝ} {E : Set α} {f : α → Y} {D : ℝ}
    (h : HasDistortionLE d (‖·‖) E f D) (T : Y → Z) (hT : ∀ y y', T (y - y') = T y - T y')
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hlow : ∀ y, a * ‖y‖ ≤ ‖T y‖)
    (hup : ∀ y, ‖T y‖ ≤ b * ‖y‖) : HasDistortionLE d (‖·‖) E (T ∘ f) (D * b / a) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨a * c, mul_pos ha hc, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx y hy
  simp only [Function.comp_apply, ← hT]
  constructor
  · calc a * c * d x y = a * (c * d x y) := by ring
      _ ≤ a * ‖f x - f y‖ := mul_le_mul_of_nonneg_left h1 ha.le
      _ ≤ _ := hlow _
  · calc ‖T (f x - f y)‖ ≤ b * ‖f x - f y‖ := hup _
      _ ≤ b * (D * c * d x y) := mul_le_mul_of_nonneg_left h2 hb
      _ = D * b / a * (a * c) * d x y := by
        rw [eq_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff ha.ne']
        ring

end B0207
