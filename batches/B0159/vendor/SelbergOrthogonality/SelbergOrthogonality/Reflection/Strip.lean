module

public import SelbergDefinitions.Reflection.Strip
public import SelbergOrthogonality.Reflection.Contraction
public import SelbergOrthogonality.Reflection.Sol

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

namespace Data

variable {ι : Type*} [DecidableEq ι]

namespace Fix

variable {A : Data ι} (F : A.Fix) (hS : A.Small)

include hS

lemma D_diff (i : ι) : DifferentiableOn ℂ (F.D i) {z | A.lo < z.re} :=
  A.T_differentiableOn hS F.ball i

lemma D_le (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : ‖F.D i z‖ ≤ A.P.r * A.Γ.ℓ i z.im :=
  A.T_le hS F.ball i hz

lemma D'_le (i : ι) {z : ℂ} (hz : -A.P.θ ≤ z.re) : ‖deriv (F.D i) z‖ ≤ A.P.r * A.Γ.ℓ i z.im :=
  A.T_deriv_le hS F.ball i hz

omit hS in
lemma D_conj (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : F.D (A.X.bar i) (conj z) = conj (F.D i z) :=
  (A.conj_T F.ball i hz).symm

omit hS in
lemma Rb_eq (i : ι) (t : ℝ) : A.Γ.Rb F.Dp F.Dm i t = A.Γ.R F.D i (pt A.P.θ t) := by
  have e1 : (fun j s => F.D j (pt A.P.θ s)) = F.Dp := by funext j s; exact F.eq_p j s
  have e2 : (fun j s => F.D j (pt (-A.P.θ) s)) = F.Dm := by funext j s; exact F.eq_m j s
  rw [← A.Γ.Rb_eq_R F.D i t, e1, e2]

end Fix

end Data

end Selberg.Reflection
