module

public import SelbergOrthogonality.GapTwo.Defs

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics
open scoped Topology

namespace Selberg.GapTwo

def realPhi (d q : ℝ) (f : Phase) (ξ x : ℝ) : ℝ :=
  x ^ (1 / d) - 2 * π * f.eval (q * x / ξ)

open Classical in
def critPt (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ :=
  if h : ∃! x : ℝ, 1 ≤ x ∧ deriv (realPhi d q f ξ) x = 0 then h.exists.choose else 0

def C₀ (d q : ℝ) (f : Phase) : ℝ :=
  (2 * π * d * f.lexp * q ^ f.lexp * f.lead) ^ (-(d / (d * f.lexp - 1)))

def critVal (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ :=
  realPhi d q f ξ (critPt d q f ξ) / (2 * π)

open Classical in
def Phase.T (d q : ℝ) (f : Phase) : Phase :=
  if h : ∃ P : Phase, (∀ e ∈ P.support, 0 < e) ∧
      (fun ξ => critVal d q f ξ - P.eval ξ) =O[atTop] (fun _ => (1 : ℝ)) then h.choose else 0

def leadT (d q : ℝ) (f : Phase) : ℝ :=
  (1 - 1 / (d * f.lexp)) * C₀ d q f ^ (1 / d) / (2 * π)

end Selberg.GapTwo
