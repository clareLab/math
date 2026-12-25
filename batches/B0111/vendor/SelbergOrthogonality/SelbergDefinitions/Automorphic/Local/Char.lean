module

public import SelbergDefinitions.Automorphic.Local.Basic

@[expose] public section

noncomputable section
namespace Selberg.Automorphic.Local
variable {p : ℕ} [Fact p.Prime]

def IsFrac (x : ℚ_[p]) (r : ℤ × ℕ) : Prop := ‖x - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2‖ ≤ 1

def fracExp (r : ℤ × ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((r.1 : ℝ) / (p : ℝ) ^ r.2 : ℝ) : ℂ))

def stdCharValue (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℂ :=
  fracExp (p := p) (Classical.epsilon (IsFrac x))

end Selberg.Automorphic.Local
