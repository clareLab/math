module

public import SelbergDefinitions.Reflection.UBound

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

def qE (c : ℝ) : ℝ := Real.conjExponent (2 / c)

def K2 : ℝ := ∫ t : ℝ, (2 + |t|) ^ (-2 : ℝ)

def Kq (c : ℝ) : ℝ := ∫ u : ℝ, (1 + |u|) ^ (-qE c)

def Cb (c d : ℝ) : ℝ := 2 / (Real.pi * d) * (2 * K2 + 2 * Kq c)

def Cth (θ : ℝ) : ℝ := Cb θ (θ / 2) + Cb (θ / 4) (θ / 4)

namespace GammaData
variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

def Cint (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (Γ.f D i (pt c t) / (z - pt c t) - Γ.f D (X.bar i) (pt c t) / (z + pt c t))

def Cc (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) : ℂ := ∫ t, Γ.Cint D c i z t

end GammaData

structure Sol {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X) where
  D : ι → ℂ → ℂ
  lo : ℝ
  lo_lt_θ : lo < -P.θ
  D_diff : ∀ i, DifferentiableOn ℂ (D i) {z | lo < z.re}
  D_le : ∀ i {z : ℂ}, lo ≤ z.re → ‖D i z‖ ≤ P.r * Γ.ℓ i z.im
  D'_le : ∀ i {z : ℂ}, -P.θ ≤ z.re → ‖deriv (D i) z‖ ≤ P.r * Γ.ℓ i z.im
  D_conj : ∀ i {z : ℂ}, lo ≤ z.re → D (X.bar i) (conj z) = conj (D i z)
  ℓ_big : ∀ i t, 8 * Real.log 2 / P.θ ≤ Γ.ℓ i t

end Selberg.Reflection
