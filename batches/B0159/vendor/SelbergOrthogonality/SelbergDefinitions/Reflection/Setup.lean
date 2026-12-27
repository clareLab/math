module

public import Mathlib

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

def pt (x t : ℝ) : ℂ := x + t * I

structure Params where
  θ : ℝ
  r : ℝ
  ts : ℝ
  CL : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1 / 4
  r_pos : 0 < r
  ts_pos : 0 < ts
  ts_le : ts ≤ 1
  CL_ge : 1 ≤ CL

structure Chars (ι : Type*) where
  bar : ι → ι
  bar_bar : ∀ i, bar (bar i) = i
  val : ι → ℕ → ℂ
  val_norm : ∀ i n, ‖val i n‖ ≤ 1
  val_bar : ∀ i n, val (bar i) n = conj (val i n)
  q : ι → ℝ
  q_ge : ∀ i, 1 ≤ q i

structure Kernel {ι : Type*} [DecidableEq ι] (X : Chars ι) (σ₀ CH : ℝ) where
  H : ι → ι → ℂ → ℂ
  sum_eq : ∀ i j u, 1 < u.re → H i j u =
    (∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) -
      if i = j then 1 / (u - 1) else 0
  holo : ∀ i j, DifferentiableOn ℂ (H i j) {u | 1 / 2 < u.re}
  H_bar : ∀ i j u, 1 / 2 < u.re → H (X.bar i) (X.bar j) (conj u) = conj (H i j u)
  bound : ∀ i j u, σ₀ ≤ u.re →
    ‖H i j u‖ + ‖deriv (H i j) u‖ ≤ CH * Real.log (X.q i * X.q j * (2 + |u.im|))

structure GammaData {ι : Type*} (P : Params) (X : Chars ι) where
  G : ι → ℂ → ℂ
  ω : ι → ℂ
  ℓ : ι → ℝ → ℝ
  E : ι → ℝ → ℝ
  G_an : ∀ i s, 1 / 2 - P.θ ≤ s.re → AnalyticAt ℂ (G i) s
  G_ne : ∀ i s, 1 / 2 - P.θ ≤ s.re → G i s ≠ 0
  G_bar : ∀ i s, 1 / 2 - P.θ ≤ s.re → G (X.bar i) s = conj (G i (conj s))
  ω_norm : ∀ i, ‖ω i‖ = 1
  ω_bar : ∀ i, ω (X.bar i) = conj (ω i)
  ℓ_cont : ∀ i, Continuous (ℓ i)
  ℓ_one : ∀ i t, 1 ≤ ℓ i t
  ℓ_bar : ∀ i t, ℓ (X.bar i) t = ℓ i t
  ℓ_even : ∀ i t, ℓ i (-t) = ℓ i t
  ℓ_log : ∀ i t, Real.log (X.q i * (2 + |t|)) ≤ ℓ i t
  E_nonneg : ∀ i t, 0 ≤ E i t
  E_half : ∀ i t, E i t ≤ 1 / 2
  E_bar : ∀ i t, E (X.bar i) t = E i t
  G3 : ∀ i x t, |x| ≤ P.θ →
    (1 / 2 + P.r) * ℓ i t ≤ (deriv (G i) (1 / 2 + pt x t) / G i (1 / 2 + pt x t)).re
  G4 : ∀ i t, Real.exp (2 * P.θ * P.r * ℓ i t) * ‖G i (1 / 2 + pt (-P.θ) t)‖ ≤
    E i t * ‖G i (1 / 2 + pt P.θ t)‖
  int : ∀ i, Integrable (fun t => E i t * ℓ i t ^ 2)
  summ : Summable (fun i => ∫ t, E i t * ℓ i t ^ 2)

structure Local (P : Params) where
  s : Nat.Primes → ℕ → ℝ → ℝ
  s_low : ∀ p k t, 1 ≤ k → k ≤ 3 → |t| ≤ P.ts → s p k t = t ^ k
  s_bound : ∀ p k t, 4 ≤ k → |t| ≤ P.ts → |s p k t| ≤ P.CL
  s_lip : ∀ p k t t', 4 ≤ k → |t| ≤ P.ts → |t'| ≤ P.ts →
    |s p k t - s p k t'| ≤ P.CL * ((k : ℝ) + 1) ^ P.CL * |t - t'|

namespace GammaData
variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

def η : ℝ := ∑' i, ∫ t, Γ.E i t * Γ.ℓ i t ^ 2

def B (D : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ := Γ.G i (1 / 2 + z) * cexp (D i z)

def R (D : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ := Γ.ω i * Γ.B D (X.bar i) (-z) / Γ.B D i z

def f (D : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ := Complex.log (1 + Γ.R D i z)

def Rb (Dp Dm : ι → ℝ → ℂ) (i : ι) (t : ℝ) : ℂ :=
  Γ.ω i * (Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) * cexp (Dm (X.bar i) (-t))) /
    (Γ.G i (1 / 2 + pt P.θ t) * cexp (Dp i t))

def fb (Dp Dm : ι → ℝ → ℂ) (i : ι) (t : ℝ) : ℂ := Complex.log (1 + Γ.Rb Dp Dm i t)

structure Ball (Dp Dm : ι → ℝ → ℂ) : Prop where
  sym_p : ∀ i t, Dp (X.bar i) (-t) = conj (Dp i t)
  sym_m : ∀ i t, Dm (X.bar i) (-t) = conj (Dm i t)
  diff : ∀ i t, ‖Dp i t - Dm i t‖ ≤ 2 * P.θ * P.r * Γ.ℓ i t
  cont_p : ∀ i, Continuous (Dp i)
  cont_m : ∀ i, Continuous (Dm i)

end GammaData
end Selberg.Reflection
