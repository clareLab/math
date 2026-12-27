module

public import SelbergDefinitions.Reflection.Setup

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

structure Data (ι : Type*) [DecidableEq ι] where
  P : Params
  X : Chars ι
  Γ : GammaData P X
  CH : ℝ
  CH_nonneg : 0 ≤ CH
  K : Kernel X (3 / 4 - P.θ) CH
  S : Local P
  u : Nat.Primes → ℝ
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  u_le : ∀ p : Nat.Primes, |u p| ≤ κ / (p : ℝ)

namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def tCint (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) : ℂ :=
  conj (A.X.val ν p) * (2 * Real.pi : ℂ)⁻¹ *
    (A.Γ.fb Dp Dm ν t * (p : ℂ) ^ pt A.P.θ t - A.Γ.fb Dp Dm (A.X.bar ν) t * (p : ℂ) ^ (-pt A.P.θ t))

def tC (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℂ :=
  ((Real.log p / Real.sqrt p : ℝ) : ℂ) * ∑' ν, ∫ t, A.tCint Dp Dm p ν t

def tr (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℝ := (A.tC Dp Dm p).re

def trace (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℝ := A.tr Dp Dm p + A.u p

def Uterm (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  (A.S.s p (k + 2) (T p) : ℂ) * A.X.val i p ^ (k + 2) *
    (p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z))) / ((k : ℂ) + 2)

def U (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) : ℂ := ∑' p : Nat.Primes, ∑' k : ℕ, A.Uterm T i z p k

def Lin (i : ι) (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))

def Iint (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) (ν : ι) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb Dp Dm ν t * A.K.H i ν (1 + z - pt A.P.θ t) -
    A.Γ.fb Dp Dm (A.X.bar ν) t * A.K.H i ν (1 + z + pt A.P.θ t))

def Int (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) : ℂ := ∑' ν, ∫ t, A.Iint Dp Dm i z ν t

def T (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  A.U (A.trace Dp Dm) i z + A.Lin i z + A.Int Dp Dm i z

end Data
end Selberg.Reflection
