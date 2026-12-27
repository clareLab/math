module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0154

open Finset Real

def IsLaw {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

open Classical in
noncomputable def law {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (s : S) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = s), μ ω

open Classical in
noncomputable def entropy {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) : ℝ :=
  ∑ s ∈ univ.image f, negMulLog (law μ f s)

noncomputable def condEntropy {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) :
    ℝ :=
  entropy μ (fun ω => (f ω, g ω)) - entropy μ g

noncomputable def mutualInfo {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) :
    ℝ :=
  entropy μ f + entropy μ g - entropy μ (fun ω => (f ω, g ω))

noncomputable def condMutualInfo {Ω S T W : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S)
    (g : Ω → T) (h : Ω → W) : ℝ :=
  entropy μ (fun ω => (f ω, h ω)) + entropy μ (fun ω => (g ω, h ω)) - entropy μ h -
    entropy μ (fun ω => (f ω, g ω, h ω))

noncomputable def ingletonDeficit {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] (μ : Ω → ℝ)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) : ℝ :=
  mutualInfo μ U V - condMutualInfo μ U V A - condMutualInfo μ U V B - mutualInfo μ A B

def ErrorTermsLE {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] (μ : Ω → ℝ)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) (t : ℝ) : Prop :=
  condMutualInfo μ U A V ≤ t ∧ condMutualInfo μ V A U ≤ t ∧ condMutualInfo μ U B V ≤ t ∧
    condMutualInfo μ V B U ≤ t

def IsUniformIndep {Ω T : Type} [Fintype Ω] (μ : Ω → ℝ) {d : ℕ} (U : Ω → (Fin d → ZMod 2))
    (W : Ω → T) : Prop :=
  ∀ u w, law μ (fun ω => (U ω, W ω)) (u, w) = law μ W w / 2 ^ d

def restrictParity {d : ℕ} (P : Finset (Fin d)) (u : Fin d → ZMod 2) :
    (Fin d → ZMod 2) × ZMod 2 :=
  (fun i => if i ∈ P then 0 else u i, ∑ i ∈ P, u i)

def PaletteParityLaw (c ε τ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (d : ℕ) (α β : Type) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (U : Ω → (Fin d → ZMod 2)) (P : α → Finset (Fin d))
    (Q : β → Finset (Fin d)),
    let V : Ω → (Fin d → ZMod 2) := fun ω => U ω + Pi.single (Z ω) 1
    let A := fun ω => (X ω, restrictParity (P (X ω)) (U ω))
    let B := fun ω => (Y ω, restrictParity (Q (Y ω)) (U ω))
    let M := mutualInfo μ U V + τ
    IsLaw μ ∧ IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)) ∧
      (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) ∧ 0 < M ∧ condMutualInfo μ U A V ≤ ε * M ∧
      condMutualInfo μ U B V ≤ ε * M ∧ c * ε * log (1 / ε) * M ≤ ingletonDeficit μ U V A B

def IsInducedMatchingPartition {N : ℕ} (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ) :
    Prop :=
  (∀ e ∈ E, ∀ e' ∈ E, col e = col e' → e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
    ∀ x x' y y', (x, y) ∈ E → (x, y') ∈ E → (x', y) ∈ E → col (x, y') = col (x', y) →
      col (x, y) = col (x, y')

def RuzsaSzemerediGraph (N : ℕ) (k s : ℝ) : Prop :=
  ∃ (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ), IsInducedMatchingPartition E col ∧
    k ≤ ((E.image col).card : ℝ) ∧ ∀ i ∈ E.image col, s ≤ ((E.filter fun e => col e = i).card : ℝ)

def RuzsaSzemerediGraphAvg (N : ℕ) (k s : ℝ) : Prop :=
  ∃ (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ), IsInducedMatchingPartition E col ∧
    k ≤ ((E.image col).card : ℝ) ∧ s * ((E.image col).card : ℝ) ≤ (E.card : ℝ)

open Classical in
def LinearDeficitLaw (C c R : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (S₁ S₂ S₃ S₄ : Type)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄),
    IsLaw μ ∧ ErrorTermsLE μ U V A B C ∧ c * R ≤ ingletonDeficit μ U V A B ∧
      condEntropy μ V U ≤ C * R ∧
      ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ exp (C * R)

/-- R0374 Sharp Ingleton deficits of palette parity laws force Ruzsa–Szemerédi graphs with
  N^{1/2+δ} matchings of linear size: with natural logarithms, let c > 0 and δ = c e^{−8/c}/256.
  A palette parity law consists of finite random variables X, Y, Z with Z ∈ {1, …, d}, sets P_X,
  Q_Y ⊆ {1, …, d} depending on X and on Y with P_X ∩ Q_Y = {Z} almost surely, U uniform on 𝔽₂^d
  and independent of (X, Y, Z), V = U + e_Z, A = (X, U off P_X, Σ_{i ∈ P_X} U_i) and
  B = (Y, U off Q_Y, Σ_{i ∈ Q_Y} U_i); if every sufficiently small ε > 0 admits such a law and
  τ ≥ 0 with M = I(U; V) + τ > 0, I(U; A | V), I(U; B | V) ≤ εM and Ingleton deficit at least
  c ε log(1/ε) M, then for some α > 0 and every sufficiently large N some bipartite graph with N
  vertices per side has its edges partitioned into at least N^{1/2+δ} induced matchings of at
  least αN edges each; if arbitrarily small ε > 0 admit a law and τ ≥ 0 satisfying the same
  conditions, then for some α > 0 this holds with 2δ in place of δ for infinitely many N -/
def SharpDeficitForcesInducedMatchings : Prop :=
  ∀ c : ℝ, 0 < c →
    ((∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ) →
      ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 256)) (α * N)) ∧
    ((∀ ε₀ > 0, ∃ ε, 0 < ε ∧ ε < ε₀ ∧ ∃ τ ≥ 0, PaletteParityLaw c ε τ) →
      ∃ α : ℝ, 0 < α ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 128)) (α * N))

/-- R0375 Sharp Ingleton deficits of palette parity laws are equivalent to Ruzsa–Szemerédi graphs
  with N^{1/2+δ} matchings of linear size: with the notation and conventions of R0374, the
  following are equivalent: (1) for some c > 0 every sufficiently small ε > 0 admits a palette
  parity law with I(U; V) > 0, I(U; A | V), I(U; B | V) ≤ ε I(U; V) and Ingleton deficit at
  least c ε log(1/ε) I(U; V); (2) the same with I(U; V) replaced throughout by I(U; V) + τ,
  where τ ≥ 0 may depend on ε; (3) for some α, δ > 0 and every sufficiently large N some
  bipartite graph with N vertices per side has its edges partitioned into at least N^{1/2+δ}
  induced matchings of at least αN edges each; (4) the same with induced matchings of average
  size at least αN; moreover, (4) with given α, δ implies (1) with
  c = δ/(3(1 + 2δ) log(2/min(α, 1))) -/
def SharpDeficitEquivalence : Prop :=
  let c1 := ∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → PaletteParityLaw c ε 0
  let c2 := ∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ
  let c3 := ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)
  let c4 := ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)
  (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧
    ∀ α δ : ℝ, 0 < α → 0 < δ →
      (∃ N₀ : ℕ, ∀ N ≥ N₀, RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)) →
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
        PaletteParityLaw (δ / (3 * (1 + 2 * δ) * log (2 / min α 1))) ε 0

/-- R0376 Linear Ingleton deficits force polynomially many induced matchings of linear size: with
  natural logarithms, let C, c > 0, γ = c²/(512(C + 1)(2C + 1)) and b = 16(C + 1)(2C + 1)/c; for
  some α > 0, all sufficiently large real R and all finite random variables U, V, A, B with
  I(U; A | V), I(V; A | U), I(U; B | V), I(V; B | U) ≤ C, Ingleton deficit at least cR,
  H(V | U) ≤ CR and, for each v, at most e^{CR} values u with Pr(U = u, V = v) > 0, there is a
  bipartite graph with N = ⌈e^{bR}⌉ vertices per side whose edges are partitioned into at least
  N^γ induced matchings of at least αN edges each -/
def LinearDeficitForcesInducedMatchings : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c → ∃ α R₀ : ℝ, 0 < α ∧
    ∀ R ≥ R₀, LinearDeficitLaw C c R →
      let N := ⌈exp (16 * (C + 1) * (2 * C + 1) / c * R)⌉₊
      RuzsaSzemerediGraph N ((N : ℝ) ^ (c ^ 2 / (512 * (C + 1) * (2 * C + 1)))) (α * N)

end B0154
