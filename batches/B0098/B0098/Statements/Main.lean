module

public import B0036.Statements.Main
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

namespace B0098.Statements

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

section Defs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Subnormalised (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace.re ≤ 1

noncomputable def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (CFC.sqrt ρ * CFC.sqrt σ) + Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))

noncomputable def purifiedDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - fidelity ρ σ ^ 2)

noncomputable def traceDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2 + |ρ.trace.re - σ.trace.re| / 2

open Classical in
noncomputable def lamMax (M : Matrix ι ι ℂ) : ℝ :=
  if h : M.IsHermitian then ⨆ i, h.eigenvalues i else 0

noncomputable def minEntropy (M : Matrix ι ι ℂ) : EReal :=
  if lamMax M ≤ 0 then ⊤ else ((-Real.log (lamMax M) : ℝ) : EReal)

noncomputable def smoothMinEntropy (ε : ℝ) (ρ : Matrix ι ι ℂ) : EReal :=
  ⨆ (τ : Matrix ι ι ℂ) (_ : Subnormalised τ ∧ purifiedDistance ρ τ ≤ ε), minEntropy τ

noncomputable def smoothMinEntropyTrace (ε : ℝ) (ρ : Matrix ι ι ℂ) : EReal :=
  ⨆ (τ : Matrix ι ι ℂ) (_ : Subnormalised τ ∧ traceDistance ρ τ ≤ ε), minEntropy τ

open Classical in
noncomputable def entropyOf (M : Matrix ι ι ℂ) : ℝ :=
  if h : M.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

end Defs

section Parties

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

abbrev Cfg (X : Λ → Type) : Type := (i : Λ) → X i

abbrev CfgIn (X : Λ → Type) (S : Finset Λ) : Type := (i : {i // i ∈ S}) → X i

abbrev CfgOut (X : Λ → Type) (S : Finset Λ) : Type := (i : {i // i ∉ S}) → X i

def join (X : Λ → Type) (S : Finset Λ) (u : CfgIn X S) (v : CfgOut X S) : Cfg X :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩

def marginal (X : Λ → Type) [∀ i, Fintype (X i)] (S : Finset Λ)
    (ρ : Matrix (Cfg X) (Cfg X) ℂ) : Matrix (CfgIn X S) (CfgIn X S) ℂ :=
  fun u u' => ∑ v : CfgOut X S, ρ (join X S u v) (join X S u' v)

def Laminar (F : Finset (Finset Λ)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

def Crossing (S T : Finset Λ) : Prop :=
  (S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty ∧ (Finset.univ \ (S ∪ T)).Nonempty

variable (Λ) in
def SimultaneousSmoothing (F : Finset (Finset Λ)) : Prop :=
  ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
      ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧ purifiedDistance ρ σ ≤ g ε ∧
        ∀ S ∈ F, smoothMinEntropy ε (marginal X S ρ) ≤ minEntropy (marginal X S σ)

variable (Λ) in
def SimultaneousSmoothingPure (F : Finset (Finset Λ)) : Prop :=
  ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, Subnormalised σ ∧
        purifiedDistance (vecMulVec ψ (star ψ)) σ ≤ g ε ∧
        ∀ S ∈ F, smoothMinEntropy ε (marginal X S (vecMulVec ψ (star ψ))) ≤
          minEntropy (marginal X S σ)

def tensorPow (X : Λ → Type) (n : ℕ) (ρ : Matrix (Cfg X) (Cfg X) ℂ) :
    Matrix (Cfg fun i => Fin n → X i) (Cfg fun i => Fin n → X i) ℂ :=
  fun x y => ∏ k : Fin n, ρ (fun i => x i k) (fun i => y i k)

end Parties

/-- R0227 Simultaneous smoothing of marginals holds exactly for laminar families, by one contraction
  within purified distance |F|√(2ε): with P the purified distance, Δ the generalized trace distance,
  H_min the min-entropy and H^ε_min and H^{ε,Δ}_min the smooth min-entropies over the subnormalized
  states within purified distance, respectively generalized trace distance, at most ε, for every
  finite set Λ of parties and every family F of subsets of Λ, F is laminar if and only if there is a
  function g with g(ε) → 0 as ε → 0⁺ such that for all finite-dimensional spaces of the parties,
  every subnormalized state ρ and every ε > 0 some subnormalized state σ has P(ρ, σ) ≤ g(ε) and
  H_min(S)_σ ≥ H^ε_min(S)_ρ for all S in F; and if F is laminar, then for all finite-dimensional
  spaces of the parties, every subnormalized state ρ and every ε > 0 there is a matrix N with
  N*N ≤ 1 such that P(ρ, NρN*) ≤ |F|√(2ε) and H_min(S)_{NρN*} ≥ H^{ε,Δ}_min(S)_ρ for all S in F -/
def SmoothingLaminarFamilies : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    (Laminar F ↔ SimultaneousSmoothing Λ F) ∧
    (Laminar F →
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
        ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
          purifiedDistance ρ (N * ρ * Nᴴ) ≤ F.card * Real.sqrt (2 * ε) ∧
          ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
            minEntropy (marginal X S (N * ρ * Nᴴ)))

/-- R0228 Simultaneous smoothing of the marginals of pure states holds exactly for cross-free
  families, by a pure state within purified distance |F|√(2ε): with P, Δ, H_min, H^ε_min and
  H^{ε,Δ}_min as in R0227, for every finite set Λ of parties and every family F of subsets of Λ, F
  is cross-free if and only if there is a function g with g(ε) → 0 as ε → 0⁺ such that for all
  finite-dimensional spaces of the parties, every vector ψ with ‖ψ‖ ≤ 1 and every ε > 0 some
  subnormalized state σ has P(ψψ*, σ) ≤ g(ε) and H_min(S)_σ ≥ H^ε_min(S)_{ψψ*} for all S in F; and
  if F is cross-free, then for all finite-dimensional spaces of the parties, every vector ψ with
  ‖ψ‖ ≤ 1 and every ε > 0 there is a vector φ with ‖φ‖ ≤ ‖ψ‖ such that P(ψψ*, φφ*) ≤ |F|√(2ε) and
  H_min(S)_{φφ*} ≥ H^{ε,Δ}_min(S)_{ψψ*} for all S in F -/
def SmoothingPureStates : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    ((∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) ↔ SimultaneousSmoothingPure Λ F) ∧
    ((∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) →
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 → ∀ ε : ℝ, 0 < ε →
        ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
          purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
            F.card * Real.sqrt (2 * ε) ∧
          ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
            minEntropy (marginal X S (vecMulVec φ (star φ))))

/-- R0229 Every laminar family of marginals of a multipartite state is simultaneously typical: with
  S(T)_ρ the von Neumann entropy in bits of the marginal of ρ on T, for finitely many parties with
  finite-dimensional spaces, every state ρ, every laminar family L of sets of parties, every ε > 0
  and every δ > 0 there is N such that for every n ≥ N some state Ψ on n copies of every party has
  ‖Ψ − ρ^{⊗n}‖₁ ≤ ε and Tr Ψ_T² ≤ 2^{−n(S(T)_ρ − δ)} for all T in L, with Ψ_T the marginal of Ψ on
  the copies of the parties in T -/
def LaminarTypicality : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (ρ : Matrix (Cfg X) (Cfg X) ℂ), ρ.PosSemidef → ρ.trace = 1 →
    ∀ L : Finset (Finset Λ), Laminar L → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Ψ : Matrix (Cfg fun i => Fin n → X i) (Cfg fun i => Fin n → X i) ℂ,
        Ψ.PosSemidef ∧ Ψ.trace = 1 ∧ traceNorm (Ψ - tensorPow X n ρ) ≤ ε ∧
        ∀ T ∈ L, (marginal (fun i => Fin n → X i) T Ψ *
            marginal (fun i => Fin n → X i) T Ψ).trace.re ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropyOf (marginal X T ρ) / Real.log 2 - δ)))

end B0098.Statements
