module

public import B0042.Statements.Main
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0110.Statements

open Matrix B0042.Statements
open scoped ComplexOrder ENNReal

open scoped Classical in
noncomputable def eigenvalues {T : Type} [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) :
    T → ℝ :=
  if h : A.IsHermitian then h.eigenvalues else 0

open scoped Classical in
noncomputable def matrixFunction {T : Type} [Fintype T] [DecidableEq T] (f : ℝ → ℂ)
    (A : Matrix T T ℂ) : Matrix T T ℂ :=
  if h : A.IsHermitian then
    ∑ j, f (h.eigenvalues j) • vecMulVec ⇑(h.eigenvectorBasis j) (star ⇑(h.eigenvectorBasis j))
  else 0

def reducedMatrix {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (ρ : Matrix (Idx d) (Idx d) ℂ) : Matrix (IdxIn d S) (IdxIn d S) ℂ :=
  fun u u' => ∑ v, ρ (join S u v) (join S u' v)

noncomputable def vonNeumannEntropy {T : Type} [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) :
    ℝ :=
  ∑ j, Real.negMulLog (eigenvalues A j)

noncomputable def matrixLog {T : Type} [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) :
    Matrix T T ℂ :=
  matrixFunction (fun x => (Real.log x : ℂ)) A

noncomputable def mixedModularCommutator {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (X Y : Finset κ) (ρ : Matrix (Idx d) (Idx d) ℂ) : ℂ :=
  -Complex.I * ((tensorOne X (matrixLog (reducedMatrix X ρ)) * ρ -
      ρ * tensorOne X (matrixLog (reducedMatrix X ρ))) *
    tensorOne Y (matrixLog (reducedMatrix Y ρ))).trace

noncomputable def mixedModularFlow {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (X : Finset κ) (ρ : Matrix (Idx d) (Idx d) ℂ) (t : ℝ) : Matrix (Idx d) (Idx d) ℂ :=
  tensorOne X (matrixFunction (fun x => Complex.exp (Complex.I * t * Real.log x))
      (reducedMatrix X ρ)) * ρ *
    (tensorOne X (matrixFunction (fun x => Complex.exp (Complex.I * t * Real.log x))
      (reducedMatrix X ρ)))ᴴ

def tensorPower {V : Type} (ρ : Matrix V V ℂ) (n : ℕ) : Matrix (Fin n → V) (Fin n → V) ℂ :=
  fun x y => ∏ k, ρ (x k) (y k)

noncomputable def matrixSqrt {T : Type} [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) :
    Matrix T T ℂ :=
  matrixFunction (fun x => (Real.sqrt x : ℂ)) A

noncomputable def fidelity {T : Type} [Fintype T] [DecidableEq T] (ρ σ : Matrix T T ℂ) : ℝ :=
  (matrixSqrt (matrixSqrt ρ * σ * matrixSqrt ρ)).trace.re

def IsDensityMatrix {T : Type} [Fintype T] (ρ : Matrix T T ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def renyiEntropy {T : Type} [Fintype T] [DecidableEq T] (γ : ℝ≥0∞)
    (A : Matrix T T ℂ) : ℝ :=
  if γ = ⊤ then -Real.log (⨆ j, eigenvalues A j)
  else if γ = 0 then Real.log (Finset.univ.filter fun j => eigenvalues A j ≠ 0).card
  else Real.log (∑ j, eigenvalues A j ^ γ.toReal) / (1 - γ.toReal)

noncomputable def lineExponent (α : ℝ≥0∞) : ℝ :=
  if α = 0 ∨ α = ⊤ then 1 / 4
  else if 1 < α then min (1 / 4) ((α.toReal - 1) / (2 * α.toReal))
  else min (1 / 4) ((1 - α.toReal) / (2 * α.toReal))

noncomputable def upperDrop (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  min (Delta K L J DX DY) (4 * DY * (if β = ⊤ then 1 else (β.toReal - 1) / β.toReal))

noncomputable def lowerTime (K L J : ℝ) (DX : ℕ) : ℝ :=
  min (1 / (2 * K)) (|J| / (18 * K ^ 2 * (L * DX + Real.exp L)))

noncomputable def lowerExponent (K L J : ℝ) (β : ℝ≥0∞) (DX : ℕ) : ℝ :=
  min (min (1 / 8) (if β = 0 then 1 / 8 else (1 - β.toReal) / (2 * β.toReal)))
    (lowerTime K L J DX * |J| / (50 * (1 + L ^ 2)))

noncomputable def windowCenter (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  if 1 < β then t0 K L J DX DY
  else if 0 < J then lowerTime K L J DX else -lowerTime K L J DX

noncomputable def windowRadius (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  if 1 < β then tau K (t0 K L J DX DY) (upperDrop K L J β DX DY) DY
  else lowerTime K L J DX / 2

noncomputable def windowGain (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  if 1 < β then sExp (upperDrop K L J β DX DY) DY * upperDrop K L J β DX DY / 4
  else lowerExponent K L J β DX * (3 * lowerTime K L J DX * |J| / 16) / 2

noncomputable def windowSlack (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  if 1 < β then upperDrop K L J β DX DY / 4 else 3 * lowerTime K L J DX * |J| / 16 / 2

noncomputable def renyiWidth (K L J : ℝ) (α β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  min (windowRadius K L J β DX DY) (lineExponent α / Real.pi) / (4 * lineExponent α)

noncomputable def renyiGrowth (K L J : ℝ) (α β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  5 * windowGain K L J β DX DY * renyiWidth K L J α β DX DY *
    Real.exp (-(4 * Real.pi * |windowCenter K L J β DX DY / (4 * lineExponent α)|))

noncomputable def renyiRadius (K L J : ℝ) (α β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  min (min (renyiWidth K L J α β DX DY / 16)
      (renyiGrowth K L J α β DX DY / (4 * (4 * lineExponent α * K) ^ 2)))
    (1 / (2 * (4 * lineExponent α * K)))

noncomputable def renyiSlack (K L J : ℝ) (α β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  min (windowSlack K L J β DX DY) (renyiGrowth K L J α β DX DY / (8 * lineExponent α))

noncomputable def renyiRate (K L J : ℝ) (α β : ℝ≥0∞) (DX DY : ℕ) : ℝ :=
  renyiGrowth K L J α β DX DY * renyiRadius K L J α β DX DY / 32

noncomputable def hermitianCoordinates {V : Type} [Fintype V] [DecidableEq V] (x₀ : V)
    (c : {p : V × V // p ≠ (x₀, x₀)} → ℝ) : Matrix V V ℂ := fun x y =>
  if hxy : x = y then
    if hx : x = x₀ then
      1 - ∑ z : {z : V // z ≠ x₀}, (c ⟨(z.1, z.1), fun h => z.2 (Prod.ext_iff.1 h).1⟩ : ℂ)
    else (c ⟨(x, x), fun h => hx (Prod.ext_iff.1 h).1⟩ : ℂ)
  else
    (((c ⟨(x, y), fun h => hxy ((Prod.ext_iff.1 h).1.trans (Prod.ext_iff.1 h).2.symm)⟩ : ℂ) +
        (c ⟨(y, x), fun h => hxy ((Prod.ext_iff.1 h).2.trans (Prod.ext_iff.1 h).1.symm)⟩ : ℂ)) +
      ((c ⟨(x, y), fun h => hxy ((Prod.ext_iff.1 h).1.trans (Prod.ext_iff.1 h).2.symm)⟩ : ℂ) -
        (c ⟨(y, x), fun h => hxy ((Prod.ext_iff.1 h).2.trans (Prod.ext_iff.1 h).1.symm)⟩ : ℂ)) *
        Complex.I) / 2

noncomputable def traceNorm {T : Type} [Fintype T] [DecidableEq T] (A : Matrix T T ℂ) : ℝ :=
  (matrixSqrt (Aᴴ * A)).trace.re

noncomputable def generalizedFidelity {T : Type} [Fintype T] [DecidableEq T]
    (τ ω : Matrix T T ℂ) : ℝ :=
  traceNorm (matrixSqrt τ * matrixSqrt ω) + Real.sqrt ((1 - τ.trace.re) * (1 - ω.trace.re))

noncomputable def purifiedDistance {T : Type} [Fintype T] [DecidableEq T] (τ ω : Matrix T T ℂ) :
    ℝ :=
  Real.sqrt (1 - generalizedFidelity τ ω ^ 2)

def IsSubnormalized {T : Type} [Fintype T] (ω : Matrix T T ℂ) : Prop :=
  ω.PosSemidef ∧ ω.trace.re ≤ 1

def MinEntropyGE {T : Type} [Fintype T] [DecidableEq T] (ω : Matrix T T ℂ) (h : ℝ) : Prop :=
  (Real.exp (-h) • (1 : Matrix T T ℂ) - ω).PosSemidef

def MinEntropyGESmoothGlobal {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (S : Finset κ) (σ ρ : Matrix (Idx d) (Idx d) ℂ) (ε : ℝ) : Prop :=
  ∀ (ω : Matrix (Idx d) (Idx d) ℂ) (h : ℝ), IsSubnormalized ω → purifiedDistance ρ ω ≤ ε →
    MinEntropyGE (reducedMatrix S ω) h → MinEntropyGE (reducedMatrix S σ) h

def Laminar {κ : Type} (F : Finset (Finset κ)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

def SimultaneousSmoothing (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ)) :
    Prop :=
  ∃ g : ℝ → ℝ, Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ (d : κ → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ), IsSubnormalized ρ → ∀ ε : ℝ, 0 < ε →
      ∃ σ : Matrix (Idx d) (Idx d) ℂ, IsSubnormalized σ ∧ purifiedDistance ρ σ ≤ g ε ∧
        ∀ S ∈ F, MinEntropyGESmoothGlobal S σ ρ ε

/-- R0254 The modular commutator of two marginals is nonzero on an open dense set of full measure
  unless their sets of parties are nested or disjoint: for finitely many parties, party i holding
  ℂ^{d_i} with d_i ≥ 2, sets X and Y of parties, ρ_S the marginal on a set S of a matrix ρ on
  ⊗_i ℂ^{d_i}, Λ_S = log ρ_S ⊗ I and J(ρ) = −i Tr((Λ_X ρ − ρ Λ_X) Λ_Y), some positive definite ρ of
  trace 1 has J(ρ) ≠ 0 if and only if X ∖ Y, X ∩ Y and Y ∖ X are nonempty; and in that case, for
  every x₀ in C = Π_i {1, …, d_i} and the matrix A(c) indexed by C × C with A(c)(x, x) = c(x, x) for
  x ≠ x₀, A(c)(x₀, x₀) = 1 − Σ_{x ≠ x₀} c(x, x) and
  A(c)(x, y) = (c(x, y) + c(y, x))/2 + i(c(x, y) − c(y, x))/2 for x ≠ y, where c is real and indexed
  by the pairs (x, y) ∈ C × C other than (x₀, x₀), the c with A(c) positive definite and J(A(c)) ≠ 0
  form an open set whose closure contains every c with A(c) positive definite, and the c with A(c)
  positive definite and J(A(c)) = 0 form a Lebesgue null set -/
def GenericModularCommutator : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (X Y : Finset κ) (x₀ : Idx d),
    (∀ i, 2 ≤ d i) →
    ((∃ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧ mixedModularCommutator X Y ρ ≠ 0) ↔
      (X \ Y).Nonempty ∧ (X ∩ Y).Nonempty ∧ (Y \ X).Nonempty) ∧
    ((X \ Y).Nonempty → (X ∩ Y).Nonempty → (Y \ X).Nonempty →
      IsOpen {c | (hermitianCoordinates x₀ c).PosDef ∧
        mixedModularCommutator X Y (hermitianCoordinates x₀ c) ≠ 0} ∧
      {c | (hermitianCoordinates x₀ c).PosDef} ⊆
        closure {c | (hermitianCoordinates x₀ c).PosDef ∧
          mixedModularCommutator X Y (hermitianCoordinates x₀ c) ≠ 0} ∧
      MeasureTheory.volume {c | (hermitianCoordinates x₀ c).PosDef ∧
        mixedModularCommutator X Y (hermitianCoordinates x₀ c) = 0} = 0)

/-- R0255 The bounds of R0095 and R0096 hold for mixed states and the root fidelity: with the
  parties, the sets X and Y, D, the copies and the marginals σ_S as in R0095, let ρ be a density
  matrix on ⊗_i ℂ^{d_i}, ρ_S its marginal on S with von Neumann entropy S(ρ_S), for real t let
  ρ(t) = (U_t ⊗ I) ρ (U_t ⊗ I)^* with U_t = ρ_X^{it} on the support of ρ_X and I on its kernel, let
  K > 0 with log λ − log λ′ ≤ K for all nonzero eigenvalues λ, λ′ of ρ_X, and t₀ real and Δ > 0 with
  S(ρ(t₀)_Y) ≤ S(ρ_Y) − Δ, and let δ and c be computed from K, t₀, Δ and D by the formulas of R0095;
  then for every n every positive semidefinite σ of trace at most 1 on n copies such that, for
  S = X, Y, σ_S has purity or largest eigenvalue at most e^{−n(S(ρ_S) − δ)}, has root fidelity
  Tr √(√(ρ^{⊗n}) σ √(ρ^{⊗n})) ≤ e^{−cn/2}; and, with L ≥ −log ν for all nonzero eigenvalues ν of
  ρ_Y, D_X = Π_{i ∈ X} d_i and J = −i Tr((Λ_X ρ − ρ Λ_X) Λ_Y), Λ_S = log ρ_S ⊗ I with log 0 = 0, J
  is real, and if J ≠ 0 the same bound holds with t₀ and Δ of R0096 -/
def MixedSmoothingFails : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ)
    (X Y : Finset κ) (K : ℝ), IsDensityMatrix ρ → 0 < K →
    (∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 → eigenvalues (reducedMatrix X ρ) k ≠ 0 →
      Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K) →
    let D := Fintype.card (IdxIn d Y)
    (∀ (t₀ Δ : ℝ), 0 < Δ →
      vonNeumannEntropy (reducedMatrix Y (mixedModularFlow X ρ t₀)) ≤
        vonNeumannEntropy (reducedMatrix Y ρ) - Δ →
      ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
        σ.trace.re ≤ 1 →
        MarginalBound X σ (vonNeumannEntropy (reducedMatrix X ρ) - gap K t₀ Δ D) →
        MarginalBound Y σ (vonNeumannEntropy (reducedMatrix Y ρ) - gap K t₀ Δ D) →
        fidelity (tensorPower ρ n) σ ≤ Real.exp (-(decayRate K t₀ Δ D * n / 2))) ∧
    (∀ L : ℝ, (∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
        -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L) →
      let J := (mixedModularCommutator X Y ρ).re
      let t₀ := t0 K L J (Fintype.card (IdxIn d X)) D
      let Δ := Delta K L J (Fintype.card (IdxIn d X)) D
      (mixedModularCommutator X Y ρ).im = 0 ∧
      (J ≠ 0 → ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
        σ.trace.re ≤ 1 →
        MarginalBound X σ (vonNeumannEntropy (reducedMatrix X ρ) - gap K t₀ Δ D) →
        MarginalBound Y σ (vonNeumannEntropy (reducedMatrix Y ρ) - gap K t₀ Δ D) →
        fidelity (tensorPower ρ n) σ ≤ Real.exp (-(decayRate K t₀ Δ D * n / 2))))

/-- R0256 A nonzero modular commutator rules out simultaneous smoothing of two marginals tested at
  any Rényi orders, each from above or from below, with explicit constants: with the parties, the
  sets X and Y, the copies and the marginals σ_S as in R0095, let ρ be a density matrix on
  ⊗_i ℂ^{d_i}, with marginals ρ_S, von Neumann entropies S(ρ_S) and
  J = −i Tr((Λ_X ρ − ρ Λ_X) Λ_Y) ≠ 0, Λ_S = log ρ_S ⊗ I, log 0 = 0, let K, L, D, D_X, t₀ and Δ be as
  in R0096 for these marginals, let α, β ∈ [0, ∞] differ from 1, for a positive semidefinite τ with
  eigenvalues τ_j let S_γ(τ) = log(Σ_j τ_j^γ)/(1 − γ) for 0 < γ < ∞, S_∞(τ) = −log max_j τ_j and
  S_0(τ) = log #{j : τ_j ≠ 0}; let a = 1/4 if α ∈ {0, ∞} and a = min(1/4, |α − 1|/(2α)) otherwise;
  if β > 1 let b = 1 for β = ∞ and b = (β − 1)/β otherwise, Δ′ = min(Δ, 4Db), s = min(1/8, Δ′/(8D)),
  t_w = t₀, τ_w = min(|t₀|/2, 1/(4π), sΔ′/(4KD^s)), g = sΔ′/4 and δ_w = Δ′/4; if β < 1 let
  θ₁ = min(1/(2K), |J|/(18K²(LD_X + e^L))), t_w = θ₁ sgn J, s_β = 1/8 for β = 0 and
  s_β = (1 − β)/(2β) otherwise, s = min(1/8, s_β, θ₁|J|/(50(1 + L²))), Δ₁ = 3θ₁|J|/16, τ_w = θ₁/2,
  g = sΔ₁/2 and δ_w = Δ₁/2; let τ′ = min(τ_w, a/π)/(4a), K′ = 4aK, γ′ = 5gτ′e^{−4π|t_w/(4a)|},
  r′ = min(τ′/16, γ′/(4K′²), 1/(2K′)), δ = min(δ_w, γ′/(8a)) and c = γ′r′/32; then for every n every
  density matrix σ on n copies with S_α(σ_X) ≥ n(S(ρ_X) − δ) if α > 1, S_α(σ_X) ≤ n(S(ρ_X) + δ) if
  α < 1, and the same for σ_Y with β and S(ρ_Y), has root fidelity
  Tr √(√(ρ^{⊗n}) σ √(ρ^{⊗n})) ≤ e^{−cn} -/
def RenyiSmoothingFails : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ)
    (X Y : Finset κ) (K L : ℝ) (α β : ℝ≥0∞), IsDensityMatrix ρ → 0 < K → α ≠ 1 → β ≠ 1 →
    (∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 → eigenvalues (reducedMatrix X ρ) k ≠ 0 →
      Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K) →
    (∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
      -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L) →
    let J := (mixedModularCommutator X Y ρ).re
    let DX := Fintype.card (IdxIn d X)
    let D := Fintype.card (IdxIn d Y)
    let δ := renyiSlack K L J α β DX D
    J ≠ 0 → ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), IsDensityMatrix σ →
      (if 1 < α then n * (vonNeumannEntropy (reducedMatrix X ρ) - δ) ≤
          renyiEntropy α (marginal X σ)
        else renyiEntropy α (marginal X σ) ≤ n * (vonNeumannEntropy (reducedMatrix X ρ) + δ)) →
      (if 1 < β then n * (vonNeumannEntropy (reducedMatrix Y ρ) - δ) ≤
          renyiEntropy β (marginal Y σ)
        else renyiEntropy β (marginal Y σ) ≤ n * (vonNeumannEntropy (reducedMatrix Y ρ) + δ)) →
      fidelity (tensorPower ρ n) σ ≤ Real.exp (-(renyiRate K L J α β DX D * n))

/-- R0257 A nonzero modular commutator rules out one-shot simultaneous min-entropy smoothing of two
  marginals, and every family that is not laminar rules out simultaneous smoothing: with ρ, ρ_S,
  S(ρ_S), J ≠ 0, K, L, D, D_X, t₀ and Δ as in R0256, and δ and c computed from K, t₀, Δ and D as in
  R0095, for positive semidefinite τ, ω of trace at most 1 let ‖A‖₁ = Tr √(A^*A),
  F̄(τ, ω) = ‖√τ √ω‖₁ + √((1 − Tr τ)(1 − Tr ω)) be the generalized fidelity and
  P(τ, ω) = √(1 − F̄(τ, ω)²) the purified distance, let L_X = K + log D_X and L_Y = L, and let
  ε > 0, 0 ≤ g < 1 and n satisfy e^{−nδ²/(2(1 + L_S)²)} ≤ ε²/2 for S = X, Y and
  e^{−cn/2} < √(1 − g²); then for S = X, Y some positive semidefinite ω of trace at most 1 on n
  copies has P(ρ^{⊗n}, ω) ≤ ε, P((ρ_S)^{⊗n}, ω_S) ≤ ε and e^{−n(S(ρ_S) − δ)} I − ω_S positive
  semidefinite, and no positive semidefinite σ of trace at most 1 on n copies with P(ρ^{⊗n}, σ) ≤ g
  has both e^{−n(S(ρ_X) − δ)} I − σ_X and e^{−n(S(ρ_Y) − δ)} I − σ_Y positive semidefinite; and for
  every finite set of parties and every family F of sets of parties that is not laminar, with
  H_min(A) = sup{h : e^{−h} I − A positive semidefinite}, there is no function f with f(ε) → 0 as
  ε → 0⁺ such that for all dimensions d_i, every positive semidefinite τ of trace at most 1 and
  every ε > 0 some positive semidefinite σ of trace at most 1 has P(τ, σ) ≤ f(ε) and
  H_min(σ_S) ≥ H_min(ω_S) for every S in F and every positive semidefinite ω of trace at most 1 with
  P(τ, ω) ≤ ε -/
def OneShotSmoothingFails : Prop :=
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ)
      (X Y : Finset κ) (K L : ℝ), IsDensityMatrix ρ → 0 < K →
      (∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 → eigenvalues (reducedMatrix X ρ) k ≠ 0 →
        Real.log (eigenvalues (reducedMatrix X ρ) j) -
          Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K) →
      (∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
        -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L) →
      let J := (mixedModularCommutator X Y ρ).re
      let DX := Fintype.card (IdxIn d X)
      let D := Fintype.card (IdxIn d Y)
      let t₀ := t0 K L J DX D
      let Δ := Delta K L J DX D
      let δ := gap K t₀ Δ D
      let c := decayRate K t₀ Δ D
      J ≠ 0 → ∀ (ε g : ℝ) (n : ℕ), 0 < ε → 0 ≤ g → g < 1 →
        Real.exp (-(n * δ ^ 2 / (2 * (1 + (K + Real.log DX)) ^ 2))) ≤ ε ^ 2 / 2 →
        Real.exp (-(n * δ ^ 2 / (2 * (1 + L) ^ 2))) ≤ ε ^ 2 / 2 →
        Real.exp (-(c * n / 2)) < Real.sqrt (1 - g ^ 2) →
        (∀ S ∈ ({X, Y} : Finset (Finset κ)), ∃ ω : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ,
          IsSubnormalized ω ∧ purifiedDistance (tensorPower ρ n) ω ≤ ε ∧
          purifiedDistance (tensorPower (reducedMatrix S ρ) n) (marginal S ω) ≤ ε ∧
          MinEntropyGE (marginal S ω) (n * (vonNeumannEntropy (reducedMatrix S ρ) - δ))) ∧
        ¬ ∃ σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ, IsSubnormalized σ ∧
          purifiedDistance (tensorPower ρ n) σ ≤ g ∧
          MinEntropyGE (marginal X σ) (n * (vonNeumannEntropy (reducedMatrix X ρ) - δ)) ∧
          MinEntropyGE (marginal Y σ) (n * (vonNeumannEntropy (reducedMatrix Y ρ) - δ))) ∧
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ)),
    ¬ Laminar F → ¬ SimultaneousSmoothing κ F

end B0110.Statements
