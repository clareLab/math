module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace B0042.Statements

open Matrix
open scoped ComplexOrder

abbrev Idx {κ : Type} (d : κ → ℕ) : Type := (i : κ) → Fin (d i)

abbrev IdxIn {κ : Type} (d : κ → ℕ) (S : Finset κ) : Type := (i : {i // i ∈ S}) → Fin (d i.1)

abbrev IdxOut {κ : Type} (d : κ → ℕ) (S : Finset κ) : Type := (i : {i // i ∉ S}) → Fin (d i.1)

def join {κ : Type} [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) (u : IdxIn d S) (v : IdxOut d S) :
    Idx d :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩

def projIn {κ : Type} {d : κ → ℕ} (S : Finset κ) (x : Idx d) : IdxIn d S := fun i => x i.1

def projOut {κ : Type} {d : κ → ℕ} (S : Finset κ) (x : Idx d) : IdxOut d S := fun i => x i.1

def reshape {κ : Type} [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) (ψ : Idx d → ℂ) :
    Matrix (IdxIn d S) (IdxOut d S) ℂ :=
  fun u v => ψ (join S u v)

noncomputable def eigval {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (ψ : Idx d → ℂ) : IdxIn d S → ℝ :=
  (isHermitian_mul_conjTranspose_self (reshape S ψ)).eigenvalues

noncomputable def eigvec {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (ψ : Idx d → ℂ) (j : IdxIn d S) : IdxIn d S → ℂ :=
  ⇑((isHermitian_mul_conjTranspose_self (reshape S ψ)).eigenvectorBasis j)

noncomputable def entropy {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (ψ : Idx d → ℂ) : ℝ :=
  ∑ j, Real.negMulLog (eigval S ψ j)

noncomputable def flow {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X : Finset κ)
    (ψ : Idx d → ℂ) (t : ℝ) : Idx d → ℂ := fun x =>
  ∑ j, Complex.exp (Complex.I * t * Real.log (eigval X ψ j)) * eigvec X ψ j (projIn X x) *
    ∑ u, star (eigvec X ψ j u) * ψ (join X u (projOut X x))

noncomputable def tensorPow {κ : Type} {d : κ → ℕ} (ψ : Idx d → ℂ) (n : ℕ)
    (x : Fin n → Idx d) : ℂ :=
  ∏ k, ψ (x k)

def marginal {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    Matrix (Fin n → IdxIn d S) (Fin n → IdxIn d S) ℂ :=
  fun u u' => ∑ v : Fin n → IdxOut d S,
    σ (fun k => join S (u k) (v k)) (fun k => join S (u' k) (v k))

def MarginalBound {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) (R : ℝ) : Prop :=
  (marginal S σ * marginal S σ).trace.re ≤ Real.exp (-(n * R)) ∨
    (Real.exp (-(n * R)) • (1 : Matrix (Fin n → IdxIn d S) (Fin n → IdxIn d S) ℂ) -
      marginal S σ).PosSemidef

noncomputable def sExp (Δ : ℝ) (D : ℕ) : ℝ := min (1 / 8) (Δ / (8 * D))

noncomputable def tau (K t₀ Δ : ℝ) (D : ℕ) : ℝ :=
  min (min (|t₀| / 2) (1 / (4 * Real.pi))) (sExp Δ D * Δ / (4 * K * (D : ℝ) ^ sExp Δ D))

noncomputable def gamma (K t₀ Δ : ℝ) (D : ℕ) : ℝ :=
  5 / 4 * sExp Δ D * Δ * tau K t₀ Δ D * Real.exp (-(4 * Real.pi * |t₀|))

noncomputable def gap (K t₀ Δ : ℝ) (D : ℕ) : ℝ := gamma K t₀ Δ D / 2

noncomputable def radius (K t₀ Δ : ℝ) (D : ℕ) : ℝ :=
  min (min (tau K t₀ Δ D / 16) (gamma K t₀ Δ D / (4 * K ^ 2))) (1 / (2 * K))

noncomputable def decayRate (K t₀ Δ : ℝ) (D : ℕ) : ℝ :=
  gamma K t₀ Δ D * radius K t₀ Δ D / 16

noncomputable def logReduced {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (ψ : Idx d → ℂ) : Matrix (IdxIn d S) (IdxIn d S) ℂ :=
  ∑ j, (Real.log (eigval S ψ j) : ℂ) • vecMulVec (eigvec S ψ j) (star (eigvec S ψ j))

def tensorOne {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    (A : Matrix (IdxIn d S) (IdxIn d S) ℂ) : Matrix (Idx d) (Idx d) ℂ :=
  fun x y => if projOut S x = projOut S y then A (projIn S x) (projIn S y) else 0

noncomputable def modularCommutator {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (X Y : Finset κ) (ψ : Idx d → ℂ) : ℂ :=
  -Complex.I * ((tensorOne X (logReduced X ψ) * vecMulVec ψ (star ψ) -
      vecMulVec ψ (star ψ) * tensorOne X (logReduced X ψ)) * tensorOne Y (logReduced Y ψ)).trace

noncomputable def theta (K L J : ℝ) (DX DY : ℕ) : ℝ :=
  min (min (|J| / (4 * K ^ 2 * (L * DX + (1 + Real.log DY) / 2))) (J ^ 2 / (16 * K ^ 3)))
    (1 / (2 * K))

noncomputable def t0 (K L J : ℝ) (DX DY : ℕ) : ℝ :=
  if 0 < J then -theta K L J DX DY else theta K L J DX DY

noncomputable def Delta (K L J : ℝ) (DX DY : ℕ) : ℝ := theta K L J DX DY * |J| / 2

/-- R0095 Entropy drop along a modular flow defeats simultaneous smoothing of two marginals: let ψ
  be a unit vector in ⊗_i ℂ^{d_i} over finitely many parties i, with marginals ρ_S and von Neumann
  entropies S(ρ_S) in natural logarithms; for party sets X, Y let D = Π_{i ∈ Y} d_i, ψ_t = (ρ_X^{it}
  ⊗ 1)ψ the modular flow, K > 0 with log(λ/λ′) ≤ K for nonzero eigenvalues λ, λ′ of ρ_X, and t₀ real
  and Δ > 0 such that ψ_{t₀} has entropy at most S(ρ_Y) − Δ on Y; let s = min(1/8, Δ/(8D)), τ =
  min(|t₀|/2, 1/(4π), sΔ/(4KD^s)), γ = (5/4)sΔτe^{−4π|t₀|}, δ = γ/2, r = min(τ/16, γ/(4K²), 1/(2K))
  and c = γr/16; then for all n every σ ⪰ 0 with Tr σ ≤ 1 on n copies whose marginal σ_S on the
  copies of S, for S = X, Y, has purity or largest eigenvalue at most e^{−n(S(ρ_S) − δ)} has
  ⟨ψ^{⊗n}, σψ^{⊗n}⟩ in [0, e^{−cn}] -/
def EntropyDropDefeatsSmoothing : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ψ : Idx d → ℂ) (X Y : Finset κ)
    (K t₀ Δ : ℝ), star ψ ⬝ᵥ ψ = 1 → 0 < K →
    (∀ j k, eigval X ψ j ≠ 0 → eigval X ψ k ≠ 0 →
      Real.log (eigval X ψ j) - Real.log (eigval X ψ k) ≤ K) →
    0 < Δ → entropy Y (flow X ψ t₀) ≤ entropy Y ψ - Δ →
    let D := Fintype.card (IdxIn d Y)
    ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
      σ.trace.re ≤ 1 →
      MarginalBound X σ (entropy X ψ - gap K t₀ Δ D) →
      MarginalBound Y σ (entropy Y ψ - gap K t₀ Δ D) →
      (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).im = 0 ∧
        0 ≤ (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ∧
        (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ≤ Real.exp (-(decayRate K t₀ Δ D * n))

/-- R0096 A nonzero modular commutator of two marginals defeats their simultaneous smoothing: with
  ψ, ρ_S, S(ρ_S), X, Y, D and K as in R0095, let L ≥ −log ν for all nonzero eigenvalues ν of ρ_Y,
  D_X = Π_{i ∈ X} d_i, and J = i⟨ψ, [log ρ_X ⊗ 1, log ρ_Y ⊗ 1]ψ⟩ the modular commutator of X and Y;
  then J is real, and if J ≠ 0, then with A = L D_X + (1 + log D)/2, θ = min(|J|/(4K²A), J²/(16K³),
  1/(2K)), t₀ = −θ if J > 0 and t₀ = θ if J < 0, Δ = θ|J|/2, and δ and c computed from K, t₀, Δ and
  D by the formulas of R0095, the conclusion of R0095 holds -/
def ModularCommutatorDefeatsSmoothing : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ψ : Idx d → ℂ) (X Y : Finset κ)
    (K L : ℝ), star ψ ⬝ᵥ ψ = 1 → 0 < K →
    (∀ j k, eigval X ψ j ≠ 0 → eigval X ψ k ≠ 0 →
      Real.log (eigval X ψ j) - Real.log (eigval X ψ k) ≤ K) →
    (∀ j, eigval Y ψ j ≠ 0 → -Real.log (eigval Y ψ j) ≤ L) →
    let J := (modularCommutator X Y ψ).re
    let D := Fintype.card (IdxIn d Y)
    let t₀ := t0 K L J (Fintype.card (IdxIn d X)) D
    let Δ := Delta K L J (Fintype.card (IdxIn d X)) D
    (modularCommutator X Y ψ).im = 0 ∧
      (J ≠ 0 → ∀ (n : ℕ) (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ), σ.PosSemidef →
        σ.trace.re ≤ 1 →
        MarginalBound X σ (entropy X ψ - gap K t₀ Δ D) →
        MarginalBound Y σ (entropy Y ψ - gap K t₀ Δ D) →
        (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).im = 0 ∧
          0 ≤ (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ∧
          (star (tensorPow ψ n) ⬝ᵥ (σ *ᵥ tensorPow ψ n)).re ≤
            Real.exp (-(decayRate K t₀ Δ D * n)))

end B0042.Statements
