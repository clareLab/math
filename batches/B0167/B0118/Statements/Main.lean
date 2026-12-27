module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0118

open Matrix
open scoped ComplexOrder

def IsWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  w.IsSymm ∧ (∀ i, w i i = 0) ∧ ∀ i j, 0 ≤ w i j

def laplacian {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, w i j) - w

noncomputable def interchangeOperator {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (w : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ι ι ℂ :=
  ∑ i, ∑ j, if i < j then
    ((w i j : ℝ) : ℂ) • (1 - ((ρ (Equiv.swap i j) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ))
    else 0

def swapOperator (p : ℕ) {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    Matrix (V → Fin p) (V → Fin p) ℂ :=
  fun c c' => if c' = c ∘ Equiv.swap i j then 1 else 0

noncomputable def quantumCutHamiltonian (p : ℕ) {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Fin p) (Fin n → Fin p) ℂ :=
  ∑ i, ∑ j, if i < j then ((w i j : ℝ) : ℂ) • (1 - swapOperator p i j) else 0

noncomputable def swapEnergy (p : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (ψ : (V → Fin p) → ℂ) (i j : V) : ℝ :=
  (∑ c, star (ψ c) * (ψ c - ψ (c ∘ Equiv.swap i j))).re

noncomputable def supportSize {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w e.1 e.2 ≠ 0).card

noncomputable def twoParticleVector {V : Type} [Fintype V] [DecidableEq V] (u : V → V → ℝ) :
    (V → Fin 2) → ℂ :=
  fun c => ∑ x, ∑ y,
    if x ≠ y ∧ c = (fun z => if z = x ∨ z = y then 1 else 0) then ((u x y / 2 : ℝ) : ℂ) else 0


namespace Statements

/-- R0281 Comparison of interchange processes through random walks with constant 146: for all
  symmetric nonnegative weights v_ij, w_ij (1 ≤ i, j ≤ n) with zero diagonal whose Laplacians
  satisfy L_v ≤ L_w and every finite-dimensional unitary representation ρ of the symmetric group
  S_n, Σ_{i<j} v_ij (I − ρ(τ_ij)) ≤ 146 Σ_{i<j} w_ij (I − ρ(τ_ij)) in the Loewner order, where τ_ij
  is the transposition of i and j -/
def InterchangeComparison : Prop :=
  ∀ (n : ℕ) (v w : Matrix (Fin n) (Fin n) ℝ), IsWeight v → IsWeight w →
    (laplacian w - laplacian v).PosSemidef →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ),
      ((146 : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v).PosSemidef

/-- R0282 Linear-size quantum cut sparsifiers in every local dimension up to P: for all n ≥ 2 and
  P ≥ 2, all symmetric nonnegative weights w_ij (1 ≤ i, j ≤ n) with zero diagonal and every ε ∈
  (0, 1) there are symmetric nonnegative weights w'_ij with zero diagonal, with w'_ij = 0 whenever
  w_ij = 0 and at most 126187200² P² n / ε² of the w'_ij with i < j nonzero, such that for every p
  with 2 ≤ p ≤ P, H = Σ_{i<j} w_ij (I − P_ij) and H' = Σ_{i<j} w'_ij (I − P_ij) on (ℂ^p)^{⊗n}, where
  P_ij exchanges the tensor factors i and j, satisfy (1 − ε)H ≤ H' ≤ (1 + ε)H in the Loewner
  order -/
def LinearSizeSparsifier : Prop :=
  ∀ (n P : ℕ), 2 ≤ n → 2 ≤ P → ∀ (w : Matrix (Fin n) (Fin n) ℝ), IsWeight w →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ w' : Matrix (Fin n) (Fin n) ℝ, IsWeight w' ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
        (supportSize w' : ℝ) ≤ 126187200 ^ 2 * P ^ 2 * n / ε ^ 2 ∧
        ∀ p : ℕ, 2 ≤ p → p ≤ P →
          (quantumCutHamiltonian p w' -
            ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian p w).PosSemidef ∧
          (((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian p w -
            quantumCutHamiltonian p w').PosSemidef

/-- R0283 Powers of swap energies of a state need not be conditionally negative definite: for every
  α > 0 there is an integer m ≥ 3 with (m − 1)^(−α) < min(α, 1), and for every m ≥ 3, with u_xy =
  1/(m − 1) for distinct x, y in the same half of {0, 1} × [m], u_{(0,a),(1,a)} = u_{(1,a),(0,a)} =
  1 and u_xy = 0 otherwise, the vector ψ ∈ (ℂ²)^{⊗({0, 1} × [m])} with amplitude u_xy on the basis
  vector with ones exactly at x ≠ y and zero amplitude elsewhere, c_x = 1 on {0} × [m] and c_x = −1
  on {1} × [m], and d_xy = Re ⟨ψ, (I − P_xy) ψ⟩, where P_xy exchanges the tensor factors x and y, we
  have Σ_x c_x = 0 and Σ_{x,y} c_x c_y d_xy^α = 2m 2^α ((m − 1)(1 − (1 − 1/(m − 1))^α)
  − (m − 1)^(−α)), which is positive when (m − 1)^(−α) < min(α, 1) -/
def SwapEnergyPowerNotConditionallyNegativeDefinite : Prop :=
  ∀ α : ℝ, 0 < α → (∃ m : ℕ, 3 ≤ m ∧ ((m : ℝ) - 1) ^ (-α) < min α 1) ∧
    ∀ m : ℕ, 3 ≤ m →
      let u : Fin 2 × Fin m → Fin 2 × Fin m → ℝ := fun x y =>
        if x.1 = y.1 then (if x.2 = y.2 then 0 else 1 / ((m : ℝ) - 1))
        else if x.2 = y.2 then 1 else 0
      let c : Fin 2 × Fin m → ℝ := fun x => if x.1 = 0 then 1 else -1
      let S : ℝ := ∑ x, ∑ y, c x * c y * swapEnergy 2 (twoParticleVector u) x y ^ α
      ∑ x, c x = 0 ∧
        S = 2 * m * 2 ^ α *
          (((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α)) ∧
        (((m : ℝ) - 1) ^ (-α) < min α 1 → 0 < S)

end Statements

end B0118
