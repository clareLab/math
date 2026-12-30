module

public import B0062.Statements.Main
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace B0191.Statements

noncomputable section

open Filter Topology

universe u v

def IsHyperlinear (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (U : G → Matrix.unitaryGroup (Fin n) ℂ),
    0 < n ∧ U 1 = 1 ∧
    (∀ g ∈ F, ∀ h ∈ F, ∑ i, ∑ j, ‖((U (g * h) : Matrix (Fin n) (Fin n) ℂ) -
      (U g : Matrix (Fin n) (Fin n) ℂ) * (U h : Matrix (Fin n) (Fin n) ℂ)) i j‖ ^ 2 ≤ ε * n) ∧
    ∀ g ∈ F, g ≠ 1 → ‖(U g : Matrix (Fin n) (Fin n) ℂ).trace‖ ≤ ε * n

def IsInfranormal {P : Type u} [Group P] (H : Subgroup P) : Prop :=
  Subgroup.closure {t : P | ∀ h ∈ H, t * h * t⁻¹ ∈ H} = ⊤

def prefixAppend (p : List Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => if h : i < p.length then p[i] else x (i - p.length)

def IsPrefixReplacement (σ : Equiv.Perm (ℕ → Bool)) : Prop :=
  ∃ T : List (List Bool × List Bool), (∀ x, ∃ t ∈ T, ∃ y, x = prefixAppend t.1 y) ∧
    ∀ t ∈ T, ∀ y, σ (prefixAppend t.1 y) = prefixAppend t.2 y

def thompsonV : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  Subgroup.closure {σ | IsPrefixReplacement σ}

def thompsonHalf : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  thompsonV ⊓ fixingSubgroup (Equiv.Perm (ℕ → Bool)) {x : ℕ → Bool | x 0 = true}

def halfInclusion : thompsonHalf →* thompsonV :=
  Subgroup.inclusion (show thompsonHalf ≤ thompsonV from inf_le_left)

def halfElementarySubgroup (K : Type) [CommRing K] : Subgroup (B0062.Statements.EL 3
    (MonoidAlgebra K thompsonV)) :=
  Subgroup.closure {g | ∃ (i j : Fin 3) (r : MonoidAlgebra K thompsonV), i ≠ j ∧
    r ∈ Set.range (MonoidAlgebra.mapDomainRingHom K halfInclusion) ∧
    ((g : GL (Fin 3) (MonoidAlgebra K thompsonV)) : Matrix (Fin 3) (Fin 3) _) =
      1 + Matrix.single i j r}

end

end B0191.Statements
