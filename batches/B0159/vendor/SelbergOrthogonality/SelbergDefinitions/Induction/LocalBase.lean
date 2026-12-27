module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Polynomial.Vieta
public import SelbergDefinitions.Automorphic.Local.Char
public import SelbergDefinitions.Induction.Finite

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel
variable {p n : ℕ} [Fact p.Prime]

abbrev Mat (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℚ_[p]

abbrev G (p n : ℕ) [Fact p.Prime] := GL (Fin n) ℚ_[p]

abbrev K (p n : ℕ) [Fact p.Prime] := congr (p := p) n 0

def B (p n : ℕ) [Fact p.Prime] : Subgroup (G p n) where
  carrier := {g | g.val.IsUpperTriangular}
  one_mem' := blockTriangular_one
  mul_mem' := fun ha hb => Matrix.BlockTriangular.mul ha hb
  inv_mem' := by
    intro a ha
    change (a⁻¹).val.IsUpperTriangular
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular ha

def value (a : Fin n → ℂ) (b : G p n) : ℂ := ∏ i, a i ^ (b.val i i).valuation

def vector (a : Fin n → ℂ) (g : G p n) : ℂ := value a (Classical.epsilon (fun b => b ∈ B p n ∧ ∃ k ∈ K p n, g = b*k))

end Selberg.Induction.PadicModel
