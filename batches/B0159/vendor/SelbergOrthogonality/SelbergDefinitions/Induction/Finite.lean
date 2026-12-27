module

public import SelbergDefinitions.Automorphic.Cusp.Propagate
public import SelbergDefinitions.Automorphic.JPSS.Coset

@[expose] public section

noncomputable section
open Filter Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS

namespace Selberg.Induction
variable {n : ℕ}

abbrev FinG (n : ℕ) := GL (Fin n) FiniteAdeles

def Upper (b : FinG n) : Prop := (b : Matrix (Fin n) (Fin n) FiniteAdeles).IsUpperTriangular

def diag (v : Place) (b : FinG n) (i : Fin n) : ℚ_[pr v] :=
  eL v (localComponent v b i i)

def normChar (α : ℕ → Fin n → ℂ) (p : ℕ) (i : Fin n) : ℂ :=
  α p i * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))

def component (α : ℕ → Fin n → ℂ) (a : FinG n) (v : Place) : ℂ :=
  ∏ i, normChar α (pr v) i ^ (diag v a i).valuation

def finChar (α : ℕ → Fin n → ℂ) (a : FinG n) : ℂ := ∏ᶠ v, component α a v

def spherical (α : ℕ → Fin n → ℂ) (g : FinG n) : ℂ := finChar α (Classical.epsilon (fun a => Upper a ∧ ∃ k ∈ Kf n, g = a * k))

end Selberg.Induction
