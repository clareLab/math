module

public import B0155.Chain.Eigenfunction

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

theorem triangularPrism_adj (u v : Fin 6) :
    triangularPrism.Adj u v ↔
      (u.val / 2 ≠ v.val / 2 ∧ u.val % 2 = v.val % 2) ∨
        (u.val % 2 ≠ v.val % 2 ∧ u.val / 2 = v.val / 2) := by
  rw [triangularPrism, SimpleGraph.comap_adj, SimpleGraph.boxProd_adj]
  simp only [SimpleGraph.top_adj, finProdFinEquiv_symm_apply, ne_eq, Fin.ext_iff,
    Fin.coe_divNat, Fin.coe_modNat]

instance : DecidableRel triangularPrism.Adj := fun u v =>
  decidable_of_iff _ (triangularPrism_adj u v).symm

abbrev prismRates : Matrix (Fin 6) (Fin 6) ℝ := unitRates triangularPrism

def prismLayerSign (v : Fin 6) : ℤ := if v.val % 2 = 0 then 1 else -1

def prismColumnCorrelation (u v : Fin 6) : ℤ := if u.val / 2 = v.val / 2 then 2 else -1

def prismWalkTable (a : Fin 6) (j : Fin 4) (b : Fin 6) : ℤ :=
  ![1, prismLayerSign a * prismLayerSign b, prismColumnCorrelation a b,
    prismLayerSign a * prismLayerSign b * prismColumnCorrelation a b] j

def prismWalkEigenvalue : Fin 4 → ℤ := ![0, 2, 3, 5]

theorem prismWalkTable_eigen : ∀ a : Fin 6, ∀ j : Fin 4, ∀ i : Fin 6,
    ∑ r, (if triangularPrism.Adj i r then prismWalkTable a j i - prismWalkTable a j r else 0) =
      prismWalkEigenvalue j * prismWalkTable a j i := by
  decide +kernel

theorem prismWalkTable_sum : ∀ a b : Fin 6,
    ∑ j, prismWalkTable a j b = if b = a then 6 else 0 := by
  decide +kernel

def prismWalkDensity (u v : ℝ) (a b : Fin 6) : ℝ :=
  (1 + u * (prismLayerSign a * prismLayerSign b : ℤ)) *
    (1 + v * (prismColumnCorrelation a b : ℤ)) / 6

theorem exp_neg_five_mul_eq (t : ℝ) :
    Real.exp (-(5 * t)) = Real.exp (-(2 * t)) * Real.exp (-(3 * t)) := by
  rw [← Real.exp_add]
  ring_nf

theorem prism_walk_row (k : ℕ) (t : ℝ) (x y : Fin k → Fin 6) :
    transitionMatrix (generator (independentWalksRates k prismRates)) t x y =
      ∏ ν, prismWalkDensity (Real.exp (-2 * t)) (Real.exp (-3 * t)) (x ν) (y ν) := by
  rw [transitionMatrix_independentWalks_unitRates_apply triangularPrism prismWalkTable
    prismWalkEigenvalue (N := 6) (by norm_num) prismWalkTable_eigen prismWalkTable_sum t x y]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fin.sum_univ_four]
  simp [prismWalkTable, prismWalkEigenvalue, prismWalkDensity, exp_neg_five_mul_eq]
  ring

end

end B0155
