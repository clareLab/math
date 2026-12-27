module

public import B0047.Cut.Instances
public import B0170.Transfer.Boundary

@[expose] public section

namespace B0170

open B0047

section Cells

variable {V : Type} [Fintype V] [DecidableEq V]

def cell (W : Fin 3 → Finset V) (P : (Fin 3 → Bool) → Bool) : Finset V :=
  Finset.univ.filter fun v => P (fun i => decide (v ∈ W i)) = true

theorem cell_congr (W : Fin 3 → Finset V) {P Q : (Fin 3 → Bool) → Bool} (h : ∀ b, P b = Q b) :
    cell W P = cell W Q := by
  ext v
  simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem cell_union (W : Fin 3 → Finset V) (P Q : (Fin 3 → Bool) → Bool) :
    cell W P ∪ cell W Q = cell W fun b => P b || Q b := by
  ext v
  simp [cell]

theorem cell_inter (W : Fin 3 → Finset V) (P Q : (Fin 3 → Bool) → Bool) :
    cell W P ∩ cell W Q = cell W fun b => P b && Q b := by
  ext v
  simp [cell]

theorem disjoint_cell (W : Fin 3 → Finset V) {P Q : (Fin 3 → Bool) → Bool}
    (h : ∀ b, (P b && Q b) = false) : Disjoint (cell W P) (cell W Q) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
  have := h fun i => decide (v ∈ W i)
  rw [hv, hv'] at this
  exact Bool.noConfusion this

theorem cell_proj (W : Fin 3 → Finset V) (i : Fin 3) : cell W (fun b => b i) = W i := by
  ext v
  simp [cell]

theorem eq_cell_of_mem {W : Fin 3 → Finset V} {U : Finset V} {P Q : (Fin 3 → Bool) → Bool}
    (hU : ∀ v, v ∈ U ↔ P (fun i => decide (v ∈ W i)) = true) (hPQ : ∀ b, P b = Q b) :
    U = cell W Q := by
  ext v
  rw [hU, hPQ]
  simp [cell]

theorem cell_union_eq (W : Fin 3 → Finset V) {P Q R : (Fin 3 → Bool) → Bool}
    (hR : ∀ b, (P b || Q b) = R b) : cell W P ∪ cell W Q = cell W R := by
  ext v
  simp [cell, ← hR]

theorem cell_inter_eq (W : Fin 3 → Finset V) {P Q R : (Fin 3 → Bool) → Bool}
    (hR : ∀ b, (P b && Q b) = R b) : cell W P ∩ cell W Q = cell W R := by
  ext v
  simp [cell, ← hR]

variable {h : Finset V → ℝ}

theorem ssa_cell (hS : IsStronglySubadditive h) (W : Fin 3 → Finset V)
    {P Q R T : (Fin 3 → Bool) → Bool} (hR : ∀ b, (P b || Q b) = R b)
    (hT : ∀ b, (P b && Q b) = T b) :
    h (cell W R) + h (cell W T) ≤ h (cell W P) + h (cell W Q) := by
  have := hS (cell W P) (cell W Q)
  rwa [cell_union_eq W hR, cell_inter_eq W hT] at this

theorem weak_monotone_cell (hP : IsSymTable h) (hS : IsStronglySubadditive h)
    (W : Fin 3 → Finset V) {P Q R PR QR : (Fin 3 → Bool) → Bool}
    (hPQ : ∀ b, (P b && Q b) = false) (hPR : ∀ b, (P b && R b) = false)
    (hQR : ∀ b, (Q b && R b) = false) (ePR : ∀ b, (P b || R b) = PR b)
    (eQR : ∀ b, (Q b || R b) = QR b) :
    h (cell W P) + h (cell W Q) ≤ h (cell W PR) + h (cell W QR) := by
  have := hP.weak_monotone hS (disjoint_cell W hPQ) (disjoint_cell W hPR) (disjoint_cell W hQR)
  rwa [cell_union_eq W ePR, cell_union_eq W eQR] at this

theorem monogamy_cell (hM : SatisfiesMonogamy h) (W : Fin 3 → Finset V)
    {P Q R PQ PR QR PQR : (Fin 3 → Bool) → Bool}
    (hPQ : ∀ b, (P b && Q b) = false) (hPR : ∀ b, (P b && R b) = false)
    (hQR : ∀ b, (Q b && R b) = false) (ePQ : ∀ b, (P b || Q b) = PQ b)
    (ePR : ∀ b, (P b || R b) = PR b) (eQR : ∀ b, (Q b || R b) = QR b)
    (ePQR : ∀ b, (PQ b || R b) = PQR b) :
    h (cell W P) + h (cell W Q) + h (cell W R) + h (cell W PQR) ≤
      h (cell W PQ) + h (cell W PR) + h (cell W QR) := by
  have := hM _ _ _ (disjoint_cell W hPQ) (disjoint_cell W hPR) (disjoint_cell W hQR)
  simp only [tripartiteInfo] at this
  rw [cell_union_eq W ePQ, cell_union_eq W ePQR, cell_union_eq W ePR,
    cell_union_eq W eQR] at this
  linarith

def cellA (b : Fin 3 → Bool) : Bool := b 0 && !b 1 && b 2

def cellB (b : Fin 3 → Bool) : Bool := b 0 && b 1 && !b 2

def cellC (b : Fin 3 → Bool) : Bool := !b 0 && b 1 && b 2

def cellG (b : Fin 3 → Bool) : Bool := b 0 && b 1 && b 2

def cellBC (b : Fin 3 → Bool) : Bool := cellB b || cellC b

def cellAG (b : Fin 3 → Bool) : Bool := cellA b || cellG b

def cellBCG (b : Fin 3 → Bool) : Bool := cellBC b || cellG b

def cellABG (b : Fin 3 → Bool) : Bool := cellAG b || cellB b

def cellACG (b : Fin 3 → Bool) : Bool := cellAG b || cellC b

def cellABCG (b : Fin 3 → Bool) : Bool := cellABG b || cellC b

def cellABCDG (b : Fin 3 → Bool) : Bool := b 0 || cellC b

def cellABCDEG (b : Fin 3 → Bool) : Bool := b 0 || b 2

def cellAll (b : Fin 3 → Bool) : Bool := b 0 || b 1 || b 2

theorem seven_cell (hP : IsSymTable h) (hS : IsStronglySubadditive h) (hM : SatisfiesMonogamy h)
    (W : Fin 3 → Finset V) :
    h (cell W cellA) + h (cell W cellB) + h (cell W cellC) + h (cell W cellAll) ≤
      h (cell W fun b => b 0) + h (cell W fun b => b 2) + h (cell W fun b => b 1) := by
  have i1 := weak_monotone_cell (P := cellA) (Q := cellBC) (R := cellG) (PR := cellAG)
    (QR := cellBCG) hP hS W (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have i2 := monogamy_cell (P := cellAG) (Q := cellB) (R := cellC) (PQ := cellABG)
    (PR := cellACG) (QR := cellBC) (PQR := cellABCG) hM W (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have i3 := ssa_cell (P := fun b => b 0) (Q := cellABCG) (R := cellABCDG) (T := cellABG) hS W
    (by decide +kernel) (by decide +kernel)
  have i4 := ssa_cell (P := fun b => b 2) (Q := cellABCDG) (R := cellABCDEG) (T := cellACG) hS W
    (by decide +kernel) (by decide +kernel)
  have i5 := ssa_cell (P := fun b => b 1) (Q := cellABCDEG) (R := cellAll) (T := cellBCG) hS W
    (by decide +kernel) (by decide +kernel)
  linarith

end Cells

section Transfer

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

omit [Fintype L] in
theorem mmiMap_decide {X Y Z : Finset L} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (p : L) :
    mmiMap (fun i => decide (p ∈ ![X ∪ Y, Y ∪ Z, X ∪ Z] i)) =
      fun j => decide (p ∈ ![X, Y, Z, X ∪ Y ∪ Z] j) := by
  have h1 : ¬ (p ∈ X ∧ p ∈ Y) := fun h => Finset.disjoint_left.mp hXY h.1 h.2
  have h2 : ¬ (p ∈ X ∧ p ∈ Z) := fun h => Finset.disjoint_left.mp hXZ h.1 h.2
  have h3 : ¬ (p ∈ Y ∧ p ∈ Z) := fun h => Finset.disjoint_left.mp hYZ h.1 h.2
  funext j
  fin_cases j <;> by_cases hX : p ∈ X <;> by_cases hY : p ∈ Y <;> by_cases hZ : p ∈ Z <;>
    simp_all [mmiMap]

theorem minGeneralizedEntropy_monogamy {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ} (hP : IsSymTable h)
    (hS : IsStronglySubadditive h) (hM : SatisfiesMonogamy h) :
    SatisfiesMonogamy (minGeneralizedEntropy w h) := by
  intro X Y Z hXY hXZ hYZ
  have hc : ∀ x x' : Fin 3 → Bool,
      ∑ j : Fin 4, 1 * (if mmiMap x j = mmiMap x' j then 0 else 1) ≤
        ∑ i : Fin 3, 1 * (if x i = x' i then 0 else 1) := by
    decide +kernel
  have hbd := mmiMap_decide hXY hXZ hYZ
  have key := le_of_contraction_bulk ![X ∪ Y, Y ∪ Z, X ∪ Z] ![X, Y, Z, X ∪ Y ∪ Z] (fun _ => 1)
    (fun _ => 1) mmiMap hbd hc hs hn h (fun W U hU => by
      have e0 : U 0 = cell W cellA :=
        eq_cell_of_mem (P := fun b => mmiMap b 0) (hU 0) (by decide +kernel)
      have e1 : U 1 = cell W cellB :=
        eq_cell_of_mem (P := fun b => mmiMap b 1) (hU 1) (by decide +kernel)
      have e2 : U 2 = cell W cellC :=
        eq_cell_of_mem (P := fun b => mmiMap b 2) (hU 2) (by decide +kernel)
      have e3 : U 3 = cell W cellAll :=
        eq_cell_of_mem (P := fun b => mmiMap b 3) (hU 3) (by decide +kernel)
      have s := seven_cell hP hS hM W
      rw [cell_proj, cell_proj, cell_proj] at s
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Nat.cast_one, one_mul, e0, e1, e2, e3]
      linarith)
  simp [Fin.sum_univ_four, Fin.sum_univ_three] at key
  simp only [tripartiteInfo]
  rw [Finset.union_assoc]
  linarith

end Transfer

end B0170
