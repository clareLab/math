module

public import B0182.HostKra.PrincipalFace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0182

open Finset

variable {n : ℕ}

theorem append_addNat (a b : Fin n → Bool) (i : Fin n) :
    Fin.append a b (Fin.addNat i n) = b i := by
  rw [show Fin.addNat i n = Fin.natAdd n i from Fin.ext (Nat.add_comm _ _), Fin.append_right]

attribute [local simp] append_addNat

def leftFace (v : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append v (fun _ => false)

def rightFace (v : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append (fun _ => false) v

def transversalVertex (s : Finset (Fin n)) : Fin (n + n) → Bool :=
  Fin.append (fun j => decide (j ∈ s)) (fun j => decide (j ∉ s))

def transversalCube (s : Finset (Fin n)) (i : Fin n) (v : Fin n → Bool) :
    Fin (n + n) → Bool :=
  Fin.append (fun j => if j ∈ s then v j else false)
    (fun j => if j = i then !(v j) else if j ∈ s then false else v j)

theorem isCubeMorphism_transversalCube (s : Finset (Fin n)) (i : Fin n) :
    IsCubeMorphism (transversalCube s i) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : j ∈ s
    · exact Or.inr ⟨j, false, fun v => by simp [transversalCube, h]⟩
    · exact Or.inl ⟨false, fun v => by simp [transversalCube, h]⟩
  · by_cases e : j = i
    · exact Or.inr ⟨j, true, fun v => by simp [transversalCube, e]⟩
    by_cases h : j ∈ s
    · exact Or.inl ⟨false, fun v => by simp [transversalCube, h, e]⟩
    · exact Or.inr ⟨j, false, fun v => by simp [transversalCube, h, e]⟩

theorem transversalCube_injective {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    Function.Injective (transversalCube s i) := by
  intro v w h
  funext j
  by_cases hj : j ∈ s
  · simpa [transversalCube, hj] using congrFun h (Fin.castAdd n j)
  · have hne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simpa [transversalCube, hj, hne] using congrFun h (Fin.natAdd n j)

theorem origin_notMem_range_transversalCube {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    (fun _ => false) ∉ Set.range (transversalCube s i) := by
  rintro ⟨v, h⟩
  have hx := congrFun h (Fin.castAdd n i)
  have hy := congrFun h (Fin.natAdd n i)
  cases hv : v i <;> simp [transversalCube, hi, hv] at hx hy

theorem transversalCube_top {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    transversalCube s i (fun _ => true) = transversalVertex s := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [transversalCube, transversalVertex]
  · by_cases h : j = i
    · simp [transversalCube, transversalVertex, h, hi]
    · simp [transversalCube, transversalVertex, h]

theorem transversalCube_eq_erase {s : Finset (Fin n)} {i : Fin n}
    {v : Fin n → Bool} (hv : v i = false) (h : ∀ j, j ≠ i → v j = true) :
    transversalCube s i v = transversalVertex (s.erase i) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> by_cases he : j = i
  · simp [transversalCube, transversalVertex, he, hv]
  · simp [transversalCube, transversalVertex, he, h j he]
  · simp [transversalCube, transversalVertex, he, hv]
  · simp [transversalCube, transversalVertex, he, h j he]

theorem transversalCube_univ {i : Fin n} {v : Fin n → Bool} (hv : v i = true) :
    transversalCube univ i v = leftFace v := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [transversalCube, leftFace]
  · by_cases h : j = i <;> simp [transversalCube, leftFace, h, hv]

theorem vertexWeight_eq_sum (v : Fin n → Bool) :
    vertexWeight v = ∑ j, if v j then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
  simp [vertexWeight, Fintype.card_subtype]

theorem vertexWeight_transversalCube {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    {v : Fin n → Bool} {j : Fin n} (hji : j ≠ i) (hj : v j = false) :
    vertexWeight (transversalCube s i v) < n := by
  have he : vertexWeight (transversalCube s i v) = vertexWeight (Function.update v i true) := by
    rw [vertexWeight_eq_sum, vertexWeight_eq_sum, Fin.sum_univ_add, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a = i
    · subst a
      cases hvi : v i <;> simp [transversalCube, hi, hvi]
    · by_cases ha : a ∈ s <;> simp [transversalCube, ha, h]
  rw [he, vertexWeight]
  exact lt_of_lt_of_eq (Fintype.card_subtype_lt (x := j) (by simp [hji, hj]))
    (Fintype.card_fin n)

end B0182
