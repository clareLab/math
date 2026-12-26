module

public import B0140.Valid.Cells

@[expose] public section

namespace B0140

abbrev TransducerInput (a : ℕ) := Fin 3 ⊕ (Fin a × Fin 2) ⊕ Fin 9

abbrev TransducerOutput (a : ℕ) := Unit ⊕ (Fin a × Fin 2) ⊕ Fin 20

variable {a : ℕ}

def stepInput (x : TransducerInput a → Bool) (t : ℕ) (b : Fin 2) : Bool :=
  if h : t < a then x (.inr (.inl (⟨t, h⟩, b))) else false

def transducerState (x : TransducerInput a → Bool) : ℕ → Fin 5
  | 0 => (initialCell fun i => x (.inl i)).1
  | t + 1 => (stepCell (transducerState x t) (stepInput x t)).1

def transducerMap (finalMap : Fin 5 → (Fin 9 → Bool) → Fin 20 → Bool)
    (x : TransducerInput a → Bool) : TransducerOutput a → Bool
  | .inl _ => (initialCell fun i => x (.inl i)).2
  | .inr (.inl (t, b)) => (stepCell (transducerState x t) (stepInput x t)).2 b
  | .inr (.inr r) => finalMap (transducerState x a) (fun c => x (.inr (.inr c))) r

def transducerWeight (α : Fin 9 → ℕ) : TransducerInput a → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr c) => α c

theorem transducerState_contraction (x x' : TransducerInput a → Bool) (t : ℕ) :
    bipartiteDistance (transducerState x t) (transducerState x' t) +
      (if (initialCell fun i => x (.inl i)).2 = (initialCell fun i => x' (.inl i)).2
        then 0 else 1) +
      ∑ s ∈ Finset.range t, hammingDistance (stepCell (transducerState x s) (stepInput x s)).2
        (stepCell (transducerState x' s) (stepInput x' s)).2 ≤
    hammingDistance (fun i => x (.inl i)) (fun i => x' (.inl i)) +
      ∑ s ∈ Finset.range t, hammingDistance (stepInput x s) (stepInput x' s) := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact initialCell_contraction _ _
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := stepCell_contraction (transducerState x t) (transducerState x' t)
      (stepInput x t) (stepInput x' t)
    simp only [transducerState]
    omega

theorem sum_fin_stepInput (x x' : TransducerInput a → Bool) :
    ∑ p : Fin a × Fin 2, (if x (.inr (.inl p)) = x' (.inr (.inl p)) then 0 else 1) =
      ∑ s ∈ Finset.range a, hammingDistance (stepInput x s) (stepInput x' s) := by
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun s => hammingDistance (stepInput x s) (stepInput x' s))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hammingDistance, stepInput, dite_eq_left t.isLt]

theorem transducerMap_contraction {finalMap : Fin 5 → (Fin 9 → Bool) → Fin 20 → Bool}
    {α : Fin 9 → ℕ}
    (hfinalMap : ∀ q q' z z', hammingDistance (finalMap q z) (finalMap q' z') ≤
      bipartiteDistance q q' + ∑ c, α c * (if z c = z' c then 0 else 1))
    (x x' : TransducerInput a → Bool) :
    ∑ j, 1 * (if transducerMap finalMap x j = transducerMap finalMap x' j then 0 else 1) ≤
      ∑ i, transducerWeight α i * (if x i = x' i then 0 else 1) := by
  have h := transducerState_contraction x x' a
  have hc : hammingDistance (finalMap (transducerState x a) fun c => x (.inr (.inr c)))
      (finalMap (transducerState x' a) fun c => x' (.inr (.inr c))) ≤
      bipartiteDistance (transducerState x a) (transducerState x' a) +
        ∑ c, α c * (if x (.inr (.inr c)) = x' (.inr (.inr c)) then 0 else 1) :=
    hfinalMap _ _ _ _
  have hin := sum_fin_stepInput x x'
  have hout : ∑ p : Fin a × Fin 2,
      (if transducerMap finalMap x (.inr (.inl p)) = transducerMap finalMap x' (.inr (.inl p))
        then 0 else 1) =
      ∑ s ∈ Finset.range a, hammingDistance (stepCell (transducerState x s) (stepInput x s)).2
        (stepCell (transducerState x' s) (stepInput x' s)).2 := by
    rw [Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun s => hammingDistance
      (stepCell (transducerState x s) (stepInput x s)).2
      (stepCell (transducerState x' s) (stepInput x' s)).2)]
    rfl
  simp only [one_mul, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    transducerWeight]
  rw [hout, hin]
  have key : (if (initialCell fun i => x (.inl i)).2 = (initialCell fun i => x' (.inl i)).2
      then 0 else 1) +
      (∑ s ∈ Finset.range a, hammingDistance (stepCell (transducerState x s) (stepInput x s)).2
          (stepCell (transducerState x' s) (stepInput x' s)).2 +
        hammingDistance (finalMap (transducerState x a) fun c => x (.inr (.inr c)))
          (finalMap (transducerState x' a) fun c => x' (.inr (.inr c)))) ≤
      hammingDistance (fun i => x (.inl i)) (fun i => x' (.inl i)) +
        (∑ s ∈ Finset.range a, hammingDistance (stepInput x s) (stepInput x' s) +
          ∑ c, α c * (if x (.inr (.inr c)) = x' (.inr (.inr c)) then 0 else 1)) := by
    omega
  exact key

end B0140
