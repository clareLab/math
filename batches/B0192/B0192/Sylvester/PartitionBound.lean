module

public import B0192.Sylvester.Partition

public section

namespace B0192

open Matrix

universe u v

theorem columnRank_le_of_partition {D E α : Type*} [DivisionRing D] [DivisionRing E]
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (b : ι → α) (c : κ → α) (A : Matrix ι κ D) (B : Matrix ι κ E)
    (hz : ∀ i j, b i ≠ c j → A i j = 0 ∧ B i j = 0)
    (he : ∀ x (μ : Type u) (ν : Type v) [Fintype μ] [Fintype ν]
      (f : μ → ι) (g : ν → κ), (∀ i, b (f i) = x) → (∀ j, c (g j) = x) →
        columnRank (A.submatrix f g) ≤ columnRank (B.submatrix f g)) :
    columnRank A ≤ columnRank B := by
  classical
  suffices ∀ s : Finset α, (∀ i, b i ∈ s) → columnRank A ≤ columnRank B from
    this (Finset.univ.image b) fun i => Finset.mem_image_of_mem b (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on generalizing ι κ with
  | empty =>
    intro h
    have : IsEmpty ι := ⟨fun i => Finset.notMem_empty _ (h i)⟩
    rw [Subsingleton.elim A 0, columnRank_eq_innerRank, innerRank_zero]
    exact Nat.zero_le _
  | @insert x s _ ih =>
    intro h
    let p (i : ι) := b i = x
    let q (j : κ) := c j = x
    have h₀ (i j) (hn : ¬ (p i ↔ q j)) := hz i j fun hh => hn (by unfold p q; rw [hh])
    rw [columnRank_partition A p q (fun i j h' => (h₀ i j h').1),
      columnRank_partition B p q (fun i j h' => (h₀ i j h').2)]
    refine Nat.add_le_add (he x _ _ _ _ (fun i => i.2) (fun j => j.2)) ?_
    apply ih (fun i => b i.val) (fun j => c j.val)
    · exact fun i j => hz i.val j.val
    · exact fun y μ ν _ _ f g => he y μ ν (fun i => (f i).val) (fun j => (g j).val)
    · exact fun i => (Finset.mem_insert.mp (h i)).resolve_left i.2

end B0192
