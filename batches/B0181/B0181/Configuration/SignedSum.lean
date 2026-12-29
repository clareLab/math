module

public import B0181.Configuration.Conjugation
public import B0181.Configuration.SubsetSums
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open B0178

namespace B0181

inductive SumIndex (n : ℕ) where
  | parameter (i : Fin n)
  | initial (i : Fin n)
  | shifted (i : Fin n)
  | terminal (i : Fin n)
  deriving DecidableEq, Fintype

variable {Λ K A M J T : Type} {n : ℕ}

def signedValue [AddCommGroup K] (v : Λ → K) (u : Bool × Λ) : K :=
  if u.1 then v u.2 else -v u.2

namespace SumIndex

def support : SumIndex n → Finset (Option (Fin n))
  | parameter i => {some i}
  | initial i => insert none ((Finset.Iio i).image some)
  | shifted i => insert none ((Finset.Iio i).image some)
  | terminal i => insert none ((Finset.Ici i).image some)

def offset [AddCommGroup K] (x : Fin n → K) : SumIndex n → K
  | parameter _ => 0
  | initial i => ∑ j ∈ Finset.Iio i, x j
  | shifted i => (∑ j ∈ Finset.Iio i, x j) + x i
  | terminal _ => 0

theorem support_nonempty (i : SumIndex n) : i.support.Nonempty := by
  cases i <;> simp [support]

theorem initial_injective {i j : Fin n} (he : (initial i).support = (initial j).support) :
    i = j := by
  have h (u : Fin n) : some u ∈ (initial i).support ↔ some u ∈ (initial j).support := by rw [he]
  simp [support] at h
  exact le_antisymm (le_of_not_gt fun h' => lt_irrefl _ ((h j).mp h'))
    (le_of_not_gt fun h' => lt_irrefl _ ((h i).mpr h'))

theorem initial_ne_terminal (i j : Fin n) : (initial i).support ≠ (terminal j).support := by
  let k : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  have h₁ : i ≤ k := by simp [k, Fin.le_def]; omega
  have h₂ : j ≤ k := by simp [k, Fin.le_def]; omega
  intro h
  have h₃ : some k ∈ (terminal j).support := by simp [support, h₂]
  rw [← h] at h₃
  simp [support, h₁.not_gt] at h₃

theorem eq_of_support_offset [AddCommGroup K] {x : Fin n → K} (hx : ∀ i, x i ≠ 0)
    {i j : SumIndex n} (hs : i.support = j.support) (ho : offset x i = offset x j) : i = j := by
  have h : none ∈ i.support ↔ none ∈ j.support := by rw [hs]
  cases i <;> cases j <;> simp [support] at h
  · simpa [support] using hs
  · exact congrArg initial (initial_injective hs)
  · have he := initial_injective hs
    subst he
    simp [offset, hx] at ho
  · exact (initial_ne_terminal _ _ hs).elim
  · have he := initial_injective hs
    subst he
    simp [offset, hx] at ho
  · exact congrArg shifted (initial_injective hs)
  · exact (initial_ne_terminal _ _ hs).elim
  · exact (initial_ne_terminal _ _ hs.symm).elim
  · exact (initial_ne_terminal _ _ hs.symm).elim
  · rename_i i j
    have H (u : Fin n) : some u ∈ (terminal i).support ↔ some u ∈ (terminal j).support := by
      rw [hs]
    simp [support] at H
    exact congrArg terminal (le_antisymm ((H j).mpr le_rfl) ((H i).mp le_rfl))

def evaluate [AddCommGroup K] (v : Λ → K) (x : Fin n → K) (y : Option (Fin n) → K) :
    Λ ⊕ SumIndex n → K
  | .inl s => v s
  | .inr i => (∑ j ∈ i.support, y j) + offset x i

theorem exists_injective_evaluate [Finite Λ] [AddCommGroup K] [Infinite K]
    {v : Λ → K} (hv : Function.Injective v) (hv₀ : ∀ s, v s ≠ 0)
    {x : Fin n → K} (hx : ∀ i, x i ≠ 0) :
    ∃ y : Option (Fin n) → K, Function.Injective (evaluate v x y) ∧
      ∀ a, evaluate v x y a ≠ 0 := by
  classical
  let D := insert (0 : K) (Set.range v ∪ Set.range (offset x))
  have hD : D.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  obtain ⟨y, hy⟩ := exists_separating_subsetSums (Finset.univ : Finset (Option (Fin n))) D hD
  have hi (i : SumIndex n) : offset x i ∈ D := .inr (.inr ⟨i, rfl⟩)
  have he (i : SumIndex n) (z : K) (hz : z ∈ D) : evaluate v x y (.inr i) ≠ z := by
    intro h
    have H := hy i.support (Finset.subset_univ _) ∅ (Finset.subset_univ _) _ (hi i) z hz
      (by simpa [evaluate] using h)
    exact (support_nonempty i).ne_empty H.1
  refine ⟨y, ?_, ?_⟩
  · rintro (a | i) (b | j) h
    · exact congrArg Sum.inl (hv h)
    · exact (he j (v a) (.inr (.inl ⟨a, rfl⟩)) h.symm).elim
    · exact (he i (v b) (.inr (.inl ⟨b, rfl⟩)) h).elim
    · obtain ⟨hs, ho⟩ := hy _ (Finset.subset_univ _) _ (Finset.subset_univ _)
        _ (hi i) _ (hi j) h
      exact congrArg Sum.inr (eq_of_support_offset hx hs ho)
  · rintro (a | i)
    · exact hv₀ a
    · exact he i 0 (Set.mem_insert _ _)

end SumIndex

end B0181
