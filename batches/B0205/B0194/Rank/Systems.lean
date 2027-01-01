module

public import B0194.Rank.PositivePrimitive
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w z

variable {R : Type u} [Ring R]
  {ι : Type*} {κ : Type v} {μ : Type w} {α β : Type*}
  [Fintype κ] [Fintype μ] [Fintype β]

def ppSolutions (A : Matrix ι κ R) (B : Matrix ι μ R) (M : Type z) [AddCommGroup M]
    [Module R M] : Set (κ → M) :=
  {x | ∃ y : μ → M, ∀ i, (∑ j, A i j • x j) + ∑ j, B i j • y j = 0}

theorem pp_factorization [Fintype ι] (A : Matrix ι κ R) (B : Matrix ι μ R)
    (A' : Matrix α κ R) (B' : Matrix α β R)
    (h : ∀ (M : Type max u v w) [AddCommGroup M] [Module R M],
      ppSolutions A B M ⊆ ppSolutions A' B' M) :
    ∃ (C : Matrix β (κ ⊕ μ) R) (D : Matrix α ι R),
      fromCols A' (0 : Matrix α μ R) = D * fromCols A B + B' * C := by
  classical
  let N := Submodule.span R (Set.range (fromCols A B))
  let p := N.mkQ
  let e (j : κ ⊕ μ) : κ ⊕ μ → R := Pi.single j 1
  have he (r : κ ⊕ μ → R) :
      p r = (∑ j, r (Sum.inl j) • p (e (Sum.inl j))) +
        ∑ j, r (Sum.inr j) • p (e (Sum.inr j)) := by
    have hr : ∑ j, r j • e j = r := by
      funext i
      simp [Finset.sum_apply, e, Pi.single_apply]
    have hh := congrArg p hr
    rw [map_sum, Fintype.sum_sum_type] at hh
    simpa only [map_smul] using hh.symm
  have hx : (fun j => p (e (Sum.inl j))) ∈ ppSolutions A B ((κ ⊕ μ → R) ⧸ N) := by
    refine ⟨fun j => p (e (Sum.inr j)), fun i => ?_⟩
    have hi : p (fromCols A B i) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span (Set.mem_range_self i))
    rw [he] at hi
    exact hi
  obtain ⟨y, hy⟩ := h _ hx
  choose Y hY using fun j => N.mkQ_surjective (y j)
  let F : Matrix α μ R := 0
  have hN (i : α) : fromCols A' F i + ∑ j, B' i j • Y j ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).1
    change p _ = 0
    rw [map_add, he, map_sum]
    simp only [map_smul, show ∀ j, p (Y j) = y j from hY, fromCols_apply_inl,
      fromCols_apply_inr, F, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hy i
  choose D hD using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (hN i)
  refine ⟨-(Matrix.of Y), Matrix.of D, ?_⟩
  rw [Matrix.mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  ext i j
  have hh := congrFun (hD i) j
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
  exact hh.symm

theorem SylvesterRank.ppLength_mono [Fintype ι] [Fintype α] (ρ : SylvesterRank R)
    (A : Matrix ι κ R) (B : Matrix ι μ R) (A' : Matrix α κ R) (B' : Matrix α β R)
    (h : ∀ (M : Type max u v w) [AddCommGroup M] [Module R M],
      ppSolutions A B M ⊆ ppSolutions A' B' M) :
    ρ.ppLength A B ≤ ρ.ppLength A' B' := by
  obtain ⟨C, D, he⟩ := pp_factorization A B A' B' h
  exact ρ.ppLength_le_of_factorization A B A' B' C D he

end B0194
