module

public import B0112.Linear.Rank
public import Mathlib.Order.CompleteLattice.Finset

@[expose] public section

namespace B0112

open Matrix Module

variable {F : Type*} [Field F]

theorem finrank_iInf_ker_add_sum_rank_ge {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) F) :
    n ≤ finrank F (⨅ i ∈ s, LinearMap.ker (M i).mulVecLin : Submodule F (Fin n → F)) +
      ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (M i).mulVecLin :
        Submodule F (Fin n → F)) = ⊤ :=
      eq_top_iff.2 fun v _ => by simp
    rw [h, finrank_top, Module.finrank_fin_fun]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iInf_insert]
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (M a).mulVecLin)
      (⨅ i ∈ s, LinearMap.ker (M i).mulVecLin)
    have h₂ := Submodule.finrank_le (LinearMap.ker (M a).mulVecLin ⊔
      ⨅ i ∈ s, LinearMap.ker (M i).mulVecLin)
    have h₃ : (M a).rank + finrank F (LinearMap.ker (M a).mulVecLin) = n := by
      have h := LinearMap.finrank_range_add_finrank_ker (M a).mulVecLin
      rw [Module.finrank_fin_fun] at h
      exact h
    rw [Module.finrank_fin_fun] at h₂
    omega

end B0112
