module

public import B0055.Labelled
public import B0117.Basic

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

open B0055.Labelling

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ} {Λ : Type} [Fintype Λ]

omit [AddCommGroup V] [Module K V] in
theorem sum_labelEval_comp_perm {g : Λ → Form K V} (hg : ∀ x, IsSymmetricOn univ (g x).2)
    (C : Labelling Λ d → K)
    (hinv : ∀ L, IsPartition univ L.supp → ∀ σ : Equiv.Perm (Fin d), C (L.permLabel σ) = C L)
    (hzero : ∀ L, ¬IsPartition univ L.supp → C L = 0) (σ : Equiv.Perm (Fin d))
    (h : Fin d → V) : ∑ L, C L * labelEval g L (h ∘ σ) = ∑ L, C L * labelEval g L h := by
  have hC : ∀ L, C (L.permLabel σ) = C L := by
    intro L
    by_cases hL : IsPartition univ L.supp
    · exact hinv L hL σ
    · have hL' : ¬IsPartition univ (L.permLabel σ).supp := fun h' => by
        have := isPartition_permLabel h' σ.symm
        rw [permLabel_symm] at this
        exact hL this
      rw [hzero L hL, hzero _ hL']
  let e : Labelling Λ d ≃ Labelling Λ d :=
    ⟨fun L => L.permLabel σ, fun L => L.permLabel σ.symm, fun L => permLabel_symm σ L,
      fun L => by have := permLabel_symm σ.symm L; rwa [Equiv.symm_symm] at this⟩
  refine Fintype.sum_equiv e _ _ fun L => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hC, labelEval_permLabel hg]

theorem sum_labelEval_isMultilinearOn {g : Λ → Form K V}
    (hg : ∀ x, IsMultilinearOn univ (g x).2) (C : Labelling Λ d → K)
    (hzero : ∀ L, ¬IsPartition univ L.supp → C L = 0) :
    IsMultilinearOn univ (fun h => ∑ L : Labelling Λ d, C L * labelEval g L h) := by
  refine (IsMultilinearOn.sum (univ.filter fun L : Labelling Λ d => IsPartition univ L.supp)
    fun L hL => (labelEval_isMultilinearOn hg (mem_filter.1 hL).2).const_mul (C L)).congr
    fun h => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs with hL
  · rfl
  · rw [hzero L hL, zero_mul]

end B0117
