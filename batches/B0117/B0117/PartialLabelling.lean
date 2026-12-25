module

public import B0117.Labelling
public import B0117.OrderEmbOfFin

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

noncomputable def blockEvalSdiff (S : Finset (Fin d)) (p : ℕ) {s : ℕ} (F : (Fin s → V) → K)
    (B : Finset (Fin d)) (h : Fin d → V) : K :=
  if (B \ S).card = p then blockEval F B h else 0

theorem blockEvalSdiff_isMultilinearOn (S : Finset (Fin d)) (p : ℕ) {s : ℕ}
    {F : (Fin s → V) → K} (hF : IsMultilinearOn univ F) (B : Finset (Fin d)) :
    IsMultilinearOn B (blockEvalSdiff S p F B) := by
  by_cases hc : (B \ S).card = p
  · exact (blockEval_isMultilinearOn hF B).congr fun h => by simp [blockEvalSdiff, hc]
  · exact IsMultilinearOn.zero.congr fun h => by simp [blockEvalSdiff, hc]

theorem blockEvalSdiff_map_perm {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x) {p s : ℕ} {F : (Fin s → V) → K}
    (hF : IsSymmetricOn (univ.filter fun j : Fin s => p ≤ j.val) F) (B : Finset (Fin d))
    (h : Fin d → V) :
    blockEvalSdiff S p F (B.map σ.toEmbedding) h = blockEvalSdiff S p F B (h ∘ σ) := by
  unfold blockEvalSdiff
  rw [map_sdiff_of_fix hσ]
  split_ifs with hc
  · subst hc
    exact blockEval_map_perm_of_fix hS hσ hF h
  · rfl

variable {Λ : Type} [Fintype Λ]

noncomputable def labelEvalSdiff (S : Finset (Fin d)) (g : Λ → Form K V) (π : Λ → ℕ)
    (L : Labelling Λ d) (h : Fin d → V) : K :=
  ∏ B, (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B h

omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem labelEvalSdiff_eq (S : Finset (Fin d)) (g : Λ → Form K V) (π : Λ → ℕ)
    (L : Labelling Λ d) (h : Fin d → V) : labelEvalSdiff S g π L h =
      ∏ B ∈ L.supp, (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B h := by
  refine (Finset.prod_subset (subset_univ _) fun B _ hB => ?_).symm
  rw [eq_none_of_notMem_supp hB]; rfl

omit [Fintype Λ] in
theorem labelEvalSdiff_isMultilinearOn (S : Finset (Fin d)) {g : Λ → Form K V} (π : Λ → ℕ)
    (hg : ∀ x, IsMultilinearOn univ (g x).2) {L : Labelling Λ d}
    (hL : IsPartition univ L.supp) : IsMultilinearOn univ (labelEvalSdiff S g π L) := by
  refine (IsMultilinearOn.prod hL
    (F := fun B h => (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B h)
    fun B hB => ?_).congr fun h => (labelEvalSdiff_eq S g π L h).symm
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
  simp only [hx, Option.elim]
  exact blockEvalSdiff_isMultilinearOn S (π x) (hg x) B

omit [Fintype Λ] in
theorem labelEvalSdiff_permLabel {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (L : Labelling Λ d) {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x)
    (h : Fin d → V) :
    labelEvalSdiff S g π (L.permLabel σ) h = labelEvalSdiff S g π L (h ∘ σ) := by
  unfold labelEvalSdiff
  refine (Fintype.prod_equiv (Equiv.finsetCongr σ)
    (fun B => (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B (h ∘ σ)) _
    fun B => ?_).symm
  simp only [Equiv.finsetCongr_apply, permLabel, Term.map_map_symm]
  cases L B with
  | none => rfl
  | some x => exact (blockEvalSdiff_map_perm hS hσ (hg x) B h).symm

theorem sum_labelEvalSdiff_comp_perm {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (C : Labelling Λ d → K) {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x)
    (hinv : ∀ L, IsPartition univ L.supp → C (L.permLabel σ) = C L)
    (hzero : ∀ L, ¬IsPartition univ L.supp → C L = 0) (h : Fin d → V) :
    ∑ L, C L * labelEvalSdiff S g π L (h ∘ σ) = ∑ L, C L * labelEvalSdiff S g π L h := by
  have hC : ∀ L, C (L.permLabel σ) = C L := by
    intro L
    by_cases hL : IsPartition univ L.supp
    · exact hinv L hL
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
  rw [hC, labelEvalSdiff_permLabel hS hg L hσ]

theorem sum_labelEvalSdiff_isMultilinearOn (S : Finset (Fin d)) {g : Λ → Form K V}
    (π : Λ → ℕ) (hg : ∀ x, IsMultilinearOn univ (g x).2) (C : Labelling Λ d → K)
    (hzero : ∀ L, ¬IsPartition univ L.supp → C L = 0) :
    IsMultilinearOn univ (fun h => ∑ L : Labelling Λ d, C L * labelEvalSdiff S g π L h) := by
  refine (IsMultilinearOn.sum (univ.filter fun L : Labelling Λ d => IsPartition univ L.supp)
    fun L hL => (labelEvalSdiff_isMultilinearOn S π hg (mem_filter.1 hL).2).const_mul
      (C L)).congr fun h => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs with hL
  · rfl
  · rw [hzero L hL, zero_mul]

end B0117
