module

public import B0055.Decomposition
public import B0055.Statements.Main
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

namespace B0055

open Finset Function

open scoped Classical

theorem symmetrisedProducts : Statements.SymmetrisedProducts := by
  intro d
  obtain ⟨C, hC⟩ := exists_decomposition_of_decompOn d
  refine ⟨C, fun K V _ _ _ T r hTs hT => ?_⟩
  let o : Option ℕ :=
    if ringChar K ≠ 0 ∧ Statements.IsClassical (ringChar K) T then some (ringChar K) else none
  have hmem : ∀ p ∈ o, p = ringChar K ∧ ringChar K ≠ 0 ∧ Statements.IsClassical (ringChar K) T := by
    intro p hp
    rw [Option.mem_def] at hp
    simp only [o] at hp
    split_ifs at hp with h
    · exact ⟨(Option.some_injective _ hp).symm, h⟩
  have ho : ∀ p ∈ o, CharP K p ∧ p.Prime := by
    intro p hp
    obtain ⟨rfl, h0, -⟩ := hmem p hp
    exact ⟨ringChar.charP K, (CharP.char_is_prime_or_zero K _).resolve_right h0⟩
  have hTm := isMultilinearOn_of_multilinearMap T
  have hTs' : IsSymmetricOn univ (⇑T) := fun σ _ h => hTs σ h
  have hTc : InClass o univ (⇑T) := by
    intro p hp A _ hA h hconst
    obtain ⟨rfl, -, hcl⟩ := hmem p hp
    exact hcl A h hA hconst
  obtain ⟨L', Λ, _, g, c, -, hL', hΛ, hg, hTeq⟩ := hC K V o ho (⇑T) ∅ r hTm hTs' hTc
    (decompOn_of_partitionRankLE hT (kernel (∅ : Finset (Module.Dual K V))))
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  refine ⟨L'.card, Fintype.card Λ, fun i => (L'.equivFin.symm i).1, fun i => (g (e i)).1,
    fun i => toMultilinearMap (g (e i)).2 (hg (e i)).2.2.1, fun μ => c (μ ∘ e.symm),
    ?_, hΛ, fun i => ?_, ?_, fun h hh => ?_⟩
  · rw [card_empty, zero_add] at hL'
    exact hL'
  · exact ⟨(hg (e i)).1, (hg (e i)).2.1, fun σ h =>
      (hg (e i)).2.2.2.1 σ (fun j hj => absurd (mem_univ j) hj) h⟩
  · intro hp hcl i A h hA hconst
    have hp' : ringChar K ∈ o := by simp [o, hp, hcl]
    exact (hg (e i)).2.2.2.2 _ hp' A (subset_univ A) hA h hconst
  · have hk : ∀ i, h i ∈ kernel L' := fun i ℓ' hℓ' => by
      have := hh i (L'.equivFin ⟨ℓ', hℓ'⟩)
      simpa using this
    rw [hTeq h hk]
    have hS : ∀ μ : Fin (Fintype.card Λ) → ℕ, Statements.symProd
        (fun i => toMultilinearMap (g (e i)).2 (hg (e i)).2.2.1) μ h =
        symmetrisedProduct g (μ ∘ e.symm) h := by
      intro μ
      rw [symProd_eq]
      have := symmetrisedProduct_embedding (d := d) e.toEmbedding g (μ ∘ e.symm)
        (fun y hy => absurd ⟨e.symm y, by simp⟩ (not_exists.2 hy))
      rw [this]
      congr 1
      funext x
      simp
    simp only [hS]
    symm
    refine Finset.sum_nbij' (fun μ => μ ∘ e.symm) (fun ν => ν ∘ e) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hμ (e.symm x)
    · intro ν hν
      exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hν (e x)
    · intro μ _; funext x; simp
    · intro ν _; funext x; simp
    · intro μ _; rfl

end B0055
