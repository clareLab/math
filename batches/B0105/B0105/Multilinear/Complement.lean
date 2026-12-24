module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0105

open Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

theorem exists_span_complement {s : ℕ} (P : (Fin s → K) → Prop) :
    ∃ (d d' : ℕ) (Λ : Fin d → Fin s → K) (M : Fin d' → Fin s → K), d ≤ s ∧ d' ≤ s ∧
      (∀ i, P (Λ i)) ∧
      (∀ (ν : Fin d → K) (τ : Fin d' → K), τ ≠ 0 → ¬P (∑ i, ν i • Λ i + ∑ j, τ j • M j)) ∧
      ∀ v : Fin s → K, ∃ (ν : Fin d → K) (τ : Fin d' → K),
        v = ∑ i, ν i • Λ i + ∑ j, τ j • M j := by
  obtain ⟨b, hbP, hbspan, hbli⟩ := exists_linearIndependent K {v : Fin s → K | P v}
  set L := Submodule.span K {v : Fin s → K | P v} with hL
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let e := Fintype.equivFin b
  let Λ : Fin (Fintype.card b) → Fin s → K := fun i => (e.symm i).1
  let bC := Module.finBasis K C
  let M : Fin (Module.finrank K C) → Fin s → K := fun j => (bC j : Fin s → K)
  have hrange : Set.range Λ = b := by
    ext v
    refine ⟨?_, fun hv => ⟨e ⟨v, hv⟩, by simp [Λ]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e.symm i).2
  have hΛL : ∀ ν : Fin (Fintype.card b) → K, ∑ i, ν i • Λ i ∈ L := fun ν =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (hbP (e.symm i).2))
  refine ⟨Fintype.card b, Module.finrank K C, Λ, M, ?_, ?_, fun i => hbP (e.symm i).2, ?_, ?_⟩
  · have h := hbli.fintype_card_le_finrank
    simpa using h
  · have h := Submodule.finrank_le C
    simpa using h
  · intro ν τ hτ hP
    have hv : ∑ i, ν i • Λ i + ∑ j, τ j • M j ∈ L := Submodule.subset_span hP
    have hc : ∑ j, τ j • M j ∈ L := by
      have := L.sub_mem hv (hΛL ν)
      simpa using this
    have hcC : ∑ j, τ j • M j = ((∑ j, τ j • bC j : C) : Fin s → K) := by
      simp [M]
    have h0 : (∑ j, τ j • bC j : C) = 0 := by
      have hmem : ((∑ j, τ j • bC j : C) : Fin s → K) ∈ L ⊓ C :=
        ⟨hcC ▸ hc, (∑ j, τ j • bC j : C).2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    exact hτ (funext fun j => Fintype.linearIndependent_iff.1 bC.linearIndependent τ h0 j)
  · intro v
    have hv : v ∈ L ⊔ C := by
      rw [hC.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    have hl' : l ∈ Submodule.span K (Set.range Λ) := by
      rw [hrange, hbspan]
      exact hl
    obtain ⟨ν, hν⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hl'
    refine ⟨ν, fun j => bC.repr ⟨c, hc⟩ j, ?_⟩
    have hsum := bC.sum_repr ⟨c, hc⟩
    have hc' : c = ∑ j, bC.repr ⟨c, hc⟩ j • M j := by
      have := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [← hν, ← hc']

end B0105
