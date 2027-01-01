module

public import B0198.Statements.Main
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

noncomputable section

namespace B0198.RamifiedCharacters

open B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

omit [NumberField F] in
theorem exists_embedding_extending (v : InfinitePlace F) :
    ∃ j : L →+* ℂ, InfinitePlace.mk (j.comp (algebraMap F L)) = v := by
  let _ : Algebra F ℂ := v.embedding.toAlgebra
  have : Algebra.IsAlgebraic F L := IsAlgClosure.isAlgebraic
  let φ : L →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom, ?_⟩
  have e : φ.toRingHom.comp (algebraMap F L) = v.embedding := by
    ext x
    exact φ.commutes x
  rw [e, InfinitePlace.mk_embedding]

omit [NumberField F] in
theorem embeddingAbove_spec (v : InfinitePlace F) :
    ∃ j : L →+* ℂ, embeddingAbove L v = some j ∧
      InfinitePlace.mk (j.comp (algebraMap F L)) = v := by
  obtain ⟨j, hj⟩ := exists_embedding_extending (L := L) v
  obtain ⟨j', h1, h2⟩ := Classical.epsilon_spec (p := fun ι : Option (L →+* ℂ) =>
    ∃ j, ι = some j ∧ InfinitePlace.mk (j.comp (algebraMap F L)) = v) ⟨some j, j, rfl, hj⟩
  exact ⟨j', h1, h2⟩

theorem decomposition_infinite_eq (v : InfinitePlace F) :
    ∃ j : L →+* ℂ, decomposition L (.inr v) = infiniteDecomposition (F := F) L j := by
  obtain ⟨j, hj, -⟩ := embeddingAbove_spec (L := L) v
  refine ⟨j, ?_⟩
  simp only [decomposition, hj, Option.elim_some]

theorem finite_decomposition_infinite (v : InfinitePlace F) :
    Finite (decomposition L (.inr v)) ∧ Nat.card (decomposition L (.inr v)) ≤ 2 := by
  classical
  obtain ⟨j, hj⟩ := decomposition_infinite_eq (L := L) v
  rw [hj]
  let Φ : infiniteDecomposition (F := F) L j → Fin 2 := fun g =>
    if j.comp (g.1 : L →+* L) = j then 0 else 1
  have hmk : ∀ g : infiniteDecomposition (F := F) L j,
      j = j.comp (g.1 : L →+* L) ∨ ComplexEmbedding.conjugate j = j.comp (g.1 : L →+* L) := by
    intro g
    refine (InfinitePlace.mk_eq_iff (K := L)).mp (InfinitePlace.ext _ _ fun x => ?_)
    rw [InfinitePlace.apply, InfinitePlace.apply]
    exact (g.2 x).symm
  have hinj : Function.Injective Φ := by
    intro g g' h
    have key : j.comp (g.1 : L →+* L) = j.comp (g'.1 : L →+* L) := by
      by_cases hg : j.comp (g.1 : L →+* L) = j
      · by_cases hg' : j.comp (g'.1 : L →+* L) = j
        · rw [hg, hg']
        · simp only [Φ, hg, hg', ↓reduceIte] at h
          exact absurd h (by decide)
      · by_cases hg' : j.comp (g'.1 : L →+* L) = j
        · simp only [Φ, hg, hg', ↓reduceIte] at h
          exact absurd h (by decide)
        · rw [← (hmk g).resolve_left (Ne.symm hg), ← (hmk g').resolve_left (Ne.symm hg')]
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    exact j.injective (RingHom.congr_fun key x)
  have hfin : Finite (infiniteDecomposition (F := F) L j) := Finite.of_injective Φ hinj
  refine ⟨hfin, ?_⟩
  calc Nat.card (infiniteDecomposition (F := F) L j) ≤ Nat.card (Fin 2) :=
        Nat.card_le_card_of_injective Φ hinj
    _ = 2 := by simp

end B0198.RamifiedCharacters
