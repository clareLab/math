module

public import B0199.Statements.Formulas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Topology
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem isClosed_orbit_integral (x : 𝓞 L) (S : Set (𝓞 L)) :
    IsClosed {g : Gal(L/F) | g • x ∈ S} := by
  have h : IsLocallyConstant (fun g : Gal(L/F) => g • x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have cont : Continuous (fun t : Gal(L/F) => g⁻¹ * t) := continuous_const.mul continuous_id
    have mem : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/F) x.val := by
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    filter_upwards [cont.continuousAt.preimage_mem_nhds
      ((stabilizer_isOpen_of_isIntegral x.val).mem_nhds mem)] with t ht
    have e : (g⁻¹ * t) • x = x := RingOfIntegers.ext (MulAction.mem_stabilizer_iff.mp ht)
    rw [mul_smul] at e
    exact inv_smul_eq_iff.mp e
  exact isOpen_compl_iff.mp (h Sᶜ)

theorem isClosed_stabilizer_ideal (P : Ideal (𝓞 L)) :
    IsClosed (MulAction.stabilizer Gal(L/F) P : Set Gal(L/F)) := by
  have eq : (MulAction.stabilizer Gal(L/F) P : Set Gal(L/F)) =
      ⋂ x : 𝓞 L, {g : Gal(L/F) | g⁻¹ • x ∈ P ↔ x ∈ P} := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter, SetLike.ext_iff]
    exact forall_congr' fun x => by rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  rw [eq]
  exact isClosed_iInter fun x =>
    (isClosed_orbit_integral (F := F) x {y | y ∈ P ↔ x ∈ P}).preimage continuous_inv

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

theorem decomposition_infinite_eq [NumberField F] (v : InfinitePlace F) :
    ∃ j : L →+* ℂ, decomposition L (.inr v) = infiniteDecomposition (F := F) L j := by
  obtain ⟨j, hj⟩ := exists_embedding_extending (L := L) v
  obtain ⟨j', h1, -⟩ := Classical.epsilon_spec (p := fun ι : Option (L →+* ℂ) =>
    ∃ j, ι = some j ∧ InfinitePlace.mk (j.comp (algebraMap F L)) = v) ⟨some j, j, rfl, hj⟩
  refine ⟨j', ?_⟩
  change (embeddingAbove L v).elim ⊤ (infiniteDecomposition L) = _
  rw [show embeddingAbove L v = some j' from h1]
  rfl

theorem finite_decomposition_infinite [NumberField F] (v : InfinitePlace F) :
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

theorem exists_conjugation [NumberField F] (v : InfinitePlace F) :
    ∃ c ∈ decomposition L (.inr v), c * c = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c := by
  classical
  obtain ⟨hfin, hcard⟩ := finite_decomposition_infinite (L := L) v
  set H := decomposition L (.inr v)
  have : Fintype H := Fintype.ofFinite H
  by_cases h : ∃ c ∈ H, c ≠ 1
  · obtain ⟨c, hc, hc1⟩ := h
    have hall : ∀ g ∈ H, g = 1 ∨ g = c := by
      intro g hg
      by_contra hne
      push Not at hne
      have h3 : ({⟨1, H.one_mem⟩, ⟨c, hc⟩, ⟨g, hg⟩} : Finset H).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact fun e => hne.2 (congrArg Subtype.val e).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hc1 (congrArg Subtype.val e).symm,
            fun e => hne.1 (congrArg Subtype.val e).symm⟩
      have := Finset.card_le_univ ({⟨1, H.one_mem⟩, ⟨c, hc⟩, ⟨g, hg⟩} : Finset H)
      rw [h3, ← Nat.card_eq_fintype_card] at this
      omega
    refine ⟨c, hc, ?_, hall⟩
    rcases hall (c * c) (H.mul_mem hc hc) with h1 | h1
    · exact h1
    · exact absurd (mul_eq_left.mp h1) hc1
  · push Not at h
    exact ⟨1, H.one_mem, mul_one 1, fun g hg => Or.inl (h g hg)⟩

theorem compactSpace_decomposition [NumberField F] (v : Place F) :
    CompactSpace (decomposition L v) := by
  rcases v with q | v
  · exact isCompact_iff_compactSpace.mp
      (isClosed_stabilizer_ideal (F := F) (primeAbove L q)).isCompact
  · have := (finite_decomposition_infinite (L := L) v).1
    infer_instance

end B0199.Cyclic
