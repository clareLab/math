module

public import B0187.Envelope.SubringAlgebra
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v w

theorem hasLocallySubexponentialGrowth_of_injective {k : Type v} [Field k]
    {A : Type u} [Ring A] [Algebra k A] {B : Type w} [Ring B] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) (h : HasLocallySubexponentialGrowth k B) :
    HasLocallySubexponentialGrowth k A := by
  intro W hW ε hε
  obtain ⟨C, hC⟩ := h (W.map f.toLinearMap) (hW.map _) ε hε
  refine ⟨C, fun n => ?_⟩
  have e := (Submodule.equivMapOfInjective f.toLinearMap hf ((1 ⊔ W) ^ n)).finrank_eq
  rw [e, Submodule.map_pow, Submodule.map_sup, Submodule.map_one]
  exact hC n

variable {A : Type u} [Ring A] (k : Type v) [Field k] [Algebra k A] (β : ℕ → A)
  (hβ : Submodule.span k (Set.range β) = ⊤)

theorem envelopeSubalgebra_le_closure :
    (envelopeSubalgebra k β).toSubring ≤
      Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) := by
  rw [envelopeSubalgebra, Algebra.adjoin_eq_ring_closure]
  refine Subring.closure_mono (Set.union_subset ?_ Set.subset_union_left)
  rintro _ ⟨c, rfl⟩
  exact Set.mem_union_right _ ⟨algebraMap k A c, (algebraMap_operator c).symm⟩

theorem isAlgebraRealizable_iff_envelopeAlgHom (r : RankFunction (envelopeSubalgebra k β))
    (hr : IsSylvesterRank r) :
    IsAlgebraRealizable k r ↔
      IsAlgebraRealizable k (RankFunction.comap (envelopeAlgHom k β hβ).toRingHom r) := by
  have h : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  let : Algebra k (envelopeSubalgebra k β).toSubring :=
    inferInstanceAs (Algebra k (envelopeSubalgebra k β))
  exact isAlgebraRealizable_iff_of_subring (envelopeSubalgebra k β).toSubring β
    (h (by simp [envelopeGenerators])) (h (by simp [envelopeGenerators]))
    (h (by simp [envelopeGenerators])) (scalar_mem_envelopeSubalgebra k β hβ) h
    (envelopeSubalgebra_le_closure k β) (fun _ => rfl) (envelopeAlgHom k β hβ) rfl r hr

include hβ in
theorem isLinearSoficAlgebra_envelope_iff :
    IsLinearSoficAlgebra k (envelopeSubalgebra k β) ↔ IsLinearSoficAlgebra k A := by
  have h : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  let : Algebra k (envelopeSubalgebra k β).toSubring :=
    inferInstanceAs (Algebra k (envelopeSubalgebra k β))
  exact isLinearSoficAlgebra_iff_of_subring (envelopeSubalgebra k β).toSubring β
    (h (by simp [envelopeGenerators])) (h (by simp [envelopeGenerators]))
    (h (by simp [envelopeGenerators])) (scalar_mem_envelopeSubalgebra k β hβ) h
    (envelopeSubalgebra_le_closure k β) (fun _ => rfl) (envelopeAlgHom k β hβ) rfl
    (envelopeSubalgebra_le_locallyConstant k β)

theorem isGeneratedAsRing_envelopeSubalgebra (hβ₀ : ∀ e, e < 2 → β e = 0)
    (hs : Function.Surjective β) :
    IsGeneratedAsRing 2 (envelopeSubalgebra k β) := by
  have heq : (envelopeSubalgebra k β).toSubring = envelopeSubring β := by
    refine le_antisymm ((envelopeSubalgebra_le_closure k β).trans
      (Subring.closure_le.2 (Set.union_subset Subring.subset_closure ?_)))
      (envelopeSubring_le k β)
    rintro _ ⟨a, rfl⟩
    exact scalar_mem_envelopeSubring β hs a
  change IsGeneratedAsRing 2 (envelopeSubalgebra k β).toSubring
  rw [heq]
  exact isGeneratedAsRing_envelopeSubring β hβ₀

end

end B0187
