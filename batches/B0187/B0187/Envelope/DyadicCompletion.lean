module

public import B0187.Envelope.Comparison
public import B0187.Envelope.Structure

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v

variable {A : Type u} [Ring A]

theorem dyadicMap_injective (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
    (m : ℕ) : Function.Injective (dyadicMap S h₁ h₂ hE hsc m) := by
  intro X Y h
  have he := congrArg Subtype.val h
  rw [dyadicMap_coe, dyadicMap_coe] at he
  ext i j
  exact column_eq_of_unitMap_eq (classRep_spec m _) (by rw [he]) i

theorem eventually_dense_matrices {D : Type v} [Ring D]
    (ι : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A →+* D)
    (h : ∀ d : D, ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∃ Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A,
        ∀ r : RankFunction D, IsSylvesterRank r → entryRank r (d - ι m Y) < ε)
    (a b : ℕ) (X : Matrix (Fin a) (Fin b) D) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∃ Y : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A),
        ∀ r : RankFunction D, IsSylvesterRank r → r a b (X - Y.map (ι m)) < ε := by
  classical
  set δ : ℝ := ε / ((a : ℝ) * b + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  choose m₀ hm₀ using fun p : Fin a × Fin b => h (X p.1 p.2) δ hδ0
  refine ⟨Finset.univ.sup m₀, fun m hm => ?_⟩
  choose Y hY using fun p => hm₀ p m ((Finset.le_sup (Finset.mem_univ p)).trans hm)
  refine ⟨Matrix.of fun i j => Y (i, j), fun r hr => ?_⟩
  apply lt_of_le_of_lt (hr.rank_le_sum_entryRank _)
  calc
    _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, δ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hY (i, j) r hr).le
    _ = (a : ℝ) * b * δ := by simp [Finset.sum_const, mul_assoc]
    _ < ε := by
      rw [hδ, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

theorem isDyadicMatrixCompletion_envelopeRingHom (β : ℕ → A) (hβ : Function.Surjective β) :
    IsDyadicMatrixCompletion (envelopeRingHom β hβ) := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  have hsc := scalar_mem_envelopeSubring β hβ
  refine ⟨dyadicMap (envelopeSubring β) h₁ h₂ hE hsc, fun a => ?_, fun m X => ?_,
    dyadicMap_injective _ h₁ h₂ hE hsc, fun r hr m a b X => ?_, eventually_dense_matrices _ ?_⟩
  · exact dyadicMap_zero _ h₁ h₂ hE hsc a
  · exact dyadicMap_doubleDiagonal _ h₁ h₂ hE hsc m X
  · exact rank_map_dyadicMap _ h₁ h₂ hE hsc r hr m a b X
  · exact eventually_dense_dyadicMap _ h₁ h₂ hE hsc β Subring.subset_closure
      (Subring.closure_mono Set.subset_union_left)

theorem isDyadicMatrixCompletion_envelopeAlgHom (k : Type v) [CommRing k] [Algebra k A]
    (β : ℕ → A) (hβ : Submodule.span k (Set.range β) = ⊤) :
    IsDyadicMatrixCompletion ((envelopeAlgHom k β hβ : A →ₐ[k] envelopeSubalgebra k β) :
      A →+* envelopeSubalgebra k β) := by
  set S := (envelopeSubalgebra k β).toSubring
  have hgen : envelopeGenerators β ⊆ S := fun _ hx => Algebra.subset_adjoin hx
  have h₁ : translation 1 ∈ S := hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ S := hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ S := hgen (by simp [envelopeGenerators])
  have hsc := scalar_mem_envelopeSubalgebra k β hβ
  have hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) := by
    show (envelopeSubalgebra k β).toSubring ≤ _
    rw [envelopeSubalgebra, Algebra.adjoin_eq_ring_closure]
    refine Subring.closure_mono (Set.union_subset ?_ Set.subset_union_left)
    rintro _ ⟨c, rfl⟩
    exact Set.mem_union_right _ ⟨algebraMap k A c, (algebraMap_operator c).symm⟩
  refine ⟨dyadicMap S h₁ h₂ hE hsc, fun a => ?_, fun m X => ?_,
    dyadicMap_injective _ h₁ h₂ hE hsc, fun r hr m a b X => ?_, eventually_dense_matrices _ ?_⟩
  · exact dyadicMap_zero S h₁ h₂ hE hsc a
  · exact dyadicMap_doubleDiagonal S h₁ h₂ hE hsc m X
  · exact rank_map_dyadicMap S h₁ h₂ hE hsc r hr m a b X
  · exact eventually_dense_dyadicMap S h₁ h₂ hE hsc β hgen hS

end

end B0187
