module

public import B0193.Algebra.ProjectionKernel

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem scalar_index (J : Submodule R M) (r : R) [Finite (M ⧸ J)]
    [Finite (M ⧸ (Ideal.span {r} • (⊤ : Submodule R M)))] :
    let I := Ideal.span {r}
    Finite (M ⧸ (I • J)) ∧ Nat.card (M ⧸ (I • J)) ≤
      Nat.card (M ⧸ (I • (⊤ : Submodule R M))) * Nat.card (M ⧸ J) := by
  intro I
  let U := I • (⊤ : Submodule R M)
  let W := I • J
  choose a ha using U.mkQ_surjective
  choose b hb using J.mkQ_surjective
  let f : (M ⧸ U) × (M ⧸ J) → M ⧸ W := fun z => W.mkQ (a z.1 + r • b z.2)
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨x, rfl⟩ := W.mkQ_surjective w
    have hu : x - a (U.mkQ x) ∈ U := by
      apply (Submodule.Quotient.mk_eq_zero U).mp
      change U.mkQ _ = 0
      rw [map_sub, ha, sub_self]
    have aux (z : M) (hz : z ∈ U) : ∃ y : M, r • y = z := by
      unfold U I at hz
      rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hz
      obtain ⟨y, _, he⟩ := hz
      exact ⟨y, he⟩
    obtain ⟨y, hy⟩ := aux _ hu
    refine ⟨(U.mkQ x, J.mkQ y), ?_⟩
    change W.mkQ (a (U.mkQ x) + r • b (J.mkQ y)) = W.mkQ x
    symm
    rw [← sub_eq_zero, ← map_sub, ← sub_sub, ← hy, ← smul_sub]
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    apply smul_mem_smul (Ideal.mem_span_singleton_self _)
    apply (Submodule.Quotient.mk_eq_zero J).mp
    change J.mkQ _ = 0
    rw [map_sub, hb, sub_self]
  exact ⟨Finite.of_surjective f hf, by
    simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective f hf⟩

theorem scalar_cokernel : Statements.ScalarCokernel := by
  intro R M _ _ _ J r hJ I hM U
  obtain ⟨h, hb⟩ := scalar_index J r
  obtain ⟨hu, he⟩ := card_quotient_smul J I
  exact ⟨hu, Nat.le_of_mul_le_mul_right (he.le.trans hb) Nat.card_pos⟩

end B0193
