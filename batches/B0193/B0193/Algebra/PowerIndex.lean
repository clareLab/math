module

public import B0193.Statements.Main

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem power_index_bound (L : Submodule R M) (r : R)
    [Finite (M ⧸ (L ⊔ Ideal.span {r} • (⊤ : Submodule R M)))] (n : ℕ) :
    let U := fun k : ℕ => L ⊔ Ideal.span {r ^ k} • (⊤ : Submodule R M)
    Finite (M ⧸ U n) ∧ Nat.card (M ⧸ U n) ≤ Nat.card (M ⧸ U 1) ^ n := by
  intro U
  have hd : Finite (M ⧸ U 1) := by
    unfold U
    rw [pow_one]
    infer_instance
  induction n with
  | zero =>
    rw [show U 0 = ⊤ by simp [U], pow_zero]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    obtain ⟨hn, hb⟩ := ih
    choose a ha using (U 1).mkQ_surjective
    choose b hb' using (U n).mkQ_surjective
    let W := U (n + 1)
    let f : (M ⧸ U 1) × (M ⧸ U n) → M ⧸ W := fun z => W.mkQ (a z.1 + r • b z.2)
    have hstep (x : M) (hx : x ∈ U n) : r • x ∈ W := by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
      rw [smul_add]
      apply add_mem (mem_sup_left (L.smul_mem r hu))
      apply mem_sup_right
      rw [pow_succ', ← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
      exact smul_mem_smul (Ideal.mem_span_singleton_self _) hv
    have split (x : M) (hx : x ∈ U 1) : ∃ z ∈ L, ∃ y : M, z + r • y = x := by
      obtain ⟨z, hz, v, hv, rfl⟩ := mem_sup.mp hx
      rw [pow_one, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hv
      obtain ⟨y, _, rfl⟩ := hv
      exact ⟨z, hz, y, rfl⟩
    have hf : Function.Surjective f := by
      intro w
      obtain ⟨x, rfl⟩ := W.mkQ_surjective w
      obtain ⟨z, hz, y, hy⟩ := split (x - a ((U 1).mkQ x)) (by
        apply (Submodule.Quotient.mk_eq_zero (U 1)).mp
        change (U 1).mkQ _ = 0
        rw [map_sub, ha, sub_self])
      refine ⟨((U 1).mkQ x, (U n).mkQ y), ?_⟩
      change W.mkQ (a ((U 1).mkQ x) + r • b ((U n).mkQ y)) = W.mkQ x
      symm
      rw [← sub_eq_zero, ← map_sub, ← sub_sub, ← hy, add_sub_assoc, ← smul_sub]
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      apply add_mem (mem_sup_left hz)
      apply hstep
      apply (Submodule.Quotient.mk_eq_zero (U n)).mp
      change (U n).mkQ _ = 0
      rw [map_sub, hb', sub_self]
    have hc := Nat.card_le_card_of_surjective f hf
    rw [Nat.card_prod] at hc
    rw [pow_succ']
    exact ⟨Finite.of_surjective f hf, hc.trans (Nat.mul_le_mul_left _ hb)⟩

end B0193
