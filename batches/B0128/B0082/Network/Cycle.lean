module

public import B0082.Network.Distance

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network)

theorem girth_le_length_of_isCycle {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    {u : N.V} (c : N.underlyingGraph.Walk u u) (hc : c.IsCycle) : g ≤ c.length := by
  have h3 := hc.three_le_length
  cases c with
  | nil => simp at h3
  | cons h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    rw [SimpleGraph.Walk.length_cons] at h3 ⊢
    obtain ⟨e₀, he₀⟩ := N.exists_edge_of_adj h
    have hinj : ∀ a b : ℕ, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b :=
      fun a b ha hb hab => hc.1.getVert_injOn ha hb hab
    have hL := p.getVert_length
    have h0 := p.getVert_zero
    refine N.girth_le_length_of_closing hg p hc.1 (.inl e₀) he₀ fun e he k hk => ?_
    obtain rfl := Sum.inl.inj he
    refine ⟨fun hek => ?_, fun hek => ?_⟩ <;> rcases he₀ with h1 | h1 <;> rw [h1] at hek <;>
      simp only [Prod.mk.injEq] at hek
    · have := hinj k p.length (by omega) le_rfl (hek.1.symm.trans hL.symm)
      omega
    · have := hinj k 0 (by omega) (by omega) (hek.1.symm.trans h0.symm)
      have := hinj (k + 1) p.length (by omega) le_rfl (hek.2.symm.trans hL.symm)
      omega
    · have := hinj k 0 (by omega) (by omega) (hek.2.symm.trans h0.symm)
      have := hinj (k + 1) p.length (by omega) le_rfl (hek.1.symm.trans hL.symm)
      omega
    · have := hinj k p.length (by omega) le_rfl (hek.2.symm.trans hL.symm)
      omega

theorem girth_le_walk_length_add_one {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    (i : N.S) (q : N.underlyingGraph.Walk (N.src i) (N.snk i)) : g ≤ q.length + 1 := by
  classical
  have h := N.girth_le_length_add_one hg i q.bypass q.bypass_isPath
  have := q.length_bypass_le_length
  omega

end Network

end B0082
