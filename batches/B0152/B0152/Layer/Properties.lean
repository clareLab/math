module

public import B0152.Layer.Basic

@[expose] public section

namespace B0152

open B0073 B0073.Construction Finset

theorem reachable_of_adj_or_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) {a b : V}
    (h : G.Reachable a b) : H.Reachable (f a) (f b) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    rcases hf _ _ hadj with e | e
    · rw [e]
      exact ih
    · exact e.reachable.trans ih

namespace Layer

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem ofVertex_toVertex (v : Vertex p k) : ofVertex p k (toVertex p k v) = v := by
  rcases v with x | ⟨⟩ | y <;> rfl

theorem adj_or_eq {a b : Construction.Vertex p k}
    (h : (Construction.network p k).underlyingGraph.Adj a b) :
    ofVertex p k a = ofVertex p k b ∨
      (network p k).underlyingGraph.Adj (ofVertex p k a) (ofVertex p k b) := by
  replace h := (SimpleGraph.fromRel_adj _ _ _).1 h
  have key : ∀ (e : Edge p k) (a b : Construction.Vertex p k), edgeEnds p k e = (a, b) →
      ofVertex p k a = ofVertex p k b ∨
        (network p k).underlyingGraph.Adj (ofVertex p k a) (ofVertex p k b) := by
    intro e a b he
    by_cases hab : ofVertex p k a = ofVertex p k b
    · exact Or.inl hab
    · right
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inl ?_⟩
      rcases e with x | y | ⟨d, c⟩
      · exact ⟨.inl x, by
          show (ofVertex p k (edgeEnds p k (.inl x)).1, ofVertex p k (edgeEnds p k (.inl x)).2) = _
          rw [he]⟩
      · exact ⟨.inr y, by
          show (ofVertex p k (edgeEnds p k (.inr (.inl y))).1,
            ofVertex p k (edgeEnds p k (.inr (.inl y))).2) = _
          rw [he]⟩
      · exfalso
        apply hab
        cases c <;> simp only [edgeEnds, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he <;> rfl
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · exact key e a b he
  · rcases key e b a he with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm

theorem reachable_hub (hk : 2 ≤ k) (v : Vertex p k) :
    (network p k).underlyingGraph.Reachable (hub p k) v := by
  have h := reachable_of_adj_or_eq (ofVertex p k) (fun _ _ hab => adj_or_eq hab)
    (Construction.reachable_hub hk (toVertex p k v))
  rw [ofVertex_toVertex] at h
  exact h.symm

theorem achievesRate_of_network {K : Type*} [Field K] {m n : ℕ}
    (h : (Construction.network p k).AchievesRate K m n) : (network p k).AchievesRate K m n := by
  obtain ⟨C, hC, hload⟩ := h
  refine ⟨C.flatMap (Network.contractTransmission (N' := network p k) (coreEdge p k)),
    Network.isLinearCode_contract (ψ := ofVertex p k) (fun e e' he => ?_) (fun e he => ?_)
      (fun _ => rfl) (fun _ => rfl) hC, fun e' => ?_⟩
  · rw [(coreEdge_eq_some_iff e e').mp he]
    rfl
  · rcases e with x | y | ⟨d, b⟩
    · exact absurd he (by simp [coreEdge])
    · exact absurd he (by simp [coreEdge])
    · cases b <;> rfl
  · exact (le_of_eq (Network.load_contract (N := Construction.network p k) (N' := network p k)
      (φ := coreEdge p k) (edgeOfCore p k) coreEdge_eq_some_iff C e')).trans (hload _)

theorem achievesRate_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (network p k).AchievesRate K (2 * exponent p k) (2 * exponent p k) :=
  achievesRate_of_network (network_achievesRate_charP hk K)

theorem card_edge :
    Fintype.card (network p k).E =
      Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k :=
  card_coreEdge

theorem card_vertex_le (hk : 2 ≤ k) :
    Fintype.card (network p k).V ≤ 10 * k * fieldOrder p k ^ (k + 2) :=
  (Fintype.card_le_of_injective (toVertex p k) toVertex_injective).trans
    (Construction.card_vertex_le hk)

theorem pow_le_card_ne_hub (hk : 2 ≤ k) :
    fieldOrder p k ^ k ≤ Fintype.card {v : (network p k).V // v ≠ hub p k} := by
  have h1 : Fintype.card (LeftVertex p k) ≤ Fintype.card {v : (network p k).V // v ≠ hub p k} :=
    Fintype.card_le_of_injective (fun l => ⟨.inl (.inl l), by simp [hub]⟩) fun l l' h =>
      Sum.inl_injective (Sum.inl_injective (congrArg Subtype.val h))
  rw [card_leftVertex hk] at h1
  have h2 := pow_le_fiberSize (p := p) hk
  have h3 : fieldOrder p k ^ k = fieldOrder p k * fieldOrder p k ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h3]
  exact (Nat.mul_le_mul_left _ h2).trans h1

theorem card_demand_le (hk : 2 ≤ k) :
    Fintype.card (Demand p k) ≤ fieldOrder p k ^ (k + 2) := by
  rw [card_demand hk, card_deletedCell hk]
  have h1 := fiberSize_le (p := p) hk
  have h2 := earlyCount_le_fieldOrder (p := p) (k := k)
  calc earlyCount p k * (earlyCount p k - 1) * fiberSize p k
      ≤ fieldOrder p k * fieldOrder p k * fieldOrder p k ^ k := by
        refine Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) h1
    _ = _ := by ring

end

end Layer

end B0152
