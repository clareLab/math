module

public import B0152.Gluing.Greedy
public import B0152.Multigraph.Cycle

@[expose] public section

namespace B0152

open B0073 Finset

namespace GluingData

variable {G : GluingData} {height : ∀ i, (G.layer i).V → ℕ} {L g Δ₀ : ℕ}

theorem coreNetwork_girth {σ : G.Assignment} (hσ : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) (n : ℕ)
    (c : Fin (n + 1) → (coreNetwork G σ).E ⊕ (coreNetwork G σ).S)
    (v : Fin (n + 1) → (coreNetwork G σ).V) (h : IsCycle (coreNetwork G σ).augmentedEnds c v) :
    g ≤ n + 1 :=
  hσ n _ v (IsCycle.comp (edgeOfCore_injective σ hinj) (edgeEnds_edgeOfCore σ) h)
    fun i => isPresent_edgeOfCore σ (c i)

theorem coreEnds_ne_leaf (σ : G.Assignment) (e : G.CoreEdge) (m : Fin G.sessions) (b : Bool) :
    (coreEnds σ e).1 ≠ leaf m b ∧ (coreEnds σ e).2 ≠ leaf m b := by
  rcases e with ⟨i, x, e⟩ | ⟨i, m', b'⟩
  · exact ⟨copy_ne_leaf _ _ _ _ _, copy_ne_leaf _ _ _ _ _⟩
  · cases b' <;> exact ⟨copy_ne_leaf _ _ _ _ _, copy_ne_leaf _ _ _ _ _⟩

theorem leafEdge_ends (σ : G.Assignment) (m : Fin G.sessions) (b : Bool) :
    ∃ z, ((network G σ).ends (.inr (m, b)) = (leaf m b, z) ∨
      (network G σ).ends (.inr (m, b)) = (z, leaf m b)) ∧ ∀ m' b', z ≠ leaf m' b' := by
  cases b
  · exact ⟨baseTarget m, Or.inr rfl, fun _ _ => copy_ne_leaf _ _ _ _ _⟩
  · exact ⟨baseSource m, Or.inl rfl, fun _ _ => copy_ne_leaf _ _ _ _ _⟩

theorem leaf_inj {m m' : Fin G.sessions} {b b' : Bool} (h : (leaf m b : G.Vertex) = leaf m' b') :
    m = m' ∧ b = b' := by
  simpa [leaf] using h

theorem network_isSimple {σ : G.Assignment} (hσ : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) (hg : 3 ≤ g) : (network G σ).IsSimple := by
  have hcore := not_isCycle_of_le (coreNetwork_girth hσ hinj) hg
  refine ⟨fun e he => ?_, fun e f hef => ?_⟩
  · rcases e with e | ⟨m, b⟩
    · exact hcore.1 (.inl e) he
    · obtain ⟨z, hz, hz'⟩ := leafEdge_ends σ m b
      rcases hz with hz | hz <;> rw [hz] at he
      · exact hz' m b he.symm
      · exact hz' m b he
  · rcases e with e | ⟨m, b⟩ <;> rcases f with f | ⟨m', b'⟩
    · exact congrArg Sum.inl (Sum.inl_injective (hcore.2 (.inl e) (.inl f) hef))
    · have h1 := coreEnds_ne_leaf σ e m' b'
      obtain ⟨w, hw, -⟩ := leafEdge_ends σ m' b'
      have he : (network G σ).ends (.inl e) = coreEnds σ e := rfl
      rcases hef with h | h <;> rcases hw with hw | hw <;> rw [hw, he] at h <;>
        simp only [Prod.swap_prod_mk, Prod.ext_iff] at h
      · exact absurd h.1 h1.1
      · exact absurd h.2 h1.2
      · exact absurd h.2 h1.2
      · exact absurd h.1 h1.1
    · have h1 := coreEnds_ne_leaf σ f m b
      obtain ⟨w, hw, -⟩ := leafEdge_ends σ m b
      have he : (network G σ).ends (.inl f) = coreEnds σ f := rfl
      rcases hef with h | h <;> rcases hw with hw | hw <;> rw [hw, he] at h <;>
        simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at h
      · exact absurd h.1.symm h1.1
      · exact absurd h.2.symm h1.2
      · exact absurd h.1.symm h1.2
      · exact absurd h.2.symm h1.1
    · obtain ⟨z, hz, -⟩ := leafEdge_ends σ m b
      obtain ⟨w, hw, hw'⟩ := leafEdge_ends σ m' b'
      have key : (leaf m b : G.Vertex) = leaf m' b' := by
        rcases hef with h | h <;> rcases hz with hz | hz <;> rcases hw with hw | hw <;>
          rw [hz, hw] at h <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
        all_goals first
          | exact h.1
          | exact h.2
          | exact absurd h.1.symm (hw' _ _)
          | exact absurd h.2.symm (hw' _ _)
      obtain ⟨rfl, rfl⟩ := leaf_inj key
      rfl

theorem isLeaf_of_unique (N : Network) (v : N.V) (e₀ : N.E)
    (h : ∀ e, (N.ends e).1 = v ∨ (N.ends e).2 = v ↔ e = e₀) : N.IsLeaf v := by
  unfold Network.IsLeaf
  rw [Finset.card_eq_one]
  exact ⟨e₀, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (h e₀).2 rfl⟩,
      fun e he => (h e).1 (Finset.mem_filter.1 he).2⟩⟩

theorem network_isLeaf (σ : G.Assignment) (m : Fin G.sessions) (b : Bool) :
    (network G σ).IsLeaf (leaf m b) := by
  refine isLeaf_of_unique _ _ (.inr (m, b)) fun e => ⟨fun he' => ?_, fun he => ?_⟩
  · rcases e with e | ⟨m', b'⟩
    · have := coreEnds_ne_leaf σ e m b
      rcases he' with h | h
      · exact absurd h this.1
      · exact absurd h this.2
    · obtain ⟨w, hw, hw'⟩ := leafEdge_ends σ m' b'
      rcases hw with hw | hw <;> rw [hw] at he' <;> rcases he' with h | h
      · obtain ⟨rfl, rfl⟩ := leaf_inj h
        rfl
      · exact absurd h (hw' _ _)
      · exact absurd h (hw' _ _)
      · obtain ⟨rfl, rfl⟩ := leaf_inj h
        rfl
  · subst he
    obtain ⟨z, hz, -⟩ := leafEdge_ends σ m b
    rcases hz with hz | hz <;> rw [hz]
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem network_hasLeafTerminals (σ : G.Assignment) : (network G σ).HasLeafTerminals := by
  refine ⟨fun m m' h => ?_, fun m m' h => ?_, fun m m' h => ?_, fun m =>
    ⟨network_isLeaf σ m true, network_isLeaf σ m false⟩⟩
  · simpa [network, leaf] using h
  · simpa [network, leaf] using h
  · simp [network, leaf] at h

theorem reachable_copy (σ : G.Assignment)
    (hconn : ∀ i v, (G.layer i).underlyingGraph.Reachable (G.hub i) v) (i : G.I)
    (x : Fin (G.copies i)) (v : (G.layer i).V) :
    (network G σ).underlyingGraph.Reachable (.inl ()) (copy i x v) := by
  let f : (G.layer i).underlyingGraph →g (network G σ).underlyingGraph :=
    { toFun := copy i x
      map_rel' := by
        intro u w huw
        rw [Network.underlyingGraph, SimpleGraph.fromRel_adj] at huw ⊢
        refine ⟨fun e => huw.1 (copy_injective i x e), ?_⟩
        rcases huw.2 with ⟨e, he⟩ | ⟨e, he⟩
        · exact Or.inl ⟨.inl (.inl ⟨i, x, e⟩), by simp [network, networkEnds, coreEnds, he]⟩
        · exact Or.inr ⟨.inl (.inl ⟨i, x, e⟩), by simp [network, networkEnds, coreEnds, he]⟩ }
  have := (hconn i v).map f
  rwa [show f (G.hub i) = .inl () from copy_hub i x] at this

theorem network_connected (σ : G.Assignment)
    (hconn : ∀ i v, (G.layer i).underlyingGraph.Reachable (G.hub i) v) :
    (network G σ).underlyingGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl (), fun w => ?_⟩
  rcases w with ⟨⟩ | ⟨i, x, v, hv⟩ | ⟨m, b⟩
  · rfl
  · have := reachable_copy σ hconn i x v
    rwa [copy_of_ne x hv] at this
  · cases b
    · have hadj : (network G σ).underlyingGraph.Adj (leaf m false) (baseTarget m) := by
        rw [Network.underlyingGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => copy_ne_leaf _ _ _ _ _ h.symm, Or.inr ⟨.inr (m, false), rfl⟩⟩
      exact (reachable_copy σ hconn _ _ _).trans hadj.symm.reachable
    · have hadj : (network G σ).underlyingGraph.Adj (leaf m true) (baseSource m) := by
        rw [Network.underlyingGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => copy_ne_leaf _ _ _ _ _ h.symm, Or.inl ⟨.inr (m, true), rfl⟩⟩
      exact (reachable_copy σ hconn _ _ _).trans hadj.symm.reachable

theorem card_vertex_le :
    Fintype.card G.Vertex ≤
      1 + (∑ i, G.copies i * Fintype.card (G.layer i).V) + 2 * G.sessions := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  have : ∀ i, Fintype.card {v : (G.layer i).V // v ≠ G.hub i} ≤ Fintype.card (G.layer i).V :=
    fun i => Fintype.card_subtype_le _
  have h2 : ∑ i, G.copies i * Fintype.card {v : (G.layer i).V // v ≠ G.hub i} ≤
      ∑ i, G.copies i * Fintype.card (G.layer i).V :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (this i)
  omega

theorem card_le_card_vertex (i : G.I) (hc : 0 < G.copies i) :
    Fintype.card {v : (G.layer i).V // v ≠ G.hub i} ≤ Fintype.card G.Vertex :=
  Fintype.card_le_of_injective (fun v => .inr (.inl ⟨i, ⟨0, hc⟩, v⟩)) fun v w h => by
    simpa using h

theorem card_coreEdge :
    Fintype.card G.CoreEdge = (∑ i, G.copies i * Fintype.card (G.layer i).E) +
      Fintype.card {i // i ≠ G.base} * (G.sessions * 2) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]

end GluingData

end B0152
