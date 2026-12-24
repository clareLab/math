module

public import B0082.Graph.SubdivisionGraph

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem dartWalkLength_mapLe {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) {u v : V} (p : G₁.Walk u v) :
    dartWalkLength w (p.mapLe h) = dartWalkLength w p := by
  unfold dartWalkLength
  rw [Walk.mapLe, Walk.darts_map, List.map_map]
  rfl

theorem dartWalkLength_rotate [DecidableEq V] {G' : SimpleGraph V} {w' : V → V → ℝ} {u v : V}
    (c : G'.Walk v v)
    (h : u ∈ c.support) : dartWalkLength w' (c.rotate u h) = dartWalkLength w' c := by
  unfold dartWalkLength
  exact ((Walk.rotate_darts c u h).perm.map _).sum_eq

theorem edgeSubdivision_cycle_length (hw : IsEdgeWeight G w)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c) (d₀ : G.Dart)
    (σ : ℝ) :
    ∀ v (c : (edgeSubdivision G d₀.fst d₀.snd).Walk v v), c.IsCycle →
      2 * Real.pi ≤ dartWalkLength (edgeSubdivisionWeight w d₀.fst d₀.snd σ) c := by
  classical
  intro v c hc
  have hne : d₀.fst ≠ d₀.snd := d₀.adj.ne
  have hle : G.deleteEdges {s(d₀.fst, d₀.snd)} ≤ G := deleteEdges_le _
  by_cases hn : none ∈ c.support
  · have hrc : (c.rotate none hn).IsCycle := hc.rotate hn
    rw [← dartWalkLength_rotate c hn]
    generalize c.rotate none hn = c' at hrc ⊢
    cases c' with
    | nil => exact absurd hrc Walk.not_isCycle_nil
    | cons h q =>
      rename_i y
      cases y with
      | none => exact h.elim
      | some x =>
        obtain ⟨hq, hqe⟩ := (Walk.cons_isCycle_iff q h).mp hrc
        cases hrev : q.reverse with
        | cons h₂ r =>
          rename_i z
          cases z with
          | none => exact h₂.elim
          | some y =>
            have hq2 : q = r.reverse.append (Walk.cons h₂.symm Walk.nil) := by
              rw [← Walk.reverse_reverse q, hrev, Walk.reverse_cons]
            rw [hq2] at hq hqe ⊢
            have hm : r.reverse.IsPath := hq.of_append_left
            have hsupp := hq.support_nodup
            rw [Walk.support_append] at hsupp
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at hsupp
            have hnm : none ∉ r.reverse.support := by
              intro hmem
              exact (List.nodup_append.mp hsupp).2.2 _ hmem _ (List.mem_singleton_self _) rfl
            have hxy : x ≠ y := by
              rintro rfl
              apply hqe
              rw [Walk.edges_append, Walk.edges_cons, Walk.edges_nil]
              exact List.mem_append_right _ (List.mem_singleton.mpr Sym2.eq_swap)
            have hS : ∀ a ∈ r.reverse.support, a ∈ {a : Option V | a.isSome} := by
              intro a ha
              cases a with
              | none => exact absurd ha hnm
              | some a => rfl
            let m₀ : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Walk x y :=
              (r.reverse.induce {a : Option V | a.isSome} hS).map
                (edgeSubdivisionHom G d₀.fst d₀.snd)
            have hm₀ : m₀.IsPath :=
              (Walk.isPath_map_iff_of_injective (edgeSubdivisionHom_injective G _ _)).mpr
                (Walk.isPath_induce.mpr hm)
            have hl₀ : dartWalkLength w m₀ =
                dartWalkLength (edgeSubdivisionWeight w d₀.fst d₀.snd σ) r.reverse :=
              dartWalkLength_map_induce d₀ σ r.reverse hS
            have hx := h
            have hy : y = d₀.fst ∨ y = d₀.snd := h₂
            have hpair : (x = d₀.fst ∧ y = d₀.snd) ∨ (x = d₀.snd ∧ y = d₀.fst) := by
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · exact absurd (hx.trans hy.symm) hxy
              · exact Or.inl ⟨hx, hy⟩
              · exact Or.inr ⟨hx, hy⟩
              · exact absurd (hx.trans hy.symm) hxy
            have hadj : G.Adj y x := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact d₀.adj.symm
              · exact d₀.adj
            have hedge : s(y, x) = s(d₀.fst, d₀.snd) := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Sym2.eq_swap
              · rfl
            have hcyc : (Walk.cons hadj (m₀.mapLe hle)).IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨hm₀.mapLe hle, ?_⟩
              rw [Walk.edges_mapLe_eq_edges]
              intro hmem
              have := Walk.edges_subset_edgeSet m₀ hmem
              rw [edgeSet_deleteEdges, hedge] at this
              exact this.2 rfl
            have h2π := hC y _ hcyc
            rw [dartWalkLength_cons, dartWalkLength_mapLe, hl₀] at h2π
            rw [dartWalkLength_cons, dartWalkLength_append, dartWalkLength_cons, dartWalkLength_nil]
            have hω : w y x = w d₀.fst d₀.snd := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ((hw _ _ d₀.adj).2).symm
              · rfl
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [edgeSubdivisionWeight, hne.symm] at h2π ⊢
              linarith
            · simp [edgeSubdivisionWeight, hne.symm] at h2π ⊢
              linarith
  · have hS : ∀ a ∈ c.support, a ∈ {a : Option V | a.isSome} := by
      intro a ha
      cases a with
      | none => exact absurd ha hn
      | some a => rfl
    let c₀ := (c.induce {a : Option V | a.isSome} hS).map (edgeSubdivisionHom G d₀.fst d₀.snd)
    have hc₀ : c₀.IsCycle :=
      (Walk.isCycle_map_iff_of_injective (edgeSubdivisionHom_injective G _ _)).mpr
        (Walk.isCycle_induce.mpr hc)
    have h2π := hC _ _ (hc₀.mapLe hle)
    rw [dartWalkLength_mapLe] at h2π
    rwa [← dartWalkLength_map_induce d₀ σ c hS]

end B0082
