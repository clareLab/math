module

public import B0126.LogRatio.Construction.Counting

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
def height : Vertex p k → ℕ
  | .inl _ => 0
  | .inr (.inl _) => pathLength k
  | .inr (.inr (.inl (_, t))) => t.val + 1
  | .inr (.inr (.inr _)) => 0

theorem height_pathVertex (π : PathIndex p k) {t : ℕ} (ht : t ≤ pathLength k) :
    height p k (pathVertex p k π t) = t := by
  unfold pathVertex
  split_ifs with h0 h1
  · subst h0
    rfl
  · show t - 1 + 1 = t
    omega
  · show pathLength k = t
    omega

theorem pathVertex_of_pos (π : PathIndex p k) {t : ℕ} (h0 : 0 < t) (h1 : t < pathLength k) :
    pathVertex p k π t = .inr (.inr (.inl (π, ⟨t - 1, by omega⟩))) := by
  unfold pathVertex
  rw [dite_eq_right (by omega), dite_eq_left h1]

theorem pathVertex_ne_leaf (π : PathIndex p k) (t : ℕ) (d : Demand p k) (b : Bool) :
    pathVertex p k π t ≠ leaf p k d b := by
  unfold pathVertex leaf
  split_ifs <;> simp

theorem pathVertex_ne_inl (π : PathIndex p k) {t : ℕ} (h0 : 0 < t) (ht : t ≤ pathLength k)
    (v : BaseVertex p k) : pathVertex p k π t ≠ .inl v := by
  intro h
  have := congrArg (height p k) h
  rw [height_pathVertex π ht] at this
  exact absurd this (by simp [height]; omega)

theorem network_ends_ne (e : (network p k).E) :
    ((network p k).ends e).1 ≠ ((network p k).ends e).2 := by
  rcases e with x | ⟨π, t⟩ | ⟨d, b⟩
  · simp [network, edgeEnds]
  · show pathVertex p k π t ≠ pathVertex p k π (t + 1)
    intro h
    have := congrArg (height p k) h
    rw [height_pathVertex π (by omega), height_pathVertex π (by omega)] at this
    omega
  · cases b <;> simp [network, edgeEnds, leaf]

theorem eq_of_sym2_ends (hk : 2 ≤ k) {e f : (network p k).E}
    (h : s(((network p k).ends e).1, ((network p k).ends e).2) =
      s(((network p k).ends f).1, ((network p k).ends f).2)) : e = f := by
  have hL := three_le_pathLength hk
  rw [Sym2.eq_iff] at h
  rcases e with x | ⟨π, t⟩ | ⟨d, b⟩ <;> rcases f with y | ⟨π', t'⟩ | ⟨d', b'⟩
  · simp only [network, edgeEnds, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
      or_false] at h
    obtain ⟨h1, h2⟩ := h
    have hc := congrArg (fun r => coordinate r.1 0) h2
    simp only [baseRight, color_rightNeighborVertex] at hc
    have hj := (label p k).injective hc
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 hj))
  · exfalso
    change (_ = pathVertex p k π' t' ∧ _ = pathVertex p k π' (t' + 1)) ∨
      (_ = pathVertex p k π' (t' + 1) ∧ _ = pathVertex p k π' t') at h
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact pathVertex_ne_inl π' (t := t' + 1) (by omega) (by have := t'.isLt; omega) _ h2.symm
    · exact pathVertex_ne_inl π' (t := t' + 1) (by omega) (by have := t'.isLt; omega) _ h1.symm
  · exfalso
    cases b' <;> simp [network, edgeEnds, leaf] at h
  · exfalso
    change (pathVertex p k π t = _ ∧ pathVertex p k π (t + 1) = _) ∨
      (pathVertex p k π t = _ ∧ pathVertex p k π (t + 1) = _) at h
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact pathVertex_ne_inl π (t := t + 1) (by omega) (by have := t.isLt; omega) _ h2
    · exact pathVertex_ne_inl π (t := t + 1) (by omega) (by have := t.isLt; omega) _ h2
  · change (pathVertex p k π t = pathVertex p k π' t' ∧
        pathVertex p k π (t + 1) = pathVertex p k π' (t' + 1)) ∨
      (pathVertex p k π t = pathVertex p k π' (t' + 1) ∧
        pathVertex p k π (t + 1) = pathVertex p k π' t') at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht := congrArg (height p k) h1
      rw [height_pathVertex π (by omega), height_pathVertex π' (by omega)] at ht
      have htt : t = t' := Fin.ext ht
      subst htt
      have := t.isLt
      by_cases ht1 : (t : ℕ) + 1 < pathLength k
      · rw [pathVertex_of_pos π (by omega) ht1, pathVertex_of_pos π' (by omega) ht1] at h2
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
        rw [h2.1]
      · rw [pathVertex_of_pos π (by omega) (by omega),
          pathVertex_of_pos π' (by omega) (by omega)] at h1
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
        rw [h1.1]
    · have h3 := congrArg (height p k) h1
      have h4 := congrArg (height p k) h2
      rw [height_pathVertex π (by omega), height_pathVertex π' (by omega)] at h3 h4
      omega
  · exfalso
    cases b' <;> simp only [network, edgeEnds] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact pathVertex_ne_leaf _ _ _ _ h1
      | exact pathVertex_ne_leaf _ _ _ _ h2
  · exfalso
    cases b <;> simp [network, edgeEnds, leaf] at h
  · exfalso
    cases b <;> simp only [network, edgeEnds] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact pathVertex_ne_leaf _ _ _ _ h1.symm
      | exact pathVertex_ne_leaf _ _ _ _ h2.symm
  · cases b <;> cases b' <;> simp [network, edgeEnds, leaf] at h ⊢
    all_goals first
      | exact h.1
      | exact h.2

theorem network_isSimple (hk : 2 ≤ k) : (network p k).IsSimple := by
  refine ⟨network_ends_ne, fun e f h => eq_of_sym2_ends hk ?_⟩
  rcases h with h | h
  · rw [h]
  · rw [h, Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]

theorem adj_of_edge (e : (network p k).E) :
    (network p k).underlyingGraph.Adj ((network p k).ends e).1 ((network p k).ends e).2 := by
  unfold Network.underlyingGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨network_ends_ne e, Or.inl ⟨e, rfl⟩⟩

variable (p k) in
def hub : Vertex p k := .inr (.inl ())

theorem pathVertex_pathLength (π : PathIndex p k) : pathVertex p k π (pathLength k) = hub p k := by
  unfold pathVertex
  rw [dite_eq_right (by unfold pathLength; omega), dite_eq_right (by omega)]
  rfl

theorem reachable_pathVertex (π : PathIndex p k) :
    ∀ u, u ≤ pathLength k →
      (network p k).underlyingGraph.Reachable (pathVertex p k π (pathLength k - u)) (hub p k) := by
  intro u
  induction u with
  | zero =>
    intro _
    rw [Nat.sub_zero, pathVertex_pathLength]
    exact SimpleGraph.Reachable.refl _
  | succ u ih =>
    intro hu
    have e := adj_of_edge (p := p) (k := k)
      (Sum.inr (Sum.inl (π, ⟨pathLength k - (u + 1), by omega⟩)))
    change (network p k).underlyingGraph.Adj (pathVertex p k π (pathLength k - (u + 1)))
      (pathVertex p k π (pathLength k - (u + 1) + 1)) at e
    rw [show pathLength k - (u + 1) + 1 = pathLength k - u by omega] at e
    exact e.reachable.trans (ih (by omega))

theorem reachable_middle (hk : 2 ≤ k) (v : MiddleVertex p k) :
    (network p k).underlyingGraph.Reachable (.inl v.1) (hub p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hA : 0 < earlyCount p k := by
    have := eight_mul_earlyCount hp hk
    omega
  have := reachable_pathVertex (v, true, ⟨0, hA⟩) (pathLength k) le_rfl
  rwa [Nat.sub_self] at this

theorem reachable_base (hk : 2 ≤ k) (v : BaseVertex p k) :
    (network p k).underlyingGraph.Reachable (.inl v) (hub p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hAB := earlyCount_lt_lateStart hp hk
  have hBq : lateStart p k ≤ fieldOrder p k := by unfold lateStart; omega
  let j₀ : Fin (fieldOrder p k) := ⟨earlyCount p k, by omega⟩
  rcases v with l | r
  · have hx : ¬IsDeleted p k (l, j₀) := by
      unfold IsDeleted IsDeletedCell
      simp only [j₀]
      omega
    have e := adj_of_edge (p := p) (k := k) (Sum.inl ⟨(l, j₀), hx⟩)
    have hm := reachable_middle (p := p) (k := k) hk
      ⟨.inr (baseRight p k (l, j₀)), by
        rw [baseRight, colorIndex_inr_rightNeighborVertex l j₀]
        exact ⟨le_rfl, hAB⟩⟩
    exact e.reachable.trans hm
  · let L := leftNeighborVertex r.1 (label p k j₀ ^ baseOrder p k)
    have hg : colorIndex p k (.inl L) = j₀ := colorIndex_inl_leftNeighborVertex r j₀
    have hx : ¬IsDeleted p k (L, colorIndex p k (.inr r)) := by
      unfold IsDeleted IsDeletedCell
      rw [hg]
      simp only [j₀]
      omega
    have e := adj_of_edge (p := p) (k := k) (Sum.inl ⟨(L, colorIndex p k (.inr r)), hx⟩)
    have hR : baseRight p k (L, colorIndex p k (.inr r)) = r := by
      unfold baseRight
      rw [← color_eq_of_colorIndex_inr rfl]
      exact rightNeighborVertex_leftNeighborVertex hk r _
    change (network p k).underlyingGraph.Adj (.inl (.inl L))
      (.inl (.inr (baseRight p k (L, colorIndex p k (.inr r))))) at e
    rw [hR] at e
    have hm := reachable_middle (p := p) (k := k) hk ⟨.inl L, by rw [hg]; exact ⟨le_rfl, hAB⟩⟩
    exact e.symm.reachable.trans hm

theorem reachable_hub (hk : 2 ≤ k) (v : (network p k).V) :
    (network p k).underlyingGraph.Reachable v (hub p k) := by
  have hL := three_le_pathLength hk
  rcases v with m | ⟨⟩ | ⟨π, u⟩ | ⟨d, b⟩
  · exact reachable_base hk m
  · rfl
  · have := reachable_pathVertex π (pathLength k - (u.val + 1)) (by omega)
    rwa [show pathLength k - (pathLength k - (u.val + 1)) = u.val + 1 by omega,
      pathVertex_of_pos π (by omega) (by omega)] at this
  · have e := adj_of_edge (p := p) (k := k) (Sum.inr (Sum.inr (d, b)))
    cases b
    · exact e.symm.reachable.trans (reachable_base hk _)
    · exact e.reachable.trans (reachable_base hk _)

theorem network_connected (hk : 2 ≤ k) : (network p k).underlyingGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reachable_hub hk u).trans (reachable_hub hk v).symm, ⟨hub p k⟩⟩

theorem isLeaf_src (d : (network p k).S) : (network p k).IsLeaf ((network p k).src d) := by
  unfold Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨Sum.inr (Sum.inr (d, true)),
    Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun e he => ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with x | ⟨π, t⟩ | ⟨d', b'⟩
    · simp [network, edgeEnds, leaf] at he
    · exfalso
      rcases he with h | h
      · exact pathVertex_ne_leaf π t d true h
      · exact pathVertex_ne_leaf π (t + 1) d true h
    · cases b' <;> simp [network, edgeEnds, leaf] at he ⊢
      all_goals exact he

theorem isLeaf_snk (d : (network p k).S) : (network p k).IsLeaf ((network p k).snk d) := by
  unfold Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨Sum.inr (Sum.inr (d, false)),
    Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun e he => ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with x | ⟨π, t⟩ | ⟨d', b'⟩
    · simp [network, edgeEnds, leaf] at he
    · exfalso
      rcases he with h | h
      · exact pathVertex_ne_leaf π t d false h
      · exact pathVertex_ne_leaf π (t + 1) d false h
    · cases b' <;> simp [network, edgeEnds, leaf] at he ⊢
      all_goals exact he

theorem network_hasLeafTerminals : (network p k).HasLeafTerminals := by
  refine ⟨fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_, fun d =>
    ⟨isLeaf_src d, isLeaf_snk d⟩⟩
  · exact congrArg Prod.fst (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
  · exact congrArg Prod.fst (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
  · have := congrArg Prod.snd (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
    cases this

end

end Construction

end B0126.LogRatio
