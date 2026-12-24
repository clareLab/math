module

public import B0082.Graph.Maximal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

variable (w) in
noncomputable def edgeLength : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (w u v + w v u) / 2, fun _ _ => by ring⟩

theorem dartWalkLength_eq_sum_edges (hw : IsEdgeWeight G w)
    {u v : V} (p : G.Walk u v) : dartWalkLength w p = (p.edges.map (edgeLength w)).sum := by
  unfold dartWalkLength
  rw [Walk.edges, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  show w d.fst d.snd = (w d.fst d.snd + w d.snd d.fst) / 2
  rw [← (hw _ _ d.adj).2]
  ring

theorem edgeLength_nonneg (hw : IsEdgeWeight G w)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 ≤ edgeLength w e := by
  induction e using Sym2.ind with
  | _ a b =>
    have h := (hw a b (G.mem_edgeSet.mp he))
    show 0 ≤ (w a b + w b a) / 2
    linarith [h.2]

theorem tripod_of_vertices [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c) {o p₁ p₂ x : V}
    (hx : weightedDist G w p₁ x + weightedDist G w x p₂ = weightedDist G w p₁ p₂)
    (hper : weightedDist G w o p₁ + weightedDist G w o p₂ + weightedDist G w p₁ p₂ <
      2 * Real.pi) :
    weightedDist G w o x + weightedDist G w x p₁ ≤ weightedDist G w o p₁ ∨
      weightedDist G w o x + weightedDist G w x p₂ ≤ weightedDist G w o p₂ := by
  classical
  obtain ⟨W₁, hW₁, hl₁⟩ := exists_isPath_dartWalkLength_eq hw hG o p₁
  obtain ⟨W₂, hW₂, hl₂⟩ := exists_isPath_dartWalkLength_eq hw hG o p₂
  obtain ⟨Wa, -, hla⟩ := exists_isPath_dartWalkLength_eq hw hG p₁ x
  obtain ⟨Wb, -, hlb⟩ := exists_isPath_dartWalkLength_eq hw hG x p₂
  have hl₃ : dartWalkLength w (Wa.append Wb) = weightedDist G w p₁ p₂ := by
    rw [dartWalkLength_append, hla, hlb, hx]
  have hW₃ : (Wa.append Wb).IsPath := isPath_of_dartWalkLength_eq hw _ hl₃
  have hx₃ : x ∈ (Wa.append Wb).support :=
    (Walk.mem_support_append_iff Wa Wb).mpr (Or.inl Wa.end_mem_support)
  let E : Set (Sym2 V) :=
    {e | e ∈ W₁.edges ∨ e ∈ W₂.edges ∨ e ∈ (Wa.append Wb).edges}
  have hEG : ∀ e ∈ E, e ∈ G.edgeSet := by
    rintro e (he | he | he) <;> exact Walk.edges_subset_edgeSet _ he
  let H := SimpleGraph.fromEdgeSet E
  have hHG : H ≤ G := by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    exact G.mem_edgeSet.mp (hEG _ hab.1)
  have hacyc : H.IsAcyclic := by
    intro v c hc
    have h2π := hC v (c.mapLe hHG) (hc.mapLe hHG)
    rw [dartWalkLength_eq_sum_edges hw, Walk.edges_mapLe_eq_edges,
      ← List.sum_toFinset _ hc.edges_nodup] at h2π
    have hsub : c.edges.toFinset ⊆
        (W₁.edges.toFinset ∪ W₂.edges.toFinset) ∪ (Wa.append Wb).edges.toFinset := by
      intro e he
      have he' : e ∈ H.edgeSet := Walk.edges_subset_edgeSet c (List.mem_toFinset.mp he)
      rw [edgeSet_fromEdgeSet] at he'
      simp only [Finset.mem_union, List.mem_toFinset]
      rcases he'.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hnn : ∀ e ∈ (W₁.edges.toFinset ∪ W₂.edges.toFinset) ∪ (Wa.append Wb).edges.toFinset,
        0 ≤ edgeLength w e := by
      intro e he
      refine edgeLength_nonneg hw (hEG e ?_)
      simp only [Finset.mem_union, List.mem_toFinset] at he
      rcases he with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have s1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => hnn e he
    have s2 := Finset.sum_union_inter (s₁ := W₁.edges.toFinset ∪ W₂.edges.toFinset)
      (s₂ := (Wa.append Wb).edges.toFinset) (f := edgeLength w)
    have s3 := Finset.sum_union_inter (s₁ := W₁.edges.toFinset) (s₂ := W₂.edges.toFinset)
      (f := edgeLength w)
    have n1 : 0 ≤ ∑ e ∈ (W₁.edges.toFinset ∪ W₂.edges.toFinset) ∩
        (Wa.append Wb).edges.toFinset, edgeLength w e :=
      Finset.sum_nonneg fun e he => hnn e (Finset.mem_union_left _ (Finset.mem_inter.mp he).1)
    have n2 : 0 ≤ ∑ e ∈ W₁.edges.toFinset ∩ W₂.edges.toFinset, edgeLength w e :=
      Finset.sum_nonneg fun e he => hnn e (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_inter.mp he).1))
    rw [List.sum_toFinset _ hW₁.edges_nodup, ← dartWalkLength_eq_sum_edges hw, hl₁,
      List.sum_toFinset _ hW₂.edges_nodup, ← dartWalkLength_eq_sum_edges hw, hl₂] at s3
    rw [List.sum_toFinset _ hW₃.edges_nodup, ← dartWalkLength_eq_sum_edges hw, hl₃] at s2
    linarith
  have t₁ : ∀ e ∈ W₁.edges, e ∈ H.edgeSet := fun e he => by
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet _ he)⟩
  have t₂ : ∀ e ∈ W₂.edges, e ∈ H.edgeSet := fun e he => by
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inr (Or.inl he), G.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet _ he)⟩
  have t₃ : ∀ e ∈ (Wa.append Wb).edges, e ∈ H.edgeSet := fun e he => by
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inr (Or.inr he), G.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet _ he)⟩
  let Q := ((W₁.transfer H t₁).reverse.append (W₂.transfer H t₂)).bypass
  have hQ := (hacyc.subsingleton_path p₁ p₂).elim ⟨Q, Walk.bypass_isPath _⟩
    ⟨(Wa.append Wb).transfer H t₃, hW₃.transfer t₃⟩
  have hxQ : x ∈ Q.support := by
    have := congrArg (fun P : H.Path p₁ p₂ => x ∈ P.1.support) hQ
    simp only at this
    rw [this, Walk.support_transfer]
    exact hx₃
  have hx12 := Walk.support_bypass_subset_support _ hxQ
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
    Walk.support_transfer, Walk.support_transfer] at hx12
  rcases hx12 with h | h
  · left
    have e := dartWalkLength_append w (W₁.takeUntil x h) (W₁.dropUntil x h)
    rw [Walk.take_spec, hl₁] at e
    linarith [weightedDist_le hw (W₁.takeUntil x h), weightedDist_le hw (W₁.dropUntil x h)]
  · right
    have e := dartWalkLength_append w (W₂.takeUntil x h) (W₂.dropUntil x h)
    rw [Walk.take_spec, hl₂] at e
    linarith [weightedDist_le hw (W₂.takeUntil x h), weightedDist_le hw (W₂.dropUntil x h)]

end B0082
