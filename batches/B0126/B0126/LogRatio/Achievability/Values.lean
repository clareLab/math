module

public import B0126.LogRatio.Achievability.Extension

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
def vertexFunction : BaseVertex p k → codingField p k → Message p k
  | .inl l, y => ∑ col : Column p k,
      edgeMonomial col (coordinate l.1) (rightNeighbor (coordinate l.1) y) •
        extension p k (label p k (colorIndex p k (.inl l))) y col
  | .inr r, ξ => ∑ col : Column p k,
      edgeMonomial col (leftNeighbor (coordinate r.1) (frobeniusMap p k ξ)) (coordinate r.1) •
        extension p k ξ (label p k (colorIndex p k (.inr r))) col

theorem vertexFunction_inl (l : LeftVertex p k) (y : codingField p k) :
    vertexFunction p k (.inl l) y = ∑ col, leftTransform p k _ y ⟨l, rfl⟩ col •
      extension p k (label p k (colorIndex p k (.inl l))) y col := rfl

theorem vertexFunction_inr (r : RightVertex p k) (ξ : codingField p k) :
    vertexFunction p k (.inr r) ξ = ∑ col, rightTransform p k _ ξ ⟨r, rfl⟩ col •
      extension p k ξ (label p k (colorIndex p k (.inr r))) col := rfl

theorem vertexFunction_neighbor_inl (hk : 2 ≤ k) (l : LeftVertex p k) (t : Fin (fieldOrder p k)) :
    vertexFunction p k (neighbor p k (.inl l) t) (label p k (colorIndex p k (.inl l))) =
      vertexFunction p k (.inl l) (label p k t) := by
  rw [vertexFunction_inl]
  have hR : colorIndex p k (neighbor p k (.inl l) t) = t := colorIndex_neighbor _ t
  change ∑ col, edgeMonomial col (leftNeighbor (coordinate (baseRight p k (l, t)).1)
      (frobeniusMap p k (label p k (colorIndex p k (.inl l)))))
      (coordinate (baseRight p k (l, t)).1) •
      extension p k (label p k (colorIndex p k (.inl l)))
        (label p k (colorIndex p k (neighbor p k (.inl l) t))) col = _
  rw [hR]
  refine Finset.sum_congr rfl fun col _ => ?_
  have h := leftTransform_eq_rightTransform hk (colorIndex p k (.inl l)) t ⟨l, rfl⟩ col
  rw [h]
  rfl

theorem vertexFunction_neighbor (hk : 2 ≤ k) (v : BaseVertex p k) (t : Fin (fieldOrder p k)) :
    vertexFunction p k (neighbor p k v t) (label p k (colorIndex p k v)) =
      vertexFunction p k v (label p k t) := by
  rcases v with l | r
  · exact vertexFunction_neighbor_inl hk l t
  · set L := neighbor p k (.inr r) t with hL
    obtain ⟨l, hl⟩ : ∃ l, L = .inl l := ⟨_, rfl⟩
    have hg : colorIndex p k L = t := colorIndex_neighbor _ t
    have h := vertexFunction_neighbor_inl hk l (colorIndex p k (.inr r))
    have hn : neighbor p k (.inl l) (colorIndex p k (.inr r)) = .inr r := by
      rw [← hl, hL, neighbor_neighbor hk]
    rw [hn, ← hl, hg] at h
    exact h.symm

theorem vertexFunction_mem (hk : 2 ≤ k) (v : BaseVertex p k) :
    vertexFunction p k v ∈
      polynomialMaps (codingField p k) (Message p k) (lateStart p k - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hdeg : degreeBound p k + interpolationDegree p k ≤ lateStart p k - 1 := by
    unfold interpolationDegree
    omega
  refine polynomialMaps_mono hdeg ?_
  rcases v with l | r
  · have : vertexFunction p k (.inl l) = fun y => ∑ col, leftTransform p k _ y ⟨l, rfl⟩ col •
        extension p k (label p k (colorIndex p k (.inl l))) y col := rfl
    rw [this]
    exact sum_fun_mem _ _ fun col _ => smul_mem (leftTransform_mem _ _ col)
      (apply_mem (extension_mem_right hk _) col)
  · have : vertexFunction p k (.inr r) = fun ξ => ∑ col, rightTransform p k _ ξ ⟨r, rfl⟩ col •
        extension p k ξ (label p k (colorIndex p k (.inr r))) col := rfl
    rw [this]
    exact sum_fun_mem _ _ fun col _ => smul_mem (rightTransform_mem _ _ col)
      (apply_mem (extension_mem_left hk _) col)

theorem vertexFunction_early (hk : 2 ≤ k) {v : BaseVertex p k}
    (hv : (colorIndex p k v).val < earlyCount p k) : vertexFunction p k v = earlyValue p k v := by
  funext y
  rcases v with l | r
  · rw [vertexFunction_inl]
    simp_rw [extension_row hk hv]
    exact sum_leftTransform_rowFunction hk _ y ⟨l, rfl⟩
  · rw [vertexFunction_inr]
    simp_rw [extension_column hk hv]
    exact sum_rightTransform_columnFunction hk _ y ⟨r, rfl⟩

theorem vertexFunction_earlyEnd (hk : 2 ≤ k) (d : Demand p k) :
    vertexFunction p k (earlyEnd p k d) (label p k (colorIndex p k (lateEnd p k d))) =
      unitVector p k d := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hd := d.2
  unfold IsDeleted IsDeletedCell at hd
  have he : edgeAt p k (earlyEnd p k d) (colorIndex p k (lateEnd p k d)) = d.1 := by
    unfold earlyEnd lateEnd
    split_ifs with h
    · exact Prod.ext rfl (colorIndex_inr_rightNeighborVertex d.1.1 d.1.2)
    · show (leftNeighborVertex (baseRight p k d.1).1
        (label p k (colorIndex p k (.inl d.1.1)) ^ baseOrder p k),
          colorIndex p k (.inr (baseRight p k d.1))) = d.1
      rw [← color_eq_of_colorIndex_inl rfl]
      exact Prod.ext (leftNeighborVertex_rightNeighborVertex hk d.1.1 _)
        (colorIndex_inr_rightNeighborVertex d.1.1 d.1.2)
  have hv : (colorIndex p k (earlyEnd p k d)).val < earlyCount p k := by
    unfold earlyEnd
    split_ifs with h
    · exact h
    · rw [show colorIndex p k (.inr (baseRight p k d.1)) = d.1.2 from
        colorIndex_inr_rightNeighborVertex d.1.1 d.1.2]
      omega
  have hdel : IsDeleted p k (edgeAt p k (earlyEnd p k d) (colorIndex p k (lateEnd p k d))) := by
    rw [he]
    exact d.2
  rw [vertexFunction_early hk hv, earlyValue, earlyFunction_apply_deleted hk _ hv hdel]
  congr 1
  exact Subtype.ext he

variable (p k) in
def hubSpan : Submodule (codingField p k) (Message p k) :=
  Submodule.span (codingField p k) {x | ∃ u : BaseVertex p k, ∃ t : Fin (fieldOrder p k),
    earlyCount p k ≤ (colorIndex p k u).val ∧ (colorIndex p k u).val < lateStart p k ∧
      t.val < earlyCount p k ∧ x = vertexFunction p k u (label p k t)}

theorem extension_mem_hubSpan_of_early_column (hk : 2 ≤ k) {a t : Fin (fieldOrder p k)}
    (ha : earlyCount p k ≤ a.val) (ha' : a.val < lateStart p k) (ht : t.val < earlyCount p k)
    (col : Column p k) : extension p k (label p k a) (label p k t) col ∈ hubSpan p k := by
  rw [extension_column hk ht]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  have hr : (colorIndex p k (.inr r.1)).val < earlyCount p k := by rw [r.2]; exact ht
  rw [← vertexFunction_early hk hr]
  show vertexFunction p k (.inr r.1) (label p k a) ∈ hubSpan p k
  rw [← vertexFunction_neighbor hk]
  apply Submodule.subset_span
  refine ⟨neighbor p k (.inr r.1) a, colorIndex p k (.inr r.1), ?_, ?_, hr, rfl⟩ <;>
    rw [colorIndex_neighbor] <;> omega

theorem extension_mem_hubSpan_of_early_row (hk : 2 ≤ k) {b t : Fin (fieldOrder p k)}
    (hb : earlyCount p k ≤ b.val) (hb' : b.val < lateStart p k) (ht : t.val < earlyCount p k)
    (col : Column p k) : extension p k (label p k t) (label p k b) col ∈ hubSpan p k := by
  rw [extension_row hk ht]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  have hl : (colorIndex p k (.inl l.1)).val < earlyCount p k := by rw [l.2]; exact ht
  rw [← vertexFunction_early hk hl]
  show vertexFunction p k (.inl l.1) (label p k b) ∈ hubSpan p k
  rw [← vertexFunction_neighbor hk]
  apply Submodule.subset_span
  refine ⟨neighbor p k (.inl l.1) b, colorIndex p k (.inl l.1), ?_, ?_, hl, rfl⟩ <;>
    rw [colorIndex_neighbor] <;> omega

theorem mem_hubSpan_of_nodes (hk : 2 ≤ k) {g : codingField p k → Message p k}
    (hg : g ∈ polynomialMaps (codingField p k) (Message p k) (interpolationDegree p k))
    (h : ∀ t : Fin (fieldOrder p k), t.val < earlyCount p k + degreeBound p k →
      g (label p k t) ∈ hubSpan p k) (y : codingField p k) : g y ∈ hubSpan p k := by
  refine mem_of_nodes (card_interpolationNodes hk) hg (fun σ hσ => ?_) y
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hσ
  exact h t (Finset.mem_filter.mp ht).2

theorem extension_mem_hubSpan_left_of_corner (hk : 2 ≤ k) {a : Fin (fieldOrder p k)}
    (ha : earlyCount p k ≤ a.val) (ha' : a.val < earlyCount p k + degreeBound p k)
    (y : codingField p k) (col : Column p k) :
    extension p k (label p k a) y col ∈ hubSpan p k := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  refine mem_hubSpan_of_nodes hk (g := fun y => extension p k (label p k a) y col)
    (apply_mem (extension_mem_right hk _) col) (fun t ht => ?_) y
  by_cases h : t.val < earlyCount p k
  · exact extension_mem_hubSpan_of_early_column hk ha (by omega) h col
  · rw [extension_corner ha ha' (by omega) ht]
    exact Submodule.zero_mem _

theorem extension_mem_hubSpan_right_of_corner (hk : 2 ≤ k) {b : Fin (fieldOrder p k)}
    (hb : earlyCount p k ≤ b.val) (hb' : b.val < earlyCount p k + degreeBound p k)
    (x : codingField p k) (col : Column p k) :
    extension p k x (label p k b) col ∈ hubSpan p k := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  refine mem_hubSpan_of_nodes hk (g := fun x => extension p k x (label p k b) col)
    (apply_mem (extension_mem_left hk _) col) (fun t ht => ?_) x
  by_cases h : t.val < earlyCount p k
  · exact extension_mem_hubSpan_of_early_row hk hb (by omega) h col
  · rw [extension_corner (by omega) ht hb hb']
    exact Submodule.zero_mem _

theorem extension_mem_hubSpan_left (hk : 2 ≤ k) {a : Fin (fieldOrder p k)}
    (ha : earlyCount p k ≤ a.val) (ha' : a.val < lateStart p k) (y : codingField p k)
    (col : Column p k) : extension p k (label p k a) y col ∈ hubSpan p k := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  refine mem_hubSpan_of_nodes hk (g := fun y => extension p k (label p k a) y col)
    (apply_mem (extension_mem_right hk _) col) (fun t ht => ?_) y
  by_cases h : t.val < earlyCount p k
  · exact extension_mem_hubSpan_of_early_column hk ha ha' h col
  · exact extension_mem_hubSpan_right_of_corner hk (by omega) ht _ col

theorem extension_mem_hubSpan_right (hk : 2 ≤ k) {b : Fin (fieldOrder p k)}
    (hb : earlyCount p k ≤ b.val) (hb' : b.val < lateStart p k) (x : codingField p k)
    (col : Column p k) : extension p k x (label p k b) col ∈ hubSpan p k := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  refine mem_hubSpan_of_nodes hk (g := fun x => extension p k x (label p k b) col)
    (apply_mem (extension_mem_left hk _) col) (fun t ht => ?_) x
  by_cases h : t.val < earlyCount p k
  · exact extension_mem_hubSpan_of_early_row hk hb hb' h col
  · exact extension_mem_hubSpan_left_of_corner hk (by omega) ht _ col

theorem vertexFunction_mem_hubSpan (hk : 2 ≤ k) {v : BaseVertex p k}
    (hv : earlyCount p k ≤ (colorIndex p k v).val) (hv' : (colorIndex p k v).val < lateStart p k)
    (y : codingField p k) : vertexFunction p k v y ∈ hubSpan p k := by
  rcases v with l | r
  · exact Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _
      (extension_mem_hubSpan_left hk hv hv' y col)
  · exact Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _
      (extension_mem_hubSpan_right hk hv hv' y col)

end

end Construction

end B0126.LogRatio
