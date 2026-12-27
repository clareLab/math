module

public import B0089.SuffixSupport

@[expose] public section

namespace B0147

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads B0089 Finset

noncomputable def boundaryRows (p : Shape) (k : Nat) (D : Family) : Finset Nat :=
  ((boundary p k D).filter fun w => w.unpair.1 = 1).image index

noncomputable def boundaryChains (p : Shape) (k : Nat) (D : Family) : Finset Nat :=
  ((boundary p k D).filter fun w => ¬w.unpair.1 = 1).image index

noncomputable def absentChains (p : Shape) (k : Nat) (D : Family) : Finset Nat :=
  range p.r \ boundaryChains p k D

variable {p : Shape} {k s a b u v j c z : Nat} {D : Family}
  {T : B0089.Statements.Refutation (problem p.graph k) k s Semantic} {X : Finset Nat}

theorem rows_add_chains_le (p : Shape) (k : Nat) (D : Family) :
    (boundaryRows p k D).card + (boundaryChains p k D).card ≤ (boundary p k D).card := by
  rw [← card_filter_add_card_filter_not (s := boundary p k D) (fun w => w.unpair.1 = 1)]
  exact Nat.add_le_add card_image_le card_image_le

theorem rows_add_chains_le_bound (hk : 0 < k) {t : Nat} (ht : t ≤ T.last) :
    (boundaryRows p k (T.config t)).card + (boundaryChains p k (T.config t)).card ≤
      supportBound k (k+1) s :=
  (rows_add_chains_le p k _).trans (boundary_card_le T hk ht)

theorem card_absentChains (p : Shape) (k : Nat) (D : Family) :
    p.r - (boundaryChains p k D).card ≤ (absentChains p k D).card := by
  have le := le_card_sdiff (boundaryChains p k D) (range p.r)
  rwa [card_range] at le

theorem absentChains_subset (p : Shape) (k : Nat) (D : Family) :
    absentChains p k D ⊆ range p.r :=
  sdiff_subset

theorem agree_off_rows (hc : c ∉ boundaryChains p k D) (hj : j ∉ boundaryRows p k D)
    (t w : Nat) (hw : w ∈ boundary p k D) :
    pathAssignment j c z w = prefixAssignment j t w := by
  rcases mem_union.mp (mem_vertices_of_mem_boundary hw) with chain | path
  · obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp chain
    have hx : x ≠ c := by
      intro e
      apply hc
      refine mem_image.mpr ⟨node 0 x y, mem_filter.mpr ⟨hw, by simp [node]⟩, ?_⟩
      rw [index_node, e]
    rw [low_pathAssignment.mpr (Or.inl hx)]
    simp [prefixAssignment, node]
  obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp path
  have hx : x ≠ j := by
    intro e
    apply hj
    refine mem_image.mpr ⟨node 1 x y, mem_filter.mpr ⟨hw, by simp [node]⟩, ?_⟩
    rw [index_node, e]
  apply Bool.eq_iff_iff.mpr
  rw [high_pathAssignment, prefixAssignment_high]
  simp [hx]

theorem progress_le_rows (seg : DownloadSet T a b X)
    (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) (hc : c < p.r) (hz : z < p.b)
    (outside : low c z ∉ X)
    (early : c ∉ boundaryChains p k (T.config u))
    (late : c ∉ boundaryChains p k (T.config v)) :
    progress T v ≤ progress T u +
      p.r * (boundaryRows p k (T.config u) ∪ boundaryRows p k (T.config v)).card := by
  classical
  let W := boundaryRows p k (T.config u) ∪ boundaryRows p k (T.config v)
  have sub : refutedPrefixes p k (T.config v) ⊆ refutedPrefixes p k (T.config u) ∪
      rectangle 1 W p.r := by
    intro w hw
    obtain ⟨path, fail⟩ := mem_filter.mp hw
    by_cases prior : w ∈ refutedPrefixes p k (T.config u)
    · exact mem_union_left _ prior
    have good : realized p k (T.config u) (prefixAssignment (index w) (offset w)) := by
      by_contra no
      exact prior (mem_filter.mpr ⟨path, no⟩)
    obtain ⟨j, hj, t, ht, rfl⟩ := mem_rectangle.mp path
    simp only [index_node, offset_node] at good fail
    apply mem_union_right
    by_cases row : j ∈ W
    · exact mem_rectangle.mpr ⟨j, row, t, ht, rfl⟩
    have f₁ : j ∉ boundaryRows p k (T.config u) := fun h => row (mem_union_left _ h)
    have f₂ : j ∉ boundaryRows p k (T.config v) := fun h => row (mem_union_right _ h)
    have ok := change_labels good (agree_off_rows (z := z) early f₁ t)
    have final := seg.preserves_of_le au uv vb _ ok (false_target (mem_range.mp hj) hc)
      (fun w h => pathAssignment_satisfies hc hz (seg.subset h) (fun e => outside (e ▸ h)))
    exact (fail (change_labels final
      (fun w hw => (agree_off_rows late f₂ t w hw).symm))).elim
  have e : (rectangle 1 W p.r).card = p.r * W.card := by
    rw [rect_card, Nat.mul_comm]
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [e] at le
  exact le

end B0147
