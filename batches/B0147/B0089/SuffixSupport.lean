module

public import B0089.Progress

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads Finset

def InSuffixSupport (p : Shape) (k : Nat) (D : Family) (start i : Nat) : Prop :=
  ∃ y, start ≤ y ∧ y < p.b ∧ low i y ∈ boundary p k D

def gapBound (p : Shape) (k s : Nat) := (2 * supportBound k (k+1) s) * p.r

variable {p : Shape} {k s a b u v j i z start t : Nat} {D : Family}
  {T : Statements.Refutation (problem p.graph k) k s Semantic} {X : Finset Nat}

theorem agree_on_boundary (absent : ¬InSuffixSupport p k D start i) (sz : start ≤ z)
    (hnotin : j ∉ (boundary p k D).image index) (w : Nat) (hw : w ∈ boundary p k D) :
    pathAssignment j i z w = prefixAssignment j t w := by
  have away : index w ≠ j := fun e => hnotin (mem_image.mpr ⟨w, hw, e⟩)
  rcases mem_union.mp (mem_vertices_of_mem_boundary hw) with chain | path
  · obtain ⟨x, _, y, hy, rfl⟩ := mem_rectangle.mp chain
    have either : x ≠ i ∨ y < z := by
      by_contra! h
      exact absent ⟨y, sz.trans h.2, hy, by rw [← h.1]; exact hw⟩
    rw [low_pathAssignment.mpr either]
    simp [prefixAssignment, node]
  obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp path
  rw [index_node] at away
  apply Bool.eq_iff_iff.mpr
  rw [high_pathAssignment, prefixAssignment_high]
  simp [away]

theorem progress_le_of_not_mem (seg : DownloadSet T a b X) (hk : 0 < k)
    (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) (hi : i < p.r) (sz : start ≤ z) (hz : z < p.b)
    (outside : low i z ∉ X)
    (early : ¬InSuffixSupport p k (T.config u) start i)
    (late : ¬InSuffixSupport p k (T.config v) start i) :
    progress T v ≤ progress T u + gapBound p k s := by
  classical
  let W := boundary p k (T.config u) ∪ boundary p k (T.config v)
  have size : (W.image index).card ≤ 2 * supportBound k (k+1) s := by
    rw [Nat.two_mul]
    exact card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add
      (boundary_card_le T hk (uv.trans (vb.trans seg.le_last)))
      (boundary_card_le T hk (vb.trans seg.le_last))))
  have sub : refutedPrefixes p k (T.config v) ⊆ refutedPrefixes p k (T.config u) ∪
      rectangle 1 (W.image index) p.r := by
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
    by_cases row : j ∈ W.image index
    · exact mem_rectangle.mpr ⟨j, row, t, ht, rfl⟩
    have f₁ : j ∉ (boundary p k (T.config u)).image index :=
      fun h => row (image_mono _ subset_union_left h)
    have f₂ : j ∉ (boundary p k (T.config v)).image index :=
      fun h => row (image_mono _ subset_union_right h)
    have ok := change_labels good (agree_on_boundary early sz f₁)
    have final := seg.preserves_of_le au uv vb _ ok (false_target (mem_range.mp hj) hi)
      (fun w h => pathAssignment_satisfies hi hz (seg.subset h) (fun e => outside (e ▸ h)))
    exact (fail (change_labels final
      (fun w hw => (agree_on_boundary late sz f₂ _ hw).symm))).elim
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [rect_card] at le
  exact le.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ size))

end B0089
