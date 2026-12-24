module

public import B0089.DownloadSet

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads Finset

def prefixAssignment (j i : Nat) : Assignment := fun v =>
  if v.unpair.1 = 1 then decide (index v < j ∨ index v = j ∧ offset v < i)
  else true

def pathVertices (p : Shape) := rectangle 1 (range p.h) p.r

open scoped Classical
noncomputable def refutedPrefixes (p : Shape) (k : Nat) (D : Family) :=
  (pathVertices p).filter fun v => ¬realized p k D (prefixAssignment (index v) (offset v))

variable {p : Shape} {k s i j x y a b : Nat}
  {T : Statements.Refutation (problem p.graph k) k s Semantic}

noncomputable def progress (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (t : Nat) := (refutedPrefixes p k (T.config t)).card

@[simp] theorem prefixAssignment_high :
    prefixAssignment j i (high x y) = true ↔ x < j ∨ x = j ∧ y < i := by
  simp [prefixAssignment, high, node, index, offset]

theorem prefixAssignment_target (hj : j < p.h) (hi : i < p.r) :
    prefixAssignment j i p.graph.target = false := by
  apply Bool.eq_false_iff.mpr
  change ¬prefixAssignment j i (high (p.h-1) (p.r-1)) = true
  rw [prefixAssignment_high]
  omega

theorem prefixAssignment_satisfies (hi : i < p.r) {v : Nat} (hv : v ∈ p.vertices)
    (other : v ≠ high j i) :
    Sat idSubst (prefixAssignment j i) (axiomAt p.graph v) := by
  apply Batch.conditional_iff.mpr
  change (∀ u ∈ p.parents v, prefixAssignment j i u = true) → _
  rcases mem_union.mp hv with chain | path
  · obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp chain
    simp [prefixAssignment, node]
  obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp path
  intro hprev
  have neq : x ≠ j ∨ y ≠ i := by
    by_contra! h
    exact other (by rw [h.1, h.2])
  rw [Shape.parents_high] at hprev
  rw [prefixAssignment_high]
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · omega
    have pre := hprev (p.last (x-1)) (mem_insert_of_mem (by simp [Shape.prior, hx]))
    rw [Shape.last, prefixAssignment_high] at pre
    omega
  have pre := hprev (high x (y-1)) (mem_insert_of_mem (by simp [Shape.prior, hy]))
  rw [prefixAssignment_high] at pre
  omega

theorem progress_zero (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (hk : 0 < k) : progress T 0 = 0 := by
  have free := xor_free (k := k) (B := bits k) (J := names p)
    (fun _ _ => by simp [XorBlocks.bits, XorBlocks.row_card])
  have proj : projection ∅ (xorSubst (bits k)) (names p) = ∅ :=
    empty_projection hk (Nat.succ_pos k) (XorBlocks.apart k _)
      (fun _ _ => (XorBlocks.row_card ..).le) free
  have all (y : Assignment) : realized p k ∅ y :=
    (projection_spec y).mpr (by simp [proj])
  simp [progress, T.config_zero, refutedPrefixes, all]

theorem progress_last (T : Statements.Refutation (problem p.graph k) k s Semantic) :
    progress T T.last = p.h * p.r := by
  have no (y : Assignment) : ¬realized p k (T.config T.last) y := by
    rintro ⟨_, ok, _⟩
    obtain ⟨_, mem, _⟩ := ok _ T.refuted
    contradiction
  simp [progress, refutedPrefixes, no, pathVertices, rect_card]

theorem progress_le (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (ab : a ≤ b) (stop : b ≤ T.last) :
    progress T b ≤ progress T a + (T.downloads b - T.downloads a) := by
  obtain ⟨X, seg⟩ := exists_downloadSet T ab stop
  have sub : refutedPrefixes p k (T.config b) ⊆ refutedPrefixes p k (T.config a) ∪ X := by
    intro v hv
    obtain ⟨mem, fail⟩ := mem_filter.mp hv
    by_cases inX : v ∈ X
    · exact mem_union_right _ inX
    apply mem_union_left
    refine mem_filter.mpr ⟨mem, ?_⟩
    obtain ⟨j, hj, i, hi, rfl⟩ := mem_rectangle.mp mem
    simp only [index_node, offset_node] at fail ⊢
    intro old
    exact fail (seg.preserves_of_le le_rfl ab le_rfl _ old
      (prefixAssignment_target (mem_range.mp hj) hi)
      (fun v hv => prefixAssignment_satisfies hi (seg.subset hv)
        (fun e => inX (by rw [e] at hv; exact hv))))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl seg.card_le))

end B0089
