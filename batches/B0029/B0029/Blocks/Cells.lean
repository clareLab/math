module

public import B0029.Blocks.Local

@[expose] public section

namespace B0029.Blocks
open Finset

def slice (c : ℕ → ℕ) (X : Face) (i : ℕ) := X.filter fun x => c x = i

structure Layout (G : Spacing) (n d m : ℕ) where
  colour : ℕ → ℕ
  labels : (range n).image colour ⊆ range G.period
  large : ∀ i ∈ range G.period, m ≤ (slice colour (range n) i).card
  fixed : Face → Face
  sub : ∀ A ⊆ range G.period, fixed A ⊆ A
  few : ∀ A ⊆ range G.period, (fixed A).card < d
  stable : ∀ A ⊆ range G.period, Stable G colour d A (fixed A)
  tile : ℕ → Face → Cell
  rule : ∀ i ∈ range G.period, Local (slice colour (range n) i) (tile i)

variable {G : Spacing} {n d m : ℕ} {X Y A : Face} {i : ℕ} {c : ℕ → ℕ}

theorem slice_mono (c : ℕ → ℕ) (h : X ⊆ Y) (i : ℕ) :
    slice c X i ⊆ slice c Y i := filter_subset_filter _ h

theorem hits : (slice c X i).Nonempty ↔ i ∈ X.image c := by
  exact ⟨fun ⟨x, h⟩ => mem_image.mpr ⟨x, mem_filter.mp h⟩,
    fun h => by obtain ⟨x, hx, e⟩ := mem_image.mp h; exact ⟨x, mem_filter.mpr ⟨hx, e⟩⟩⟩

theorem by_slices (c : ℕ → ℕ) :
    X ⊆ Y ↔ ∀ i, slice c X i ⊆ slice c Y i := by
  refine ⟨slice_mono c, fun h x hx => ?_⟩
  exact (mem_filter.mp (h (c x) (mem_filter.mpr ⟨hx, rfl⟩))).1

def join (n : ℕ) (c : ℕ → ℕ) (v : ℕ → Face) :=
  (range n).filter fun x => x ∈ v (c x)

theorem slice_join {v : ℕ → Face} (h : v i ⊆ slice c (range n) i) :
    slice c (join n c v) i = v i := by
  ext x
  simp only [slice, join, mem_filter]
  constructor
  · rintro ⟨⟨_, m⟩, rfl⟩; exact m
  intro m
  obtain ⟨hx, e⟩ := mem_filter.mp (h m)
  exact ⟨⟨hx, by rwa [e]⟩, e⟩

namespace Layout
variable (P : Layout G n d m)

structure Owns (X A : Face) : Prop where
  sub : X ⊆ range n
  bottom : A ⊆ X.image P.colour
  upper : X.image P.colour ⊆ high G A
  yes : Selected G P.colour d X A

theorem Owns.inside {P : Layout G n d m} (h : P.Owns X A) : A ⊆ range G.period :=
  h.bottom.trans ((image_subset_image h.sub).trans P.labels)

def row (X A : Face) (i : ℕ) : Cell :=
  if i ∈ P.fixed A then (slice P.colour X i, slice P.colour X i)
  else if i ∈ A then P.tile i (slice P.colour X i)
  else if i ∈ high G A then (∅, slice P.colour (range n) i) else (∅, ∅)

def cell (X A : Face) : Cell :=
  (join n P.colour fun i => (P.row X A i).1, join n P.colour fun i => (P.row X A i).2)

theorem valid (h : P.Owns X A) (i : ℕ) :
    Contains (P.row X A i) (slice P.colour X i) ∧
    (P.row X A i).2 ⊆ slice P.colour (range n) i ∧
    (i ∈ A → (P.row X A i).1.Nonempty) := by
  have inside := slice_mono P.colour h.sub i
  unfold row
  split
  · exact ⟨⟨Subset.rfl, Subset.rfl⟩, inside, fun m => hits.mpr (h.bottom m)⟩
  split
  · rename_i mem
    obtain ⟨a, b, c, _⟩ := (P.rule i (h.inside mem)).valid _ inside (hits.mpr (h.bottom mem))
    exact ⟨a, c, fun _ => b⟩
  rename_i off
  split
  · exact ⟨⟨empty_subset _, inside⟩, Subset.rfl, fun mem => (off mem).elim⟩
  rename_i outside
  have eq := not_nonempty_iff_eq_empty.mp (mt hits.mp (fun m => outside (h.upper m)))
  exact ⟨⟨empty_subset _, eq.subset⟩, empty_subset _, fun mem => (off mem).elim⟩

theorem slices (h : P.Owns X A) (i : ℕ) :
    slice P.colour (P.cell X A).1 i = (P.row X A i).1 ∧
    slice P.colour (P.cell X A).2 i = (P.row X A i).2 := by
  obtain ⟨⟨l, _⟩, u, _⟩ := P.valid h i
  exact ⟨slice_join (l.trans (slice_mono P.colour h.sub i)), slice_join u⟩

theorem covers (h : P.Owns X A) : Contains (P.cell X A) X := by
  constructor
  · apply (by_slices P.colour).mpr
    intro i
    rw [(P.slices h i).1]
    exact (P.valid h i).1.1
  apply (by_slices P.colour).mpr
  intro i
  rw [(P.slices h i).2]
  exact (P.valid h i).1.2

end Layout
end B0029.Blocks
