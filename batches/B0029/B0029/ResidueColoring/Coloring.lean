module

public import B0029.ResidueColoring.IntervalFn

@[expose] public section

namespace B0029.ResidueColoring
open Finset

def colorClass (c : ℕ → ℕ) (X : Finset ℕ) (i : ℕ) := X.filter fun x => c x = i

structure Coloring (G : ExtraSchedule) (n d m : ℕ) where
  color : ℕ → ℕ
  color_mem : (range n).image color ⊆ range G.modulus
  card_class : ∀ i ∈ range G.modulus, m ≤ (colorClass color (range n) i).card
  fixed : Finset ℕ → Finset ℕ
  sub : ∀ A ⊆ range G.modulus, fixed A ⊆ A
  card_fixed : ∀ A ⊆ range G.modulus, (fixed A).card < d
  determined : ∀ A ⊆ range G.modulus, DeterminedBy G color d A (fixed A)
  intervalFn : ℕ → Finset ℕ → Finset ℕ × Finset ℕ
  isIntervalFn : ∀ i ∈ range G.modulus, IsIntervalFn (colorClass color (range n) i) (intervalFn i)

variable {G : ExtraSchedule} {n d m : ℕ} {X Y A : Finset ℕ} {i : ℕ} {c : ℕ → ℕ}

theorem colorClass_mono (c : ℕ → ℕ) (h : X ⊆ Y) (i : ℕ) :
    colorClass c X i ⊆ colorClass c Y i := filter_subset_filter _ h

theorem colorClass_nonempty : (colorClass c X i).Nonempty ↔ i ∈ X.image c := by
  exact ⟨fun ⟨x, h⟩ => mem_image.mpr ⟨x, mem_filter.mp h⟩,
    fun h => by obtain ⟨x, hx, e⟩ := mem_image.mp h; exact ⟨x, mem_filter.mpr ⟨hx, e⟩⟩⟩

theorem subset_iff_colorClass (c : ℕ → ℕ) :
    X ⊆ Y ↔ ∀ i, colorClass c X i ⊆ colorClass c Y i := by
  refine ⟨colorClass_mono c, fun h x hx => ?_⟩
  exact (mem_filter.mp (h (c x) (mem_filter.mpr ⟨hx, rfl⟩))).1

def combine (n : ℕ) (c : ℕ → ℕ) (v : ℕ → Finset ℕ) :=
  (range n).filter fun x => x ∈ v (c x)

theorem colorClass_combine {v : ℕ → Finset ℕ} (h : v i ⊆ colorClass c (range n) i) :
    colorClass c (combine n c v) i = v i := by
  ext x
  simp only [colorClass, combine, mem_filter]
  constructor
  · rintro ⟨⟨_, m⟩, rfl⟩; exact m
  intro m
  obtain ⟨hx, e⟩ := mem_filter.mp (h m)
  exact ⟨⟨hx, by rwa [e]⟩, e⟩

namespace Coloring
variable (P : Coloring G n d m)

structure Assigned (X A : Finset ℕ) : Prop where
  sub : X ⊆ range n
  lower : A ⊆ X.image P.color
  upper : X.image P.color ⊆ upperEndAt G A
  isLowerEnd : IsColorLowerEnd G P.color d X A

theorem Assigned.inside {P : Coloring G n d m} (h : P.Assigned X A) : A ⊆ range G.modulus :=
  h.lower.trans ((image_subset_image h.sub).trans P.color_mem)

def piece (X A : Finset ℕ) (i : ℕ) : Finset ℕ × Finset ℕ :=
  if i ∈ P.fixed A then (colorClass P.color X i, colorClass P.color X i)
  else if i ∈ A then P.intervalFn i (colorClass P.color X i)
  else if i ∈ upperEndAt G A then (∅, colorClass P.color (range n) i) else (∅, ∅)

def interval (X A : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (combine n P.color fun i => (P.piece X A i).1, combine n P.color fun i => (P.piece X A i).2)

theorem valid (h : P.Assigned X A) (i : ℕ) :
    InInterval (P.piece X A i) (colorClass P.color X i) ∧
    (P.piece X A i).2 ⊆ colorClass P.color (range n) i ∧
    (i ∈ A → (P.piece X A i).1.Nonempty) := by
  have inside := colorClass_mono P.color h.sub i
  unfold piece
  split
  · exact ⟨⟨Subset.rfl, Subset.rfl⟩, inside, fun m => colorClass_nonempty.mpr (h.lower m)⟩
  split
  · rename_i mem
    obtain ⟨a, b, c, _⟩ := (P.isIntervalFn i (h.inside mem)).valid _ inside
      (colorClass_nonempty.mpr (h.lower mem))
    exact ⟨a, c, fun _ => b⟩
  rename_i off
  split
  · exact ⟨⟨empty_subset _, inside⟩, Subset.rfl, fun mem => (off mem).elim⟩
  rename_i outside
  have eq := not_nonempty_iff_eq_empty.mp (mt colorClass_nonempty.mp (fun m => outside (h.upper m)))
  exact ⟨⟨empty_subset _, eq.subset⟩, empty_subset _, fun mem => (off mem).elim⟩

theorem colorClass_interval (h : P.Assigned X A) (i : ℕ) :
    colorClass P.color (P.interval X A).1 i = (P.piece X A i).1 ∧
    colorClass P.color (P.interval X A).2 i = (P.piece X A i).2 := by
  obtain ⟨⟨l, _⟩, u, _⟩ := P.valid h i
  exact ⟨colorClass_combine (l.trans (colorClass_mono P.color h.sub i)), colorClass_combine u⟩

theorem interval_contains (h : P.Assigned X A) : InInterval (P.interval X A) X := by
  constructor
  · apply (subset_iff_colorClass P.color).mpr
    intro i
    rw [(P.colorClass_interval h i).1]
    exact (P.valid h i).1.1
  apply (subset_iff_colorClass P.color).mpr
  intro i
  rw [(P.colorClass_interval h i).2]
  exact (P.valid h i).1.2

end Coloring
end B0029.ResidueColoring
