module

public import B0029.Blocks.Cells
import Mathlib.Data.Finset.Prod

@[expose] public section

namespace B0029.Blocks.Layout
open Finset

variable {G : Spacing} {n d m q : ℕ} {X Y A B : Face} (P : Layout G n d m)

theorem survives (h : P.Owns X A) (hit : Contains (P.cell X A) Y) :
    P.Owns Y A ∧ P.cell Y A = P.cell X A := by
  have within (i : ℕ) : Contains (P.row X A i) (slice P.colour Y i) := by
    have l := slice_mono P.colour hit.1 i
    have u := slice_mono P.colour hit.2 i
    rw [(P.slices h i).1] at l
    rw [(P.slices h i).2] at u
    exact ⟨l, u⟩
  have on : A ⊆ Y.image P.colour := by
    intro i hi
    exact hits.mp (((P.valid h i).2.2 hi).mono (within i).1)
  have fixed (i) (hi : i ∈ P.fixed A) : slice P.colour Y i = slice P.colour X i := by
    have r := within i
    simp only [row, ite_eq_left hi, Contains] at r
    exact Subset.antisymm r.2 r.1
  have agree (x : ℕ) (hx : P.colour x ∈ P.fixed A) : x ∈ X ↔ x ∈ Y := by
    have eq := fixed _ hx
    simpa [slice] using
      (show x ∈ slice P.colour X (P.colour x) ↔ x ∈ slice P.colour Y (P.colour x) by rw [eq])
  have same := P.stable A h.inside X Y h.bottom on agree
  refine ⟨⟨hit.2.trans (filter_subset ..), on, ?_, same.1.mp h.yes⟩, ?_⟩
  · intro i hi
    by_contra miss
    have off : i ∉ A := fun m => miss (under_high G A m)
    have skip : i ∉ P.fixed A := fun m => off (P.sub A h.inside m)
    have u := (within i).2
    simp only [row, ite_eq_right skip, ite_eq_right off, ite_eq_right miss] at u
    exact not_nonempty_empty ((hits.mpr hi).mono u)
  have rows : P.row Y A = P.row X A := by
    funext i
    by_cases hf : i ∈ P.fixed A
    · simp [row, hf, fixed _ hf]
    by_cases ha : i ∈ A
    · have r := within i
      simp only [row, ite_eq_right hf, ite_eq_left ha] at r ⊢
      exact (P.rule i (h.inside ha)).constant _ (slice_mono P.colour h.sub i)
        (hits.mpr (h.bottom ha)) _ r
    simp [row, hf, ha]
  simp only [cell, rows]

theorem floor (h : P.Owns X A) : d ≤ (P.cell X A).1.card := by
  have live := (P.survives h (Y := (P.cell X A).1)
    ⟨Subset.rfl, (P.covers h).1.trans (P.covers h).2⟩).1.yes
  rw [Selected] at live
  exact live.1.trans (card_le_card (filter_subset ..))

private theorem same_cell (h : P.Owns X A) (other : P.Owns Y B)
    (hit : Contains (P.cell Y B) X) : P.cell Y B = P.cell X A := by
  obtain ⟨g, eq⟩ := P.survives other hit
  have ab := comparable h.inside g.inside h.yes g.yes
    (h.bottom.trans g.upper) (g.bottom.trans h.upper)
  exact eq.symm.trans (congrArg (P.cell X) ab.symm)

theorem reaches (large : ∀ X A, P.Owns X A → q ≤ (P.cell X A).2.card) :
    Reaches n d q := by
  classical
  let all := (range n).powerset ×ˢ (range n).powerset
  let family := all.filter (fun p => ∃ X A, P.Owns X A ∧ p = P.cell X A)
  refine ⟨family, ?_, ?_⟩
  · intro p hp
    obtain ⟨X, A, h, rfl⟩ := (mem_filter.mp hp).2
    have cov := P.covers h
    exact ⟨P.floor h, cov.1.trans cov.2, filter_subset .., large _ _ h⟩
  intro X inside enough
  obtain ⟨A, u, v, w⟩ := exists_selected (G := G) enough P.colour
  have h : P.Owns X A := ⟨inside, v, w, u⟩
  have cov := P.covers h
  have mem : P.cell X A ∈ all := mem_product.mpr
    ⟨mem_powerset.mpr (cov.1.trans inside), mem_powerset.mpr (filter_subset ..)⟩
  refine ⟨P.cell X A, ⟨mem_filter.mpr ⟨mem, X, A, h, rfl⟩, cov⟩, ?_⟩
  rintro p ⟨hp, l, r⟩
  obtain ⟨Y, B, other, rfl⟩ := (mem_filter.mp hp).2
  exact P.same_cell h other ⟨l, r⟩

end B0029.Blocks.Layout
