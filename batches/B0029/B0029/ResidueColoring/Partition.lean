module

public import B0029.ResidueColoring.Coloring
import Mathlib.Data.Finset.Prod

@[expose] public section

namespace B0029.ResidueColoring.Coloring
open Finset

variable {G : ExtraSchedule} {n d m q : ℕ} {X Y A B : Finset ℕ} (P : Coloring G n d m)

theorem assigned_of_inInterval (h : P.Assigned X A) (hit : InInterval (P.interval X A) Y) :
    P.Assigned Y A ∧ P.interval Y A = P.interval X A := by
  have within (i : ℕ) : InInterval (P.piece X A i) (colorClass P.color Y i) := by
    have l := colorClass_mono P.color hit.1 i
    have u := colorClass_mono P.color hit.2 i
    rw [(P.colorClass_interval h i).1] at l
    rw [(P.colorClass_interval h i).2] at u
    exact ⟨l, u⟩
  have on : A ⊆ Y.image P.color := by
    intro i hi
    exact colorClass_nonempty.mp (((P.valid h i).2.2 hi).mono (within i).1)
  have fixed (i) (hi : i ∈ P.fixed A) : colorClass P.color Y i = colorClass P.color X i := by
    have r := within i
    simp only [piece, ite_eq_left hi, InInterval] at r
    exact Subset.antisymm r.2 r.1
  have agree (x : ℕ) (hx : P.color x ∈ P.fixed A) : x ∈ X ↔ x ∈ Y := by
    have eq := fixed _ hx
    simpa [colorClass] using
      (show x ∈ colorClass P.color X (P.color x) ↔ x ∈ colorClass P.color Y (P.color x) by rw [eq])
  have same := P.determined A h.inside X Y h.lower on agree
  refine ⟨⟨hit.2.trans (filter_subset ..), on, ?_, same.1.mp h.isLowerEnd⟩, ?_⟩
  · intro i hi
    by_contra miss
    have off : i ∉ A := fun m => miss (subset_upperEndAt G A m)
    have skip : i ∉ P.fixed A := fun m => off (P.sub A h.inside m)
    have u := (within i).2
    simp only [piece, ite_eq_right skip, ite_eq_right off, ite_eq_right miss] at u
    exact not_nonempty_empty ((colorClass_nonempty.mpr hi).mono u)
  have rows : P.piece Y A = P.piece X A := by
    funext i
    by_cases hf : i ∈ P.fixed A
    · simp [piece, hf, fixed _ hf]
    by_cases ha : i ∈ A
    · have r := within i
      simp only [piece, ite_eq_right hf, ite_eq_left ha] at r ⊢
      exact (P.isIntervalFn i (h.inside ha)).constant _ (colorClass_mono P.color h.sub i)
        (colorClass_nonempty.mpr (h.lower ha)) _ r
    simp [piece, hf, ha]
  simp only [interval, rows]

theorem le_card_interval_fst (h : P.Assigned X A) : d ≤ (P.interval X A).1.card := by
  have hsel := (P.assigned_of_inInterval h (Y := (P.interval X A).1)
    ⟨Subset.rfl, (P.interval_contains h).1.trans (P.interval_contains h).2⟩).1.isLowerEnd
  rw [IsColorLowerEnd] at hsel
  exact hsel.1.trans (card_le_card (filter_subset ..))

private theorem interval_eq (h : P.Assigned X A) (other : P.Assigned Y B)
    (hit : InInterval (P.interval Y B) X) : P.interval Y B = P.interval X A := by
  obtain ⟨g, eq⟩ := P.assigned_of_inInterval other hit
  have ab := eq_of_mutual_upperEndAt h.inside g.inside h.isLowerEnd g.isLowerEnd
    (h.lower.trans g.upper) (g.lower.trans h.upper)
  exact eq.symm.trans (congrArg (P.interval X) ab.symm)

theorem hasPartition (large : ∀ X A, P.Assigned X A → q ≤ (P.interval X A).2.card) :
    HasPartition n d q := by
  classical
  let all := (range n).powerset ×ˢ (range n).powerset
  let family := all.filter (fun p => ∃ X A, P.Assigned X A ∧ p = P.interval X A)
  refine ⟨family, ?_, ?_⟩
  · intro p hp
    obtain ⟨X, A, h, rfl⟩ := (mem_filter.mp hp).2
    have cov := P.interval_contains h
    exact ⟨P.le_card_interval_fst h, cov.1.trans cov.2, filter_subset .., large _ _ h⟩
  intro X inside enough
  obtain ⟨A, u, v, w⟩ := exists_isColorLowerEnd (G := G) enough P.color
  have h : P.Assigned X A := ⟨inside, v, w, u⟩
  have cov := P.interval_contains h
  have mem : P.interval X A ∈ all := mem_product.mpr
    ⟨mem_powerset.mpr (cov.1.trans inside), mem_powerset.mpr (filter_subset ..)⟩
  refine ⟨P.interval X A, ⟨mem_filter.mpr ⟨mem, X, A, h, rfl⟩, cov⟩, ?_⟩
  rintro p ⟨hp, l, r⟩
  obtain ⟨Y, B, other, rfl⟩ := (mem_filter.mp hp).2
  exact P.interval_eq h other ⟨l, r⟩

end B0029.ResidueColoring.Coloring
