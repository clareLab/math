module

public import B0029.Blocks.Order
import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0029.Blocks
open Finset

def part (c : ℕ → ℕ) (X A : Face) := X.filter fun x => c x ∈ A

def Pred (G : Spacing) (B A : Face) :=
  B.card < A.card ∧ B ⊆ A ∧ A ⊆ high G B

def Selected (G : Spacing) (c : ℕ → ℕ) (d : ℕ) (X A : Face) : Prop :=
  d ≤ (part c X A).card ∧ ∀ B : Face, Pred G B A → ¬ Selected G c d X B
termination_by A.card
decreasing_by exact ‹Pred G _ _›.1

variable {G : Spacing} {c : ℕ → ℕ} {d : ℕ} {A B X Y : Face}

theorem part_size (hit : A ⊆ X.image c) : A.card ≤ (part c X A).card := by
  apply le_trans _ (card_image_le (s := part c X A) (f := c))
  apply card_le_card
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hit hi)
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hi⟩, rfl⟩

theorem exists_selected (big : d ≤ X.card) (c : ℕ → ℕ) :
    ∃ A, Selected G c d X A ∧ A ⊆ X.image c ∧ X.image c ⊆ high G A := by
  by_cases ok : Selected G c d X (X.image c)
  · exact ⟨_, ok, Subset.rfl, under_high ..⟩
  have enough : d ≤ (part c X (X.image c)).card := by
    rwa [part, filter_true_of_mem (fun _ hx => mem_image_of_mem c hx)]
  rw [Selected] at ok
  have := mt (And.intro enough) ok
  push Not at this
  obtain ⟨B, h, yes⟩ := this
  exact ⟨B, yes, h.2⟩

theorem comparable (a : A ⊆ range G.period) (b : B ⊆ range G.period)
    (ok : Selected G c d X A) (yes : Selected G c d X B)
    (left : A ⊆ high G B) (right : B ⊆ high G A) : A = B := by
  have dir (U V : Face) (hu : U ⊆ range G.period) (hv : V ⊆ range G.period)
      (x : Selected G c d X U) (y : Selected G c d X V)
      (u : U ⊆ high G V) (v : V ⊆ high G U) (le : U.card ≤ V.card) : U = V := by
    have inc := chain hu hv le u v
    rcases le.eq_or_lt with same|lt
    · exact eq_of_subset_of_card_le inc same.ge
    rw [Selected] at y
    exact (y.2 U ⟨lt, inc, v⟩ x).elim
  rcases le_total A.card B.card with le|le
  · exact dir A B a b ok yes left right le
  exact (dir B A b a yes ok right left le).symm

def Same (G : Spacing) (c : ℕ → ℕ) (d : ℕ) (X Y A : Face) :=
  (Selected G c d X A ↔ Selected G c d Y A) ∧
  ∀ B, Pred G B A → (Selected G c d X B ↔ Selected G c d Y B)

def Stable (G : Spacing) (c : ℕ → ℕ) (d : ℕ) (A H : Face) :=
  ∀ X Y : Face, A ⊆ X.image c → A ⊆ Y.image c →
    (∀ x, c x ∈ H → (x ∈ X ↔ x ∈ Y)) → Same G c d X Y A

theorem exists_stable (c : ℕ → ℕ) (pos : 0 < d) (sub : A ⊆ range G.period) :
    ∃ H ⊆ A, H.card < d ∧ Stable G c d A H := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let P := A.powerset.filter fun B => Pred G B A
    have choose : ∃ H ⊆ A, H.card < d ∧
        ∀ X Y : Face, A ⊆ X.image c → A ⊆ Y.image c →
          (∀ x, c x ∈ H → (x ∈ X ↔ x ∈ Y)) →
          ∀ B, Pred G B A → (Selected G c d X B ↔ Selected G c d Y B) := by
      by_cases found : P.Nonempty
      · obtain ⟨B, member, largest⟩ := exists_max_image P Finset.card found
        obtain ⟨lt, inside, wide⟩ := (mem_filter.mp member).2
        obtain ⟨H, h, small, stable⟩ :=
          ih B ⟨inside, fun rev => lt.not_ge (card_le_card rev)⟩ (inside.trans sub)
        refine ⟨H, h.trans inside, small, fun X Y x y agree E prior => ?_⟩
        have out := stable X Y (inside.trans x) (inside.trans y) agree
        have le := largest E (mem_filter.mpr ⟨mem_powerset.mpr prior.2.1, prior⟩)
        have inc := chain (prior.2.1.trans sub) (inside.trans sub) le
          (prior.2.1.trans wide) (inside.trans prior.2.2)
        rcases le.eq_or_lt with same|less
        · rw [eq_of_subset_of_card_le inc same.ge]; exact out.1
        exact out.2 E ⟨less, inc, inside.trans prior.2.2⟩
      refine ⟨∅, empty_subset _, by simpa, fun _ _ _ _ _ B prior => ?_⟩
      exact (found ⟨B, mem_filter.mpr ⟨mem_powerset.mpr prior.2.1, prior⟩⟩).elim
    obtain ⟨H, h, small, smaller⟩ := choose
    by_cases large : d ≤ A.card
    · refine ⟨H, h, small, fun X Y x y agree => ?_⟩
      have all := smaller X Y x y agree
      refine ⟨?_, all⟩
      rw [Selected, Selected, and_iff_right (large.trans (part_size x)),
        and_iff_right (large.trans (part_size y))]
      exact forall_congr' fun B => forall_congr' fun e => not_congr (all B e)
    refine ⟨A, Subset.rfl, by omega, fun X Y x y agree => ?_⟩
    have all := smaller X Y x y (fun i hi => agree i (h hi))
    have same : part c X A = part c Y A := by
      ext i
      simp only [part, mem_filter]
      by_cases m : c i ∈ A <;> simp [m, show c i ∈ A → (i ∈ X ↔ i ∈ Y) from agree i]
    refine ⟨?_, all⟩
    rw [Selected, Selected, same]
    exact and_congr_right' (forall_congr' fun B => forall_congr' fun e => not_congr (all B e))

end B0029.Blocks
