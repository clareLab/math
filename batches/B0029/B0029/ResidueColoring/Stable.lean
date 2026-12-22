module

public import B0029.ResidueColoring.Order
import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0029.ResidueColoring
open Finset

def colorPreimage (c : ℕ → ℕ) (X A : Finset ℕ) := X.filter fun x => c x ∈ A

def StrictlyBelow (G : ExtraSchedule) (B A : Finset ℕ) :=
  B.card < A.card ∧ B ⊆ A ∧ A ⊆ upperEndAt G B

def IsColorLowerEnd (G : ExtraSchedule) (c : ℕ → ℕ) (d : ℕ) (X A : Finset ℕ) : Prop :=
  d ≤ (colorPreimage c X A).card ∧ ∀ B : Finset ℕ, StrictlyBelow G B A → ¬ IsColorLowerEnd G c d X B
termination_by A.card
decreasing_by exact ‹StrictlyBelow G _ _›.1

variable {G : ExtraSchedule} {c : ℕ → ℕ} {d : ℕ} {A B X Y : Finset ℕ}

theorem card_le_card_colorPreimage (hit : A ⊆ X.image c) : A.card ≤ (colorPreimage c X A).card := by
  apply le_trans _ (card_image_le (s := colorPreimage c X A) (f := c))
  apply card_le_card
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hit hi)
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hi⟩, rfl⟩

theorem exists_isColorLowerEnd (big : d ≤ X.card) (c : ℕ → ℕ) :
    ∃ A, IsColorLowerEnd G c d X A ∧ A ⊆ X.image c ∧ X.image c ⊆ upperEndAt G A := by
  by_cases ok : IsColorLowerEnd G c d X (X.image c)
  · exact ⟨_, ok, Subset.rfl, subset_upperEndAt ..⟩
  have enough : d ≤ (colorPreimage c X (X.image c)).card := by
    rwa [colorPreimage, filter_true_of_mem (fun _ hx => mem_image_of_mem c hx)]
  rw [IsColorLowerEnd] at ok
  have := mt (And.intro enough) ok
  push Not at this
  obtain ⟨B, h, yes⟩ := this
  exact ⟨B, yes, h.2⟩

theorem eq_of_mutual_upperEndAt (a : A ⊆ range G.modulus) (b : B ⊆ range G.modulus)
    (ok : IsColorLowerEnd G c d X A) (yes : IsColorLowerEnd G c d X B)
    (left : A ⊆ upperEndAt G B) (right : B ⊆ upperEndAt G A) : A = B := by
  have dir (U V : Finset ℕ) (hu : U ⊆ range G.modulus) (hv : V ⊆ range G.modulus)
      (x : IsColorLowerEnd G c d X U) (y : IsColorLowerEnd G c d X V)
      (u : U ⊆ upperEndAt G V) (v : V ⊆ upperEndAt G U) (le : U.card ≤ V.card) : U = V := by
    have inc := subset_of_mutual_upperEndAt hu hv le u v
    rcases le.eq_or_lt with same|lt
    · exact eq_of_subset_of_card_le inc same.ge
    rw [IsColorLowerEnd] at y
    exact (y.2 U ⟨lt, inc, v⟩ x).elim
  rcases le_total A.card B.card with le|le
  · exact dir A B a b ok yes left right le
  exact (dir B A b a yes ok right left le).symm

def SameSelection (G : ExtraSchedule) (c : ℕ → ℕ) (d : ℕ) (X Y A : Finset ℕ) :=
  (IsColorLowerEnd G c d X A ↔ IsColorLowerEnd G c d Y A) ∧
  ∀ B, StrictlyBelow G B A → (IsColorLowerEnd G c d X B ↔ IsColorLowerEnd G c d Y B)

def DeterminedBy (G : ExtraSchedule) (c : ℕ → ℕ) (d : ℕ) (A H : Finset ℕ) :=
  ∀ X Y : Finset ℕ, A ⊆ X.image c → A ⊆ Y.image c →
    (∀ x, c x ∈ H → (x ∈ X ↔ x ∈ Y)) → SameSelection G c d X Y A

theorem exists_determinedBy (c : ℕ → ℕ) (pos : 0 < d) (sub : A ⊆ range G.modulus) :
    ∃ H ⊆ A, H.card < d ∧ DeterminedBy G c d A H := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let P := A.powerset.filter fun B => StrictlyBelow G B A
    have choose : ∃ H ⊆ A, H.card < d ∧
        ∀ X Y : Finset ℕ, A ⊆ X.image c → A ⊆ Y.image c →
          (∀ x, c x ∈ H → (x ∈ X ↔ x ∈ Y)) →
          ∀ B, StrictlyBelow G B A → (IsColorLowerEnd G c d X B ↔ IsColorLowerEnd G c d Y B) := by
      by_cases found : P.Nonempty
      · obtain ⟨B, member, largest⟩ := exists_max_image P Finset.card found
        obtain ⟨lt, inside, wide⟩ := (mem_filter.mp member).2
        obtain ⟨H, h, small, stable⟩ :=
          ih B ⟨inside, fun rev => lt.not_ge (card_le_card rev)⟩ (inside.trans sub)
        refine ⟨H, h.trans inside, small, fun X Y x y agree E prior => ?_⟩
        have out := stable X Y (inside.trans x) (inside.trans y) agree
        have le := largest E (mem_filter.mpr ⟨mem_powerset.mpr prior.2.1, prior⟩)
        have inc := subset_of_mutual_upperEndAt (prior.2.1.trans sub) (inside.trans sub) le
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
      rw [IsColorLowerEnd, IsColorLowerEnd,
        and_iff_right (large.trans (card_le_card_colorPreimage x)),
        and_iff_right (large.trans (card_le_card_colorPreimage y))]
      exact forall_congr' fun B => forall_congr' fun e => not_congr (all B e)
    refine ⟨A, Subset.rfl, by omega, fun X Y x y agree => ?_⟩
    have all := smaller X Y x y (fun i hi => agree i (h hi))
    have same : colorPreimage c X A = colorPreimage c Y A := by
      ext i
      simp only [colorPreimage, mem_filter]
      by_cases m : c i ∈ A <;> simp [m, show c i ∈ A → (i ∈ X ↔ i ∈ Y) from agree i]
    refine ⟨?_, all⟩
    rw [IsColorLowerEnd, IsColorLowerEnd, same]
    exact and_congr_right' (forall_congr' fun B => forall_congr' fun e => not_congr (all B e))

end B0029.ResidueColoring
