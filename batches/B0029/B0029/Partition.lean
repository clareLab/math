module

public import B0029.Cover
public import B0029.Statements.Main

@[expose] public section

namespace B0029
open Finset

def Reaches (n d q : ℕ) := ∃ P, Statements.Partitions n d q P

def top (n q : ℕ) (A : Face) := if A.card < q then roof n q A else A

def Kept (n d q : ℕ) (A : Face) : Prop :=
  d ≤ A.card ∧ ∀ B : Face, B.card < A.card → B ⊆ A → A ⊆ top n q B → ¬Kept n d q B
termination_by A.card

structure Rule (n d q : ℕ) : Prop where
  positive : 0 < d
  size : q ≤ n
  layers : ∀ a, d ≤ a → a < q →
    a * (q - a) ≤ n - q ∨ a = d + 1 ∧ n - d = (q - d) * (d + 1)

variable {A B X : Face} {n d q : ℕ}

theorem under (n q : ℕ) (A : Face) : A ⊆ top n q A := by
  unfold top
  split
  · exact floor_le ..
  exact Subset.rfl

theorem Kept.base (h : A.card = d) : Kept n d q A := by
  rw [Kept]
  refine ⟨h.ge, fun B small _ _ hb => ?_⟩
  rw [Kept] at hb
  omega

theorem Rule.ready (r : Rule n d q) (inside : A ⊆ range n)
    (ok : Kept n d q A) (small : A.card < q) : Ready n q A := by
  rw [Kept] at ok
  have pos := r.positive
  refine ⟨inside, by omega, small, ?_⟩
  rcases r.layers A.card ok.1 small with yes|⟨size, tight⟩
  · exact yes
  obtain ⟨B, hb, lo, hi⟩ := first_full pos (by omega : d < q) r.size tight
    (mem_powersetCard.mpr ⟨inside, size⟩)
  have len := (mem_powersetCard.mp hb).2
  exact (ok.2 B (by omega) lo (by rw [top, ite_eq_left (by omega)]; exact hi) (Kept.base len)).elim

theorem Rule.comparable (r : Rule n d q) (ha : Kept n d q A) (hb : Kept n d q B)
    (a : A ⊆ range n) (b : B ⊆ range n)
    (le : A.card ≤ B.card) (left : A ⊆ top n q B) (right : B ⊆ top n q A) : A = B := by
  have sub : A ⊆ B := by
    by_cases small : B.card < q
    · have h : A.card < q := le.trans_lt small
      rw [top, ite_eq_left small] at left
      rw [top, ite_eq_left h] at right
      exact ordered r.size (r.ready a ha h) (r.ready b hb small) le left right
    simpa only [top, ite_eq_right small] using left
  rcases le.lt_or_eq with lt|eq
  · rw [Kept] at hb
    exact (hb.2 A lt sub right ha).elim
  exact eq_of_subset_of_card_le sub eq.ge

theorem Rule.build (r : Rule n d q) : Reaches n d q := by
  classical
  let chosen := (range n).powerset.filter (Kept n d q)
  let pair := fun A => (A, top n q A)
  refine ⟨chosen.image pair, ?_, ?_⟩
  · intro p hp
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
    obtain ⟨hpow, ok⟩ := mem_filter.mp hA
    have inside := mem_powerset.mp hpow
    have first := ok
    rw [Kept] at first
    refine ⟨first.1, under .., ?_, ?_⟩
    · change top n q A ⊆ _
      unfold top
      split
      · exact roof_le q inside
      exact inside
    change q ≤ (top n q A).card
    unfold top
    split
    · rename_i h
      exact tall inside (r.ready inside ok h).pos h.le r.size
    omega
  intro X inside enough
  have covered : ∃ A : Face, Kept n d q A ∧ A ⊆ X ∧ X ⊆ top n q A := by
    by_cases h : Kept n d q X
    · exact ⟨X, h, Subset.rfl, under ..⟩
    rw [Kept] at h
    push Not at h
    obtain ⟨A, _, lo, hi, yes⟩ := h enough
    exact ⟨A, yes, lo, hi⟩
  obtain ⟨A, ok, lo, hi⟩ := covered
  have a := lo.trans inside
  refine ⟨pair A, ⟨mem_image_of_mem pair (mem_filter.mpr ⟨mem_powerset.mpr a, ok⟩), lo, hi⟩, ?_⟩
  rintro p ⟨hp, l, u⟩
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hp
  have b := mem_powerset.mp (mem_filter.mp hB).1
  have yes := (mem_filter.mp hB).2
  change B ⊆ X at l
  change X ⊆ top n q B at u
  apply congrArg pair
  rcases le_total B.card A.card with le|le
  · exact r.comparable yes ok b a le (l.trans hi) (lo.trans u)
  exact (r.comparable ok yes a b le (lo.trans u) (l.trans hi)).symm

end B0029
