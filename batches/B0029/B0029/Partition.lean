module

public import B0029.Cover
public import B0029.Statements.Main

@[expose] public section

namespace B0029
open Finset

def HasPartition (n d q : ℕ) := ∃ P, Statements.Partitions n d q P

def upperOf (n q : ℕ) (A : Finset ℕ) := if A.card < q then upperEnd n q A else A

def IsLowerEnd (n d q : ℕ) (A : Finset ℕ) : Prop :=
  d ≤ A.card ∧ ∀ B : Finset ℕ, B.card < A.card → B ⊆ A → A ⊆ upperOf n q B → ¬IsLowerEnd n d q B
termination_by A.card

structure CardCondition (n d q : ℕ) : Prop where
  positive : 0 < d
  size : q ≤ n
  layers : ∀ a, d ≤ a → a < q →
    a * (q - a) ≤ n - q ∨ a = d + 1 ∧ n - d = (q - d) * (d + 1)

variable {A B X : Finset ℕ} {n d q : ℕ}

theorem subset_upperOf (n q : ℕ) (A : Finset ℕ) : A ⊆ upperOf n q A := by
  unfold upperOf
  split
  · exact subset_upperEnd ..
  exact Subset.rfl

theorem IsLowerEnd.of_card_eq (h : A.card = d) : IsLowerEnd n d q A := by
  rw [IsLowerEnd]
  refine ⟨h.ge, fun B small _ _ hb => ?_⟩
  rw [IsLowerEnd] at hb
  omega

theorem CardCondition.admissible (r : CardCondition n d q) (inside : A ⊆ range n)
    (ok : IsLowerEnd n d q A) (small : A.card < q) : Admissible n q A := by
  rw [IsLowerEnd] at ok
  have pos := r.positive
  refine ⟨inside, by omega, small, ?_⟩
  rcases r.layers A.card ok.1 small with yes|⟨size, tight⟩
  · exact yes
  obtain ⟨B, hb, lo, hi⟩ := exists_lower_of_tight pos (by omega : d < q) r.size tight
    (mem_powersetCard.mpr ⟨inside, size⟩)
  have len := (mem_powersetCard.mp hb).2
  exact (ok.2 B (by omega) lo (by rw [upperOf, ite_eq_left (by omega)]; exact hi)
    (IsLowerEnd.of_card_eq len)).elim

theorem CardCondition.eq_of_mutual (r : CardCondition n d q) (ha : IsLowerEnd n d q A)
    (hb : IsLowerEnd n d q B)
    (a : A ⊆ range n) (b : B ⊆ range n)
    (le : A.card ≤ B.card) (left : A ⊆ upperOf n q B) (right : B ⊆ upperOf n q A) : A = B := by
  have sub : A ⊆ B := by
    by_cases small : B.card < q
    · have h : A.card < q := le.trans_lt small
      rw [upperOf, ite_eq_left small] at left
      rw [upperOf, ite_eq_left h] at right
      exact subset_of_mutual r.size (r.admissible a ha h) (r.admissible b hb small) le left right
    simpa only [upperOf, ite_eq_right small] using left
  rcases le.lt_or_eq with lt|eq
  · rw [IsLowerEnd] at hb
    exact (hb.2 A lt sub right ha).elim
  exact eq_of_subset_of_card_le sub eq.ge

theorem CardCondition.hasPartition (r : CardCondition n d q) : HasPartition n d q := by
  classical
  let chosen := (range n).powerset.filter (IsLowerEnd n d q)
  let pair := fun A => (A, upperOf n q A)
  refine ⟨chosen.image pair, ?_, ?_⟩
  · intro p hp
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
    obtain ⟨hpow, ok⟩ := mem_filter.mp hA
    have inside := mem_powerset.mp hpow
    have first := ok
    rw [IsLowerEnd] at first
    refine ⟨first.1, subset_upperOf .., ?_, ?_⟩
    · change upperOf n q A ⊆ _
      unfold upperOf
      split
      · exact upperEnd_subset_range q inside
      exact inside
    change q ≤ (upperOf n q A).card
    unfold upperOf
    split
    · rename_i h
      exact le_card_upperEnd inside (r.admissible inside ok h).pos h.le r.size
    omega
  intro X inside enough
  have covered : ∃ A : Finset ℕ, IsLowerEnd n d q A ∧ A ⊆ X ∧ X ⊆ upperOf n q A := by
    by_cases h : IsLowerEnd n d q X
    · exact ⟨X, h, Subset.rfl, subset_upperOf ..⟩
    rw [IsLowerEnd] at h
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
  change X ⊆ upperOf n q B at u
  apply congrArg pair
  rcases le_total B.card A.card with le|le
  · exact r.eq_of_mutual yes ok b a le (l.trans hi) (lo.trans u)
  exact (r.eq_of_mutual ok yes a b le (lo.trans u) (l.trans hi)).symm

end B0029
