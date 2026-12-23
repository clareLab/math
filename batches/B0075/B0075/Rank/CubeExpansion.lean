module

public import B0075.Rank.Difference
public import B0075.Cube.Degree
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0075

open Finset Function

theorem choose_sum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ι → ℤ) (m : ℕ) :
    Ring.choose (∑ a ∈ s, n a) m = ∑ l ∈ s.piAntidiag m, ∏ a ∈ s, Ring.choose (n a) (l a) := by
  induction s using Finset.cons_induction generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m => simp [Ring.choose_zero_succ]
  | cons a s ha ih =>
    rw [sum_cons, Ring.add_choose_eq _ (Commute.all _ _), piAntidiag_cons, sum_disjiUnion]
    refine sum_congr rfl fun ij _ => ?_
    rw [ih, mul_sum, sum_map]
    refine sum_congr rfl fun f hf => ?_
    have hfa : f a = 0 := by
      by_contra hne
      exact ha ((mem_piAntidiag.1 hf).2 a hne)
    rw [prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, ↓reduceIte, hfa, zero_add]
    congr 1
    refine prod_congr rfl fun b hb => ?_
    have hba : b ≠ a := fun hba => ha (hba ▸ hb)
    simp [hba]

variable {V : Type*} [AddCommGroup V] {L D : ℕ}

def multiIndices (L D : ℕ) (m : Fin L → ℕ) : Finset (Fin L → Finset (Fin D) → ℕ) :=
  Fintype.piFinset fun i => (univ : Finset (Finset (Fin D))).piAntidiag (m i)

def supportUnion (l : Fin L → Finset (Fin D) → ℕ) : Finset (Fin D) :=
  univ.filter fun j => ∃ i A, j ∈ A ∧ l i A ≠ 0

def binomialProduct (R : Fin L → V → ℤ) (h : Fin D → V) (x : V)
    (l : Fin L → Finset (Fin D) → ℕ) : ℤ :=
  ∏ i, ∏ A, Ring.choose (mixedDiff (R i) h A x) (l i A)

theorem mem_multiIndices {m : Fin L → ℕ} {l : Fin L → Finset (Fin D) → ℕ} :
    l ∈ multiIndices L D m ↔ ∀ i, ∑ A, l i A = m i := by
  simp [multiIndices, mem_piAntidiag]

theorem subset_of_mem_supportUnion {l : Fin L → Finset (Fin D) → ℕ} {S : Finset (Fin D)}
    (hl : supportUnion l ⊆ S) {i : Fin L} {A : Finset (Fin D)} (hA : l i A ≠ 0) : A ⊆ S :=
  fun j hj => hl (mem_filter.2 ⟨mem_univ j, i, A, hj, hA⟩)

theorem prod_choose_add_sum (R : Fin L → V → ℤ) (m : Fin L → ℕ) (h : Fin D → V) (x : V)
    (S : Finset (Fin D)) :
    ∏ i, Ring.choose (R i (x + ∑ j ∈ S, h j)) (m i) =
      ∑ l ∈ (multiIndices L D m).filter (fun l => supportUnion l ⊆ S),
        binomialProduct R h x l := by
  have h1 : ∀ i, Ring.choose (R i (x + ∑ j ∈ S, h j)) (m i) =
      ∑ f ∈ S.powerset.piAntidiag (m i), ∏ A, Ring.choose (mixedDiff (R i) h A x) (f A) := by
    intro i
    rw [add_sum_eq_sum_mixedDiff (R i) h S x, choose_sum_eq]
    refine sum_congr rfl fun f hf => ?_
    refine prod_subset (subset_univ _) fun A _ hA => ?_
    have : f A = 0 := by
      by_contra hne
      exact hA ((mem_piAntidiag.1 hf).2 A hne)
    rw [this, Ring.choose_zero_right]
  simp only [h1]
  rw [prod_univ_sum]
  refine sum_congr ?_ fun l _ => rfl
  ext l
  simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_filter, mem_multiIndices, mem_powerset]
  constructor
  · intro hl
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · rw [← (hl i).1]
      exact (sum_subset (subset_univ _) fun A _ hA => by
        by_contra hne
        exact hA (mem_powerset.2 ((hl i).2 A hne))).symm
    · obtain ⟨-, i, A, hjA, hA⟩ := mem_filter.1 hj
      exact (hl i).2 A hA hjA
  · rintro ⟨hl, hS⟩
    intro i
    have hsub : ∀ A, l i A ≠ 0 → A ⊆ S := fun A hA => subset_of_mem_supportUnion hS hA
    refine ⟨?_, hsub⟩
    rw [← hl i]
    exact sum_subset (subset_univ _) fun A _ hA => by
      by_contra hne
      exact hA (mem_powerset.2 (hsub A hne))

theorem cubeDiff_prod_choose (R : Fin L → V → ℤ) (m : Fin L → ℕ) (h : Fin D → V) (x : V) :
    cubeDiff (fun y => ∏ i, Ring.choose (R i y) (m i)) h x =
      ∑ l ∈ (multiIndices L D m).filter (fun l => supportUnion l = univ),
        binomialProduct R h x l := by
  have key : ∀ S : Finset (Fin D),
      ((-1 : ℤ) ^ (D - S.card)) • ∏ i, Ring.choose (R i (x + ∑ j ∈ S, h j)) (m i) =
        ∑ l ∈ multiIndices L D m, if supportUnion l ⊆ S then
          (-1 : ℤ) ^ (D - S.card) * binomialProduct R h x l else 0 := by
    intro S
    rw [prod_choose_add_sum, smul_eq_mul, mul_sum, sum_filter]
  rw [cubeDiff_eq_sum, sum_congr rfl fun S _ => key S, sum_comm, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  have hS : ∑ S : Finset (Fin D), (if supportUnion l ⊆ S then
      (-1 : ℤ) ^ (D - S.card) * binomialProduct R h x l else 0) =
      (∑ S ∈ (univ : Finset (Fin D)).powerset.filter (supportUnion l ⊆ ·),
        ((-1 : ℤ) ^ ((univ : Finset (Fin D)).card - S.card))) * binomialProduct R h x l := by
    rw [powerset_univ, card_univ, Fintype.card_fin, sum_mul, sum_filter]
  rw [hS, sum_filter_subset_neg_one_pow' (subset_univ _)]
  split_ifs <;> simp

end B0075
