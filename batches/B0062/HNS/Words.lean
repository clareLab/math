module

public import HNS.LocalModel
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Bounds.Basic

/-!
# Words in a symmetric generating set

* `exists_words`: a choice of a word for every element, with one-letter words
  for the generators;
* `exists_finset_lists`: the words of length at most `R` form a finite set;
* `exists_distinct_words`: an infinite group has `M` words with distinct values.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G] {S : Finset G}

theorem exists_word_inv (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (u : List ↥S) :
    ∃ u' : List ↥S, wordValue u' = (wordValue u)⁻¹ := by
  induction u with
  | nil => exact ⟨[], by simp⟩
  | cons s u ih =>
      obtain ⟨u', hu'⟩ := ih
      refine ⟨u' ++ [⟨(s : G)⁻¹, hsymm s s.2⟩], ?_⟩
      simp only [wordValue_append, wordValue_cons, wordValue_nil, mul_one, mul_inv_rev, hu']

theorem exists_word (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (g : G) : ∃ u : List ↥S, wordValue u = g := by
  have hmem : g ∈ Subgroup.closure (S : Set G) := by
    rw [hgen]
    exact Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun g _ ↦ ∃ u : List ↥S, wordValue u = g)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx
    exact ⟨[⟨x, Finset.mem_coe.mp hx⟩], by simp⟩
  · exact ⟨[], by simp⟩
  · rintro x y _ _ ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u ++ u', by rw [wordValue_append, hu, hu']⟩
  · rintro x _ ⟨u, hu⟩
    obtain ⟨u', hu'⟩ := exists_word_inv hsymm u
    exact ⟨u', by rw [hu', hu]⟩

/-- A choice of words: every element is the value of its word, and the word of a
generator is that generator. -/
theorem exists_words (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ w : G → List ↥S, (∀ g, wordValue (w g) = g) ∧ ∀ s : ↥S, w (s : G) = [s] := by
  classical
  have hex := exists_word hsymm hgen
  refine ⟨fun g ↦ if hg : g ∈ S then [⟨g, hg⟩] else (hex g).choose, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ S
    · change wordValue (if hg : g ∈ S then [⟨g, hg⟩] else (hex g).choose) = g
      rw [dite_eq_left hg]
      simp
    · change wordValue (if hg : g ∈ S then [⟨g, hg⟩] else (hex g).choose) = g
      rw [dite_eq_right hg]
      exact (hex g).choose_spec
  · intro s
    change (if hg : (s : G) ∈ S then [⟨(s : G), hg⟩] else (hex (s : G)).choose) = [s]
    rw [dite_eq_left s.2]

/-- The words of length at most `R` form a finite set. -/
theorem exists_finset_lists (S : Finset G) (R : ℕ) :
    ∃ Ls : Finset (List ↥S), ∀ u : List ↥S, u ∈ Ls ↔ u.length ≤ R :=
  ⟨(List.finite_length_le ↥S R).toFinset, fun u ↦ by simp⟩

/-- An infinite group has `M` words with pairwise distinct values. -/
theorem exists_distinct_words [Infinite G] (w : G → List ↥S)
    (hw : ∀ g, wordValue (w g) = g) (M : ℕ) :
    ∃ F : Finset (List ↥S), F.card = M ∧
      ∀ u ∈ F, ∀ u' ∈ F, u ≠ u' → wordValue u ≠ wordValue u' := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G M
  have hinj : Function.Injective w := by
    intro g g' hEq
    rw [← hw g, ← hw g', hEq]
  refine ⟨s.image w, by rw [Finset.card_image_of_injective _ hinj, hs], ?_⟩
  intro u hu u' hu' hne hEq
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hu'
  rw [hw, hw] at hEq
  exact hne (by rw [hEq])

/-- A finite set of words has bounded length. -/
theorem exists_length_bound (F : Finset (List ↥S)) : ∃ R : ℕ, ∀ u ∈ F, u.length ≤ R :=
  ⟨F.sup List.length, fun _ hu ↦ Finset.le_sup (f := List.length) hu⟩

end HNS
