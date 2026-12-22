module

public import B0030.Tournament

@[expose] public section

namespace B0030
open Finset Function

variable {I : Type}

structure EqualOnlyAt (L : ℕ) (p : Levels I) (i : I) : Prop where
  bound : ∀ j b, p j b < L
  same : p i false = p i true
  diff : ∀ j, j ≠ i → p j false ≠ p j true

def Embeds (p : Levels I) (s : Cells I) (q : Levels I) : Prop :=
  ∀ e ∈ s, ∃ b, p e.1 e.2 = q e.1 b

def Separating (L k : ℕ) (f : I → Levels I → Cells I) : Prop :=
  (∀ i p, EqualOnlyAt L p i → (f i p).card ≤ k) ∧
  ∀ i j p q, EqualOnlyAt L p i → EqualOnlyAt L q j →
    Embeds p (f i p) q → Embeds q (f j q) p → i = j ∧ p i false = q j false

variable [DecidableEq I]

theorem embeds_collapse {s : Cells I} {i j : I} (ne : i ≠ j) (p : Levels I) (a b : Bool)
    (side : ∀ e ∈ s, e.1 = j → e.2 = b) :
    Embeds (collapse p i a) s (collapse p j b) := by
  rintro ⟨l, c⟩ mem
  by_cases eq : l = i
  · subst l
    exact ⟨a, by simp [collapse, ne]⟩
  by_cases other : l = j
  · subst l
    have := side _ mem rfl
    exact ⟨b, by simp [collapse, eq, show c = b from this]⟩
  exact ⟨c, by simp [collapse, eq, other]⟩

theorem separating_bound [Fintype I] [Nonempty I] (k : ℕ) (f : I → Levels I → Cells I)
    (sep : Separating
      (towerBound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)) k f) :
    2 * (Fintype.card I / 2) + 1 ≤ k := by
  obtain ⟨p, small, same⟩ := collapse_agree (Cells I) (univ : Finset I) f
  rw [card_univ] at small
  set L := towerBound (Fintype.card I) (Fintype.card (Cells I)) (Fintype.card I)
  let t (i : I) := f i (collapse p i false)
  have fixed (i : I) (b : Bool) : f i (collapse p i b) = t i := by
    cases b
    · rfl
    exact (same i (mem_univ _)).2.symm
  have good (i : I) (b : Bool) : EqualOnlyAt L (collapse p i b) i := by
    refine ⟨fun j a => ?_, by simp [collapse], fun j ne => ?_⟩
    · by_cases eq : j = i
      · subst j; simpa [collapse] using small i b
      simpa [collapse, eq] using small j a
    simpa [collapse, ne] using (same j (mem_univ _)).1
  apply tournament_bound t k (fun i => sep.1 _ _ (good i false))
  · intro i
    by_contra! missing
    have inc (a b : Bool) :
        Embeds (collapse p i a) (f i (collapse p i a)) (collapse p i b) := by
      rw [fixed]
      rintro ⟨l, c⟩ h
      have ne : l ≠ i := by rintro rfl; exact missing c h
      exact ⟨c, by simp [collapse, ne]⟩
    have h := sep.2 i i _ _ (good i false) (good i true) (inc false true) (inc true false)
    exact (same i (mem_univ _)).1 (by simpa [collapse] using h.2)
  intro i j ne
  by_contra! neither
  obtain ⟨b, hb⟩ := one_side_of_not_covers neither.1
  obtain ⟨a, ha⟩ := one_side_of_not_covers neither.2
  exact ne (sep.2 i j _ _ (good i a) (good j b)
    (by rw [fixed]; exact embeds_collapse ne p a b hb)
    (by rw [fixed]; exact embeds_collapse ne.symm p b a ha)).1

end B0030
