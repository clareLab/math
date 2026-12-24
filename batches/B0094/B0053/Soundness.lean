module

public import B0053.Rounds
public import B0053.Systems

@[expose] public section

namespace B0053

variable {n : ℕ}

def point (a : Fin n → Bool) (U : Finset (Fin n)) : Partial U :=
  fun x => a x.1

theorem restrict_point (a : Fin n → Bool) {U W : Finset (Fin n)} (h : U ⊆ W) :
    restrict h (point a W) = point a U := rfl

def pointFamily (k : ℕ) (a : Fin n → Bool) : Family n :=
  fun U s => U.card ≤ k ∧ s = point a U

def pointSystem (k : ℕ) (a : Fin n → Bool) : System n :=
  fun U s => if U.card ≤ k ∧ s = point a U then 1 else 0

theorem pointSystem_compatible (k : ℕ) (a : Fin n → Bool) :
    Compatible k (pointSystem k a) := by
  intro U W h hW
  funext u
  have hU : U.card ≤ k := (Finset.card_le_card h).trans hW
  unfold marginal pointSystem
  simp only [hW, hU, true_and]
  rw [Finset.sum_eq_single (point a W) (fun b _ hb => by simp [hb])
    (fun h' => absurd (Finset.mem_univ _) h')]
  rw [restrict_point]
  by_cases hu : u = point a U
  · subst hu
    simp
  · simp [hu, Ne.symm hu]

theorem pointSystem_supported (k : ℕ) (a : Fin n → Bool) :
    Supported (pointFamily k a) (pointSystem k a) := by
  intro U s hs
  unfold pointSystem at hs
  by_cases h : U.card ≤ k ∧ s = point a U
  · exact h
  · rw [ite_eq_right h] at hs
    exact absurd rfl hs

theorem pointFamily_consistent (k : ℕ) (a : Fin n → Bool) :
    Consistent k (pointFamily k a) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨hW, hs⟩
    subst hs
    exact ⟨(Finset.card_le_card h).trans hW, restrict_point a h⟩
  · rintro U s ⟨-, hs⟩ hU x
    subst hs
    refine ⟨point a (insert x U), ⟨?_, rfl⟩, rfl⟩
    exact (Finset.card_insert_le x U).trans (by omega)

theorem pointFamily_sub {F : CNF n} {a : Fin n → Bool} (ha : Satisfies a F) (k : ℕ) :
    Subfamily (pointFamily k a) (partialSolutions F k) := by
  rintro U s ⟨hU, hs⟩
  subst hs
  refine ⟨hU, ?_⟩
  intro c hc hcU
  obtain ⟨l, hl, hal⟩ := ha c hc
  exact ⟨l, hl, hal⟩

theorem pointFamily_extendable (k : ℕ) (a : Fin n → Bool) (U : Finset (Fin n))
    (s : Partial U) (hs : pointFamily k a U s) : IntegerExtendable k (pointFamily k a) U s := by
  obtain ⟨hU, hs⟩ := hs
  subst hs
  refine integerExtendable_of_inclusions (pointSystem k a) (pointSystem_supported k a) ?_
    (pointSystem_compatible k a)
  intro t
  simp [pointSystem, hU]

theorem not_vanishes_of_satisfies {F : CNF n} {a : Fin n → Bool} (ha : Satisfies a F) (k r : ℕ) :
    ¬ Vanishes (rounds F k r) := fun h =>
  h ∅ (point a ∅) (sub_rounds (pointFamily_sub ha k) (pointFamily_consistent k a)
    (pointFamily_extendable k a) r ∅ (point a ∅) ⟨by simp, rfl⟩)

theorem unsatisfiable_of_vanishes {F : CNF n} {k r : ℕ} (h : Vanishes (rounds F k r)) :
    Unsatisfiable F :=
  fun _ ha => not_vanishes_of_satisfies ha k r h

end B0053
