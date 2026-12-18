module

public import B0010.Procedure
public import B0010.Statements.Main
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace B0010

open B0010.Statements

variable {n : ℕ}

noncomputable def sectionSet (S : Family n) : Finset (Σ U : Finset (Fin n), Partial U) := by
  classical
  exact Finset.univ.filter fun p => S p.1 p.2

theorem mem_sectionSet {S : Family n} {p : Σ U : Finset (Fin n), Partial U} :
    p ∈ sectionSet S ↔ S p.1 p.2 := by
  unfold sectionSet
  simp

theorem sectionSet_mono {S T : Family n} (h : Subfamily S T) : sectionSet S ⊆ sectionSet T := by
  intro p hp
  exact mem_sectionSet.2 (h p.1 p.2 (mem_sectionSet.1 hp))

theorem exists_stable (F : CNF n) (k : ℕ) : ∃ r, Subfamily (rounds F k r) (rounds F k (r + 1)) := by
  by_contra hne
  have key : ∀ r, (sectionSet (rounds F k r)).card + r ≤ (sectionSet (rounds F k 0)).card := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hsub : sectionSet (rounds F k (r + 1)) ⊆ sectionSet (rounds F k r) :=
        sectionSet_mono (rounds_antitone F k r)
      have hne' : sectionSet (rounds F k (r + 1)) ≠ sectionSet (rounds F k r) := by
        intro e
        apply hne
        refine ⟨r, fun U s hs => ?_⟩
        have hm : (⟨U, s⟩ : Σ U : Finset (Fin n), Partial U) ∈
            sectionSet (rounds F k (r + 1)) := by
          rw [e]
          exact mem_sectionSet.2 hs
        exact mem_sectionSet.1 hm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne'⟩)
      omega
  have h := key ((sectionSet (rounds F k 0)).card + 1)
  omega

theorem rejects_of_not_consistent {F : CNF n} {k : ℕ} (h : ¬ CohomologicallyConsistent F k) :
    ∃ r, RejectsWithin F k r := by
  obtain ⟨r, hr⟩ := exists_stable F k
  refine ⟨r, fun U s hs => h ?_⟩
  refine ⟨rounds F k r, rounds_sub_localHom F k r, ⟨U, s, hs⟩,
    rounds_consistent F k r, ?_⟩
  intro V t ht
  have h1 := hr V t ht
  rw [rounds_succ] at h1
  obtain ⟨-, h2⟩ := closure_sub k _ V t h1
  exact h2

theorem not_consistent_of_rejects {F : CNF n} {k r : ℕ} (h : RejectsWithin F k r) :
    ¬ CohomologicallyConsistent F k := by
  rintro ⟨S, hS, ⟨U, s, hs⟩, hc, he⟩
  exact h U s (sub_rounds hS hc he r U s hs)

theorem synchronousRoundsAgree : SynchronousRoundsAgree := by
  intro m F k
  constructor
  · rintro ⟨r, hr⟩
    exact not_consistent_of_rejects hr
  · exact rejects_of_not_consistent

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
    Subfamily (pointFamily k a) (localHom F k) := by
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

theorem consistent_of_satisfies {F : CNF n} {a : Fin n → Bool} (ha : Satisfies a F) (k : ℕ) :
    CohomologicallyConsistent F k := by
  refine ⟨pointFamily k a, pointFamily_sub ha k, ?_,
    pointFamily_consistent k a, pointFamily_extendable k a⟩
  refine ⟨∅, point a ∅, ?_, rfl⟩
  simp

theorem sound {F : CNF n} {a : Fin n → Bool} (ha : Satisfies a F) (k r : ℕ) :
    ¬ RejectsWithin F k r := by
  intro h
  exact not_consistent_of_rejects h (consistent_of_satisfies ha k)

theorem unsatisfiable_of_rejectsWithin {F : CNF n} {k r : ℕ} (h : RejectsWithin F k r) :
    Unsatisfiable F :=
  fun _ ha => sound ha k r h

end B0010
