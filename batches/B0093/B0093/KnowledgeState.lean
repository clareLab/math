module

public import B0093.DecisionTrees

@[expose] public section

namespace B0093

open Finset

structure KnowledgeState (K : Type) where
  untouched : Finset K
  ones : Finset K
  known : Option Bool

namespace KnowledgeState

variable {K : Type} [DecidableEq K]

def initial [Fintype K] : KnowledgeState K := ⟨univ, ∅, none⟩

def advance (s : KnowledgeState K) (u : Update K) (β : Bool) : KnowledgeState K :=
  ⟨s.untouched.erase u.1, applyUpdate s.ones u,
    if u.1 ∈ s.untouched ∧ β = true then none else s.known⟩

def recordAnswer (s : KnowledgeState K) (ρ : Bool) : KnowledgeState K :=
  if s.ones = ∅ then ⟨s.untouched, s.ones, some ρ⟩ else s

def update (s : KnowledgeState K) (e : TranscriptEntry K) : KnowledgeState K :=
  (s.advance e.1 e.2.1).recordAnswer e.2.2

def ofTranscript (s : KnowledgeState K) (τ : List (TranscriptEntry K)) : KnowledgeState K :=
  τ.foldl update s

def Consistent (s : KnowledgeState K) (F : Finset K) : Prop :=
  s.ones = F \ s.untouched ∧ ∀ b, s.known = some b → b = decide (F ∩ s.untouched = ∅)

theorem consistent_initial [Fintype K] (F : Finset K) : Consistent (initial (K := K)) F := by
  refine ⟨(sdiff_eq_empty_iff_subset.mpr (subset_univ F)).symm, ?_⟩
  simp [initial]

theorem untouched_advance (s : KnowledgeState K) (u : Update K) (β : Bool) :
    (s.advance u β).untouched = s.untouched.erase u.1 := rfl

theorem ones_advance (s : KnowledgeState K) (u : Update K) (β : Bool) :
    (s.advance u β).ones = applyUpdate s.ones u := rfl

theorem known_advance (s : KnowledgeState K) (u : Update K) (β : Bool) :
    (s.advance u β).known =
      if u.1 ∈ s.untouched ∧ β = true then none else s.known := rfl

theorem untouched_recordAnswer (s : KnowledgeState K) (ρ : Bool) :
    (s.recordAnswer ρ).untouched = s.untouched := by
  unfold recordAnswer
  split_ifs <;> rfl

theorem ones_recordAnswer (s : KnowledgeState K) (ρ : Bool) : (s.recordAnswer ρ).ones = s.ones := by
  unfold recordAnswer
  split_ifs <;> rfl

theorem known_recordAnswer (s : KnowledgeState K) (ρ : Bool) :
    (s.recordAnswer ρ).known = if s.ones = ∅ then some ρ else s.known := by
  unfold recordAnswer
  split_ifs <;> rfl

theorem applyUpdate_sdiff (F R : Finset K) (u : Update K) :
    applyUpdate (F \ R) u = applyUpdate F u \ R.erase u.1 := by
  obtain ⟨i, b⟩ := u
  ext x
  by_cases hx : x = i
  · subst hx
    cases b <;> simp [applyUpdate]
  · cases b <;> simp [applyUpdate, hx]

theorem applyUpdate_inter_erase (F R : Finset K) (u : Update K) (h : ¬(u.1 ∈ R ∧ u.1 ∈ F)) :
    applyUpdate F u ∩ R.erase u.1 = F ∩ R := by
  obtain ⟨i, b⟩ := u
  ext x
  by_cases hx : x = i
  · subst hx
    simp only [not_and] at h
    cases b <;> simp [applyUpdate] <;> tauto
  · cases b <;> simp [applyUpdate, hx]

theorem consistent_advance {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (u : Update K) :
    Consistent (s.advance u (decide (u.1 ∈ F))) (applyUpdate F u) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [ones_advance, untouched_advance, h1, applyUpdate_sdiff]
  · intro b hb
    rw [known_advance] at hb
    split_ifs at hb with hc
    rw [untouched_advance, applyUpdate_inter_erase F s.untouched u (by simpa using hc)]
    exact h2 b hb

theorem consistent_recordAnswer {s : KnowledgeState K} {F : Finset K} (h : Consistent s F) :
    Consistent (s.recordAnswer (decide (F = ∅))) F := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [ones_recordAnswer, untouched_recordAnswer, h1], ?_⟩
  intro b hb
  rw [known_recordAnswer] at hb
  rw [untouched_recordAnswer]
  split_ifs at hb with hc
  · cases hb
    have hsub : F ⊆ s.untouched := by
      rw [hc] at h1
      exact sdiff_eq_empty_iff_subset.mp h1.symm
    rw [inter_eq_left.mpr hsub]
  · exact h2 b hb

theorem consistent_update {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (u : Update K) :
    Consistent (s.update (transcriptEntry F u)) (applyUpdate F u) :=
  consistent_recordAnswer (consistent_advance h u)

theorem consistent_ofTranscript {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (σ : List (Update K)) :
    Consistent (s.ofTranscript (transcript F σ)) (σ.foldl applyUpdate F) := by
  induction σ generalizing s F with
  | nil => exact h
  | cons u σ ih =>
    simp only [transcript, ofTranscript, List.foldl_cons]
    exact ih (consistent_update h u)

theorem ofTranscript_append_singleton (s : KnowledgeState K) (τ : List (TranscriptEntry K))
    (e : TranscriptEntry K) : s.ofTranscript (τ ++ [e]) = (s.ofTranscript τ).update e := by
  simp [ofTranscript]

theorem subset_untouched_of_ones_eq_empty {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (hs : s.ones = ∅) : F ⊆ s.untouched := by
  have := h.1
  rw [hs] at this
  exact sdiff_eq_empty_iff_subset.mp this.symm

theorem ne_empty_of_ones_ne_empty {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (hs : s.ones ≠ ∅) : F ≠ ∅ := by
  intro hF
  apply hs
  rw [h.1, hF, empty_sdiff]

theorem known_eq_of_ones_eq_empty {s : KnowledgeState K} {F : Finset K} (h : Consistent s F)
    (hs : s.ones = ∅) {b : Bool} (hb : s.known = some b) : b = decide (F = ∅) := by
  rw [h.2 b hb, inter_eq_left.mpr (subset_untouched_of_ones_eq_empty h hs)]

theorem untouched_update (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    (s.update (transcriptEntry F u)).untouched = s.untouched.erase u.1 := by
  simp [update, transcriptEntry, untouched_recordAnswer, untouched_advance]

theorem ones_update (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    (s.update (transcriptEntry F u)).ones = applyUpdate s.ones u := by
  simp [update, transcriptEntry, ones_recordAnswer, ones_advance]

theorem known_update (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    (s.update (transcriptEntry F u)).known =
      if applyUpdate s.ones u = ∅ then some (decide (applyUpdate F u = ∅))
      else if u.1 ∈ s.untouched ∧ u.1 ∈ F then none else s.known := by
  simp [update, transcriptEntry, known_recordAnswer, ones_advance, known_advance]

theorem inter_untouched_update (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    applyUpdate F u ∩ (s.update (transcriptEntry F u)).untouched =
      (F ∩ s.untouched).erase u.1 := by
  rw [untouched_update]
  obtain ⟨i, b⟩ := u
  ext x
  by_cases hx : x = i
  · subst hx
    simp
  · cases b <;> simp [applyUpdate, hx]

def NeedsSearch (a : KnowledgeState K) : Prop := a.ones = ∅ ∧ a.known = none

theorem needsSearch_advance_iff (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    NeedsSearch (s.advance u (decide (u.1 ∈ F))) ↔ applyUpdate s.ones u = ∅ ∧
      (if u.1 ∈ s.untouched ∧ u.1 ∈ F then none else s.known) = none := by
  simp [NeedsSearch, ones_advance, known_advance]

instance (a : KnowledgeState K) : Decidable (NeedsSearch a) := by
  unfold NeedsSearch
  infer_instance

def stepTree {Q : Type} (a : KnowledgeState K) (T : DecisionTree Q) : DecisionTree Q :=
  if a.ones = ∅ then a.known.elim T DecisionTree.leaf else DecisionTree.leaf false

theorem stepTree_of_needsSearch {Q : Type} {a : KnowledgeState K} (h : NeedsSearch a)
    (T : DecisionTree Q) :
    stepTree a T = T := by
  simp [stepTree, h.1, h.2]

theorem numQueries_stepTree_of_not_needsSearch {Q : Type} {a : KnowledgeState K}
    (h : ¬NeedsSearch a) (T : DecisionTree Q) (x : Q → Bool) : (stepTree a T).numQueries x = 0 := by
  unfold stepTree NeedsSearch at *
  split_ifs with h1
  · cases hk : a.known with
    | none => exact absurd ⟨h1, hk⟩ h
    | some b => simp [DecisionTree.numQueries]
  · rfl

theorem eval_stepTree {Q : Type} {a : KnowledgeState K} {F : Finset K} (hc : Consistent a F)
    (T : DecisionTree Q) (x : Q → Bool)
    (hT : a.ones = ∅ → a.known = none → T.eval x = decide (F = ∅)) :
    (stepTree a T).eval x = decide (F = ∅) := by
  unfold stepTree
  split_ifs with h1
  · cases hk : a.known with
    | none => exact hT h1 hk
    | some b =>
      simp only [Option.elim, DecisionTree.eval]
      exact known_eq_of_ones_eq_empty hc h1 hk
  · simp only [DecisionTree.eval]
    exact (decide_eq_false (ne_empty_of_ones_ne_empty hc h1)).symm

end KnowledgeState

end B0093
