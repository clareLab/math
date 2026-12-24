module

public import B0093.KnowledgeState
public import B0093.EmptinessTrees

@[expose] public section

namespace B0093

open Finset DecisionTree KnowledgeState

variable {K : Type} [DecidableEq K]

noncomputable def firstUseOrder : Finset K → List (Update K) → List K
  | R, [] => R.toList
  | R, u :: us => if u.1 ∈ R then u.1 :: firstUseOrder (R.erase u.1) us else firstUseOrder R us

theorem firstUseOrder_spec (σ : List (Update K)) :
    ∀ R : Finset K, (firstUseOrder R σ).Nodup ∧ (firstUseOrder R σ).toFinset = R := by
  induction σ with
  | nil => intro R; simp [firstUseOrder, nodup_toList]
  | cons u us ih =>
    intro R
    by_cases hu : u.1 ∈ R
    · obtain ⟨h1, h2⟩ := ih (R.erase u.1)
      simp only [firstUseOrder, ite_eq_left hu, List.nodup_cons, List.toFinset_cons]
      refine ⟨⟨fun h => ?_, h1⟩, by rw [h2, insert_erase hu]⟩
      have : u.1 ∈ (firstUseOrder (R.erase u.1) us).toFinset := List.mem_toFinset.mpr h
      rw [h2] at this
      exact notMem_erase _ _ this
    · simp only [firstUseOrder, ite_eq_right hu]
      exact ih R

theorem mem_firstUseOrder {R : Finset K} {σ : List (Update K)} {x : K} :
    x ∈ firstUseOrder R σ ↔ x ∈ R := by
  rw [← List.mem_toFinset, (firstUseOrder_spec σ R).2]

theorem length_firstUseOrder (R : Finset K) (σ : List (Update K)) :
    (firstUseOrder R σ).length = R.card := by
  have h := List.toFinset_card_of_nodup (firstUseOrder_spec σ R).1
  rw [(firstUseOrder_spec σ R).2] at h
  exact h.symm

noncomputable def firstUseSearch [Fintype K] : ClairvoyantAlgorithm K := fun τ u β us =>
  stepTree (((initial : KnowledgeState K).ofTranscript τ).advance u β)
    (search
      (firstUseOrder (((initial : KnowledgeState K).ofTranscript τ).advance u β).untouched us))

noncomputable def searchPotential (s : KnowledgeState K) (F : Finset K) (σ : List (Update K)) : ℕ :=
  if s.known = none then 0 else (search (firstUseOrder s.untouched σ)).numQueries (charVec F)

theorem searchPotential_le (s : KnowledgeState K) (F : Finset K) (σ : List (Update K)) :
    searchPotential s F σ ≤ s.untouched.card := by
  unfold searchPotential
  split_ifs
  · exact Nat.zero_le _
  · exact (numQueries_search_le _ _).trans (length_firstUseOrder _ _).le

theorem searchPotential_recordAnswer (a : KnowledgeState K) (F : Finset K) (σ : List (Update K))
    (ρ : Bool) :
    searchPotential (a.recordAnswer ρ) F σ =
      searchPotential a F σ +
        (stepTree a (search (firstUseOrder a.untouched σ))).numQueries (charVec F) := by
  by_cases hs : NeedsSearch a
  · rw [stepTree_of_needsSearch hs]
    unfold searchPotential
    rw [known_recordAnswer, ite_eq_left hs.1, ite_eq_left hs.2, untouched_recordAnswer]
    simp
  · rw [numQueries_stepTree_of_not_needsSearch hs, add_zero]
    unfold searchPotential
    rw [known_recordAnswer, untouched_recordAnswer]
    by_cases h1 : a.ones = ∅
    · have h2 : a.known ≠ none := fun h => hs ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]

theorem firstUseOrder_cons_of_mem {R : Finset K} {u : Update K} (us : List (Update K))
    (h : u.1 ∈ R) : firstUseOrder R (u :: us) = u.1 :: firstUseOrder (R.erase u.1) us := by
  simp [firstUseOrder, h]

theorem firstUseOrder_cons_of_notMem {R : Finset K} {u : Update K} (us : List (Update K))
    (h : u.1 ∉ R) : firstUseOrder R (u :: us) = firstUseOrder R us := by
  simp [firstUseOrder, h]

theorem searchPotential_advance (s : KnowledgeState K) (F : Finset K) (u : Update K)
    (us : List (Update K))
    (hs : s.known ≠ none) :
    searchPotential s F (u :: us) + (s.advance u (decide (u.1 ∈ F))).untouched.card =
      s.untouched.card + searchPotential (s.advance u (decide (u.1 ∈ F))) (applyUpdate F u) us := by
  have hagree : ∀ R : Finset K, u.1 ∉ R → ∀ q ∈ firstUseOrder R us,
      (q ∈ F ↔ q ∈ applyUpdate F u) := by
    intro R hR q hq
    have hqi : q ≠ u.1 := fun h => hR (h ▸ mem_firstUseOrder.mp hq)
    obtain ⟨i, b⟩ := u
    cases b <;> simp [applyUpdate, hqi]
  unfold searchPotential
  rw [untouched_advance, known_advance, ite_eq_right hs]
  by_cases hi : u.1 ∈ s.untouched
  · rw [card_erase_of_mem hi, firstUseOrder_cons_of_mem us hi, numQueries_search_cons]
    have hpos := card_pos.mpr ⟨u.1, hi⟩
    by_cases hF : u.1 ∈ F
    · have hc : u.1 ∈ s.untouched ∧ decide (u.1 ∈ F) = true := ⟨hi, by simpa using hF⟩
      have hx : charVec F u.1 = true := by simpa [charVec] using hF
      rw [ite_eq_left hc, ite_eq_left rfl, ite_eq_left hx]
      omega
    · have hc : ¬(u.1 ∈ s.untouched ∧ decide (u.1 ∈ F) = true) := by simp [hF]
      have hx : ¬charVec F u.1 = true := by simpa [charVec] using hF
      rw [ite_eq_right hc, ite_eq_right hs, ite_eq_right hx,
        numQueries_search_congr _ F (applyUpdate F u) (hagree _ (notMem_erase _ _))]
      omega
  · rw [erase_eq_of_notMem hi, firstUseOrder_cons_of_notMem us hi]
    have hc : ¬(u.1 ∈ s.untouched ∧ decide (u.1 ∈ F) = true) := fun h => hi h.1
    rw [ite_eq_right hc, ite_eq_right hs,
      numQueries_search_congr _ F (applyUpdate F u) (hagree _ hi)]
    omega

theorem clairvoyant_potential [Fintype K] (σ : List (Update K)) :
    ∀ (τ : List (TranscriptEntry K)) (F : Finset K),
      searchPotential ((initial : KnowledgeState K).ofTranscript τ) F σ +
          clairvoyantQueries firstUseSearch τ F σ ≤
        ((initial : KnowledgeState K).ofTranscript τ).untouched.card := by
  induction σ with
  | nil =>
    intro τ F
    simp only [clairvoyantQueries, add_zero]
    exact searchPotential_le _ _ _
  | cons u us ih =>
    intro τ F
    set s := (initial : KnowledgeState K).ofTranscript τ with hs
    set a := s.advance u (decide (u.1 ∈ F)) with ha
    have h := ih (τ ++ [transcriptEntry F u]) (applyUpdate F u)
    rw [ofTranscript_append_singleton, ← hs] at h
    have hupd :
        s.update (transcriptEntry F u) = a.recordAnswer (decide (applyUpdate F u = ∅)) := rfl
    rw [hupd, untouched_recordAnswer, searchPotential_recordAnswer] at h
    have hcost : clairvoyantQueries firstUseSearch τ F (u :: us) =
        (stepTree a (search (firstUseOrder a.untouched us))).numQueries
          (charVec (applyUpdate F u)) +
        clairvoyantQueries firstUseSearch (τ ++ [transcriptEntry F u]) (applyUpdate F u) us := rfl
    rw [hcost]
    have hle : a.untouched.card ≤ s.untouched.card := card_erase_le
    by_cases hk : s.known = none
    · have : searchPotential s F (u :: us) = 0 := by simp [searchPotential, hk]
      omega
    · have := searchPotential_advance s F u us hk
      rw [← ha] at this
      omega

theorem clairvoyant_cost [Fintype K] (σ : List (Update K)) :
    ∀ (τ : List (TranscriptEntry K)) (F : Finset K),
      ((initial : KnowledgeState K).ofTranscript τ).known = none →
      clairvoyantQueries firstUseSearch τ F σ ≤
        clairvoyantValue ((initial : KnowledgeState K).ofTranscript τ).untouched
          ((initial : KnowledgeState K).ofTranscript τ).ones σ := by
  induction σ with
  | nil => intro τ F _; simp [clairvoyantQueries, clairvoyantValue]
  | cons u us ih =>
    intro τ F hk
    set s := (initial : KnowledgeState K).ofTranscript τ with hs
    set a := s.advance u (decide (u.1 ∈ F)) with ha
    have hka : a.known = none := by
      rw [ha, known_advance, hk]
      split_ifs <;> rfl
    have hcost : clairvoyantQueries firstUseSearch τ F (u :: us) =
        (stepTree a (search (firstUseOrder a.untouched us))).numQueries
          (charVec (applyUpdate F u)) +
        clairvoyantQueries firstUseSearch (τ ++ [transcriptEntry F u]) (applyUpdate F u) us := rfl
    have hupd : (initial : KnowledgeState K).ofTranscript (τ ++ [transcriptEntry F u]) =
        a.recordAnswer (decide (applyUpdate F u = ∅)) := by
      rw [ofTranscript_append_singleton, ← hs]
      rfl
    rw [hcost]
    simp only [clairvoyantValue]
    by_cases hz : applyUpdate s.ones u = ∅
    · rw [ite_eq_left hz]
      have hP := clairvoyant_potential us (τ ++ [transcriptEntry F u]) (applyUpdate F u)
      rw [hupd, untouched_recordAnswer, searchPotential_recordAnswer] at hP
      have h0 : searchPotential a (applyUpdate F u) us = 0 := by simp [searchPotential, hka]
      rw [h0] at hP
      have hcard : a.untouched.card = (s.untouched.erase u.1).card := rfl
      omega
    · rw [ite_eq_right hz]
      have hns : ¬NeedsSearch a := fun h =>
        hz (by rw [← ones_advance s u (decide (u.1 ∈ F))]; exact h.1)
      rw [numQueries_stepTree_of_not_needsSearch hns, zero_add]
      have hrecord : a.recordAnswer (decide (applyUpdate F u = ∅)) = a := by
        unfold recordAnswer
        rw [ite_eq_right (by rw [ones_advance]; exact hz)]
      have h := ih (τ ++ [transcriptEntry F u]) (applyUpdate F u) (by rw [hupd, hrecord]; exact hka)
      rw [hupd, hrecord, ha, untouched_advance, ones_advance] at h
      exact h

theorem clairvoyant_correct [Fintype K] (σ : List (Update K)) :
    ∀ (τ : List (TranscriptEntry K)) (F : Finset K),
      Consistent ((initial : KnowledgeState K).ofTranscript τ) F →
      AnswersCorrectly firstUseSearch τ F σ := by
  induction σ with
  | nil => intro τ F _; trivial
  | cons u us ih =>
    intro τ F hc
    have hca := consistent_advance hc u
    refine ⟨?_, ?_⟩
    · apply eval_stepTree hca
      intro h1 _
      apply eval_search_charVec
      rw [(firstUseOrder_spec us _).2]
      exact subset_untouched_of_ones_eq_empty hca h1
    · apply ih
      rw [ofTranscript_append_singleton]
      exact consistent_update hc u

theorem applyUpdate_union (M X : Finset K) (u : Update K) (hX : u.1 ∉ X) :
    applyUpdate (M ∪ X) u = applyUpdate M u ∪ X := by
  obtain ⟨i, b⟩ := u
  cases b
  · simp only [applyUpdate, Bool.false_eq_true, ite_false]
    rw [erase_union_distrib, erase_eq_of_notMem hX]
  · simp [applyUpdate, insert_union]

theorem clairvoyantValue_le_clairvoyantQueries (C : ClairvoyantAlgorithm K) (σ : List (Update K)) :
    ∀ (τ : List (TranscriptEntry K)) (U M : Finset K),
      (∀ X ⊆ U, AnswersCorrectly C τ (M ∪ X) σ) →
      clairvoyantValue U M σ ≤ clairvoyantQueries C τ M σ := by
  induction σ with
  | nil => intro _ _ _ _; simp [clairvoyantValue]
  | cons u us ih =>
    intro τ U M h
    have hX : ∀ X ⊆ U.erase u.1, u.1 ∉ X := fun X hXU hu => notMem_erase _ _ (hXU hu)
    have hbit : ∀ X ⊆ U.erase u.1, decide (u.1 ∈ M ∪ X) = decide (u.1 ∈ M) := by
      intro X hXU
      simp [hX X hXU]
    simp only [clairvoyantValue, clairvoyantQueries]
    split_ifs with hz
    · have hex : DecidesEmptinessOn (C τ u (decide (u.1 ∈ M)) us) (U.erase u.1) := by
        intro X hXU
        have := (h X (hXU.trans (erase_subset _ _))).1
        rwa [hbit X hXU, applyUpdate_union M X u (hX X hXU), hz, empty_union] at this
      have := card_le_numQueries_of_decidesEmptinessOn _ _ hex
      rw [hz]
      omega
    · have hentry : ∀ X ⊆ U.erase u.1, transcriptEntry (M ∪ X) u = transcriptEntry M u := by
        intro X hXU
        simp only [transcriptEntry, hbit X hXU, applyUpdate_union M X u (hX X hXU)]
        congr 2
        simp only [decide_eq_decide]
        constructor
        · intro h'
          exact absurd (union_eq_empty.mp h').1 hz
        · intro h'
          exact absurd h' hz
      have := ih (τ ++ [transcriptEntry M u]) (U.erase u.1) (applyUpdate M u) (by
        intro X hXU
        have := (h X (hXU.trans (erase_subset _ _))).2
        rwa [hentry X hXU, applyUpdate_union M X u (hX X hXU)] at this)
      omega

theorem clairvoyantOptimalCost [Fintype K] (σ : List (Update K)) :
    IsLeast {q : ℕ | ∃ C : ClairvoyantAlgorithm K, ∀ F,
      AnswersCorrectly C [] F σ ∧ clairvoyantQueries C [] F σ ≤ q} (clairvoyantValue univ ∅ σ) := by
  refine ⟨⟨firstUseSearch, fun F => ⟨clairvoyant_correct σ [] F (consistent_initial F), ?_⟩⟩,
    ?_⟩
  · exact clairvoyant_cost σ [] F rfl
  · rintro q ⟨C, hC⟩
    have := clairvoyantValue_le_clairvoyantQueries C σ [] univ ∅ fun X _ => (hC (∅ ∪ X)).1
    exact this.trans (hC ∅).2

theorem clairvoyantDeletions [Fintype K] (L : List K) (hL : L ≠ []) :
    clairvoyantValue (univ : Finset K) ∅ (deletions L) = Fintype.card K - 1 := by
  obtain ⟨i, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  simp [deletions, clairvoyantValue, applyUpdate, card_erase_of_mem]

end B0093
