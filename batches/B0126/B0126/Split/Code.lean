module

public import B0126.Split.Basic
public import B0126.Code.Occurrence
public import B0083.DegreeReduction.Code
public import B0079.Code.Valid

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {K : Type*} [Field K] {k : ℕ}

open Classical in
noncomputable def position (C : List (N.Transmission K (N.S × Fin k))) (e : N.E) (j : ℕ) :
    Option (Fin C.length) :=
  if h : ∃ ℓ : Fin C.length, (C.get ℓ).edge = e ∧ occurrence C ℓ = j then some h.choose else none

omit [Field K] in
theorem position_eq_some (C : List (N.Transmission K (N.S × Fin k))) (ℓ : Fin C.length) :
    position C (C.get ℓ).edge (occurrence C ℓ) = some ℓ := by
  have h : ∃ ℓ' : Fin C.length, (C.get ℓ').edge = (C.get ℓ).edge ∧
      occurrence C ℓ' = occurrence C ℓ := ⟨ℓ, rfl, rfl⟩
  rw [position, dite_eq_left h]
  exact congrArg some (eq_of_occurrence_eq C h.choose_spec.1 h.choose_spec.2)

omit [Field K] in
theorem eq_of_position_eq_some {C : List (N.Transmission K (N.S × Fin k))} {e : N.E} {j : ℕ}
    {ℓ : Fin C.length} (h : position C e j = some ℓ) :
    (C.get ℓ).edge = e ∧ occurrence C ℓ = j := by
  unfold position at h
  split_ifs at h with h'
  · obtain rfl := Option.some_injective _ h
    exact h'.choose_spec

theorem single_comp_fst (i : N.S) (a : Fin k) :
    LinearMap.funLeft K K (Prod.fst : (N.S × Fin k) × Fin 1 → N.S × Fin k)
      (Pi.single (i, a) 1) = Pi.single ((i, a), 0) 1 := by
  funext x
  obtain ⟨⟨i', a'⟩, z⟩ := x
  obtain rfl : z = 0 := Subsingleton.elim _ _
  simp [LinearMap.funLeft_apply, Pi.single_apply]

variable (C : List (N.Transmission K (N.S × Fin k))) (n : ℕ)

noncomputable def splitDirection : SplitEdge N k n → Bool
  | .inl (e, j, _) =>
    match position C e j with
    | some ℓ => (C.get ℓ).forward
    | none => true
  | .inr _ => true

noncomputable def splitVector : SplitEdge N k n → (N.S × Fin k) × Fin 1 → K
  | .inl (e, j, _) =>
    match position C e j with
    | some ℓ => LinearMap.funLeft K K Prod.fst (C.get ℓ).codingVector
    | none => 0
  | .inr (i, a, _) => Pi.single ((i, a), 0) 1

noncomputable def splitStage : SplitEdge N k n → ℕ
  | .inl (e, j, b) =>
    match position C e j with
    | some ℓ => if b = (C.get ℓ).forward then 2 * ℓ + 1 else 2 * ℓ + 2
    | none => 0
  | .inr (_, _, true) => 0
  | .inr (_, _, false) => 2 * C.length + 1

variable {C n}

omit [Field K] in
theorem splitDirection_half (ℓ : Fin C.length) (hℓ : occurrence C ℓ < n) (b : Bool) :
    splitDirection C n (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩, b)) = (C.get ℓ).forward := by
  simp only [splitDirection, position_eq_some]

theorem splitVector_half (ℓ : Fin C.length) (hℓ : occurrence C ℓ < n) (b : Bool) :
    splitVector C n (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩, b)) =
      LinearMap.funLeft K K Prod.fst (C.get ℓ).codingVector := by
  simp only [splitVector, position_eq_some]

omit [Field K] in
theorem splitStage_half (ℓ : Fin C.length) (hℓ : occurrence C ℓ < n) (b : Bool) :
    splitStage C n (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩, b)) =
      if b = (C.get ℓ).forward then 2 * (ℓ : ℕ) + 1 else 2 * (ℓ : ℕ) + 2 := by
  simp only [splitStage, position_eq_some]

theorem split_sender_receiver (ℓ : Fin C.length) (hℓ : occurrence C ℓ < n) (b : Bool) :
    (splitNetwork N k n).sender ((splitNetwork N k n).transmissionOf (splitDirection C n)
        (splitVector C n) (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩, b))) =
      (if b = (C.get ℓ).forward then .inl (N.sender (C.get ℓ))
        else .inr (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩))) ∧
    (splitNetwork N k n).receiver ((splitNetwork N k n).transmissionOf (splitDirection C n)
        (splitVector C n) (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩, b))) =
      (if b = (C.get ℓ).forward then .inr (.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hℓ⟩))
        else .inl (N.receiver (C.get ℓ))) := by
  simp only [B0073.Network.sender, B0073.Network.receiver, transmissionOf, splitDirection_half]
  cases b <;> cases h : (C.get ℓ).forward <;> simp [splitEnds]

omit [Field K] in
theorem occurrence_lt_of_load (hload : ∀ e, N.load C e ≤ n) (ℓ : Fin C.length) :
    occurrence C ℓ < n :=
  (occurrence_lt_load C ℓ).trans_le (hload _)

theorem split_invariant (hload : ∀ e, N.load C e ≤ n) (ℓ : ℕ) (v : N.V)
    {x : N.S × Fin k → K} (hx : x ∈ N.knowledge Prod.fst (C.take ℓ) v) :
    LinearMap.funLeft K K Prod.fst x ∈ (splitNetwork N k n).earlierKnowledge Prod.fst
      (splitDirection C n) (splitVector C n) (splitStage C n) (.inl v) (2 * ℓ + 1) := by
  refine B0079.Network.map_mem_knowledge _ (fun j hj => ?_) (fun t ht htv => ?_) hx
  · obtain ⟨i, a⟩ := j
    rw [single_comp_fst]
    refine Submodule.subset_span (Or.inr ⟨.inr (i, a, true), by simp [splitStage], ?_, rfl⟩)
    rw [← hj]
    rfl
  · obtain ⟨ℓ', hℓ', rfl⟩ := exists_get_of_mem_take ht
    have hocc := occurrence_lt_of_load hload ℓ'
    have hsr := split_sender_receiver (n := n) ℓ' hocc (!(C.get ℓ').forward)
    have hne : (!(C.get ℓ').forward) ≠ (C.get ℓ').forward := by cases (C.get ℓ').forward <;> simp
    rw [ite_eq_right hne, ite_eq_right hne] at hsr
    refine Submodule.subset_span (Or.inr ⟨.inl ((C.get ℓ').edge, ⟨occurrence C ℓ', hocc⟩,
      !(C.get ℓ').forward), ?_, ?_, (splitVector_half ℓ' hocc _).symm⟩)
    · rw [splitStage_half, ite_eq_right hne]
      omega
    · rw [hsr.2, htv]

theorem split_causal (hC : N.IsLinearCode Prod.fst C) (hload : ∀ e, N.load C e ≤ n)
    (x : SplitEdge N k n) :
    splitVector C n x ∈ (splitNetwork N k n).earlierKnowledge Prod.fst (splitDirection C n)
      (splitVector C n) (splitStage C n) ((splitNetwork N k n).sender
        ((splitNetwork N k n).transmissionOf (splitDirection C n) (splitVector C n) x))
      (splitStage C n x) := by
  rcases x with ⟨e, j, b⟩ | ⟨i, a, _ | _⟩
  · rcases hp : position C e j with _ | ℓ
    · have h0 : splitVector C n (.inl (e, j, b)) = 0 := by simp [splitVector, hp]
      rw [h0]
      exact zero_mem _
    · obtain ⟨he, hj⟩ := eq_of_position_eq_some hp
      subst he
      have hocc := occurrence_lt_of_load hload ℓ
      obtain rfl : j = ⟨occurrence C ℓ, hocc⟩ := Fin.ext hj.symm
      have hsr := split_sender_receiver (n := n) ℓ hocc b
      rw [splitVector_half, splitStage_half]
      by_cases hb : b = (C.get ℓ).forward
      · rw [ite_eq_left hb, ite_eq_left hb] at hsr
        rw [ite_eq_left hb, hsr.1]
        have hsplit : C = C.take ℓ ++ C.get ℓ :: C.drop ((ℓ : ℕ) + 1) := by
          rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons ℓ.2, List.take_append_drop]
        exact split_invariant hload ℓ _ (hC.1 _ _ _ hsplit)
      · rw [ite_eq_right hb, ite_eq_right hb] at hsr
        rw [ite_eq_right hb, hsr.1]
        have hsr' := split_sender_receiver (n := n) ℓ hocc (C.get ℓ).forward
        rw [ite_eq_left rfl, ite_eq_left rfl] at hsr'
        refine Submodule.subset_span (Or.inr ⟨.inl ((C.get ℓ).edge, ⟨occurrence C ℓ, hocc⟩,
          (C.get ℓ).forward), ?_, hsr'.2, (splitVector_half ℓ hocc _).symm⟩)
        rw [splitStage_half, ite_eq_left rfl]
        omega
  · rw [show splitStage C n (.inr (i, a, false)) = 2 * C.length + 1 from rfl]
    have h1 : Pi.single (i, a) 1 ∈ N.knowledge Prod.fst (C.take C.length) (N.snk i) := by
      rw [List.take_length]
      exact hC.2 (i, a)
    have h2 := split_invariant hload C.length (N.snk i) h1
    rw [single_comp_fst] at h2
    exact h2
  · exact B0073.Network.single_mem_earlierKnowledge (N := splitNetwork N k n) ((i, a), 0) _

theorem split_decode (j : (splitNetwork N k n).S × Fin 1) :
    ∃ x, (splitNetwork N k n).receiver ((splitNetwork N k n).transmissionOf
      (splitDirection C n) (splitVector C n) x) = (splitNetwork N k n).snk j.1 ∧
      splitVector C n x = Pi.single j 1 := by
  obtain ⟨⟨i, a⟩, z⟩ := j
  obtain rfl : z = 0 := Subsingleton.elim _ _
  exact ⟨.inr (i, a, false), rfl, rfl⟩

theorem achievesRate_degreeReduction_splitNetwork (hC : N.IsLinearCode Prod.fst C)
    (hload : ∀ e, N.load C e ≤ n) :
    (B0083.Network.degreeReduction (splitNetwork N k n)).AchievesRate K 1 1 :=
  B0083.Network.degreeReduction_achievesRate (m := 1) (split_causal hC hload) split_decode

end Network

end B0126
