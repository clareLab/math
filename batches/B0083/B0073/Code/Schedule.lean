module

public import B0073.Statements.Main

@[expose] public section

namespace B0073

namespace Network

variable (N : Network) {F J : Type*} [Field F] [DecidableEq J] (owner : J → N.S)

def transmissionOf (direction : N.E → Bool) (vector : N.E → J → F) (e : N.E) :
    N.Transmission F J :=
  ⟨e, direction e, vector e⟩

noncomputable def scheduledCode (direction : N.E → Bool) (vector : N.E → J → F) (stage : N.E → ℕ) :
    List (N.Transmission F J) :=
  ((Finset.univ : Finset N.E).toList.mergeSort fun a b => decide (stage a ≤ stage b)).map
    (N.transmissionOf direction vector)

def earlierKnowledge (direction : N.E → Bool) (vector : N.E → J → F) (stage : N.E → ℕ)
    (v : N.V) (μ : ℕ) : Submodule F (J → F) :=
  Submodule.span F ({x | ∃ j, N.src (owner j) = v ∧ x = Pi.single j 1} ∪
    {x | ∃ e, stage e < μ ∧ N.receiver (N.transmissionOf direction vector e) = v ∧ x = vector e})

variable {N owner}

theorem earlierKnowledge_mono {direction : N.E → Bool} {vector : N.E → J → F}
    {stage : N.E → ℕ} (v : N.V) {μ ν : ℕ} (h : μ ≤ ν) :
    N.earlierKnowledge owner direction vector stage v μ ≤
      N.earlierKnowledge owner direction vector stage v ν := by
  apply Submodule.span_mono
  rintro x (hx | ⟨e, he, hr, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨e, he.trans_le h, hr, rfl⟩

theorem vector_mem_earlierKnowledge {direction : N.E → Bool} {vector : N.E → J → F}
    {stage : N.E → ℕ} {e : N.E} {μ : ℕ} (h : stage e < μ) :
    vector e ∈ N.earlierKnowledge owner direction vector stage
      (N.receiver (N.transmissionOf direction vector e)) μ :=
  Submodule.subset_span (Or.inr ⟨e, h, rfl, rfl⟩)

theorem single_mem_earlierKnowledge {direction : N.E → Bool} {vector : N.E → J → F}
    {stage : N.E → ℕ} (j : J) (μ : ℕ) :
    Pi.single j 1 ∈ N.earlierKnowledge owner direction vector stage (N.src (owner j)) μ :=
  Submodule.subset_span (Or.inl ⟨j, rfl, rfl⟩)

theorem isLinearCode_scheduledCode {direction : N.E → Bool} {vector : N.E → J → F}
    {stage : N.E → ℕ}
    (hcausal : ∀ e, vector e ∈ N.earlierKnowledge owner direction vector stage
      (N.sender (N.transmissionOf direction vector e)) (stage e))
    (hdecode : ∀ j, ∃ e, N.receiver (N.transmissionOf direction vector e) = N.snk (owner j) ∧
      vector e = Pi.single j 1) :
    N.IsLinearCode owner (N.scheduledCode direction vector stage) := by
  classical
  set le : N.E → N.E → Bool := fun a b => decide (stage a ≤ stage b)
  set Ls := (Finset.univ : Finset N.E).toList.mergeSort le
  have hsorted : Ls.Pairwise fun a b => le a b = true :=
    List.pairwise_mergeSort (fun a b c hab hbc => by
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc) (fun a b => by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _) _
  have hmem : ∀ e, e ∈ Ls := fun e =>
    List.mem_mergeSort.mpr (Finset.mem_toList.mpr (Finset.mem_univ e))
  refine ⟨fun l₁ t l₂ h => ?_, fun j => ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := List.map_eq_append_iff.mp h
    obtain ⟨e, b', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hb
    have hab' : Ls = a ++ e :: b' := hab
    have hsorted' := hsorted
    rw [hab', List.pairwise_append, List.pairwise_cons] at hsorted'
    refine Submodule.span_mono ?_ (hcausal e)
    rintro x (hx | ⟨e', he', hr, rfl⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨N.transmissionOf direction vector e', ?_, hr, rfl⟩
      rw [← ha]
      refine List.mem_map_of_mem ?_
      have he'L := hmem e'
      rw [hab', List.mem_append, List.mem_cons] at he'L
      rcases he'L with h1 | rfl | h3
      · exact h1
      · exact absurd he' (lt_irrefl _)
      · have := hsorted'.2.1.1 e' h3
        simp only [le, decide_eq_true_eq] at this
        omega
  · obtain ⟨e, hr, hv⟩ := hdecode j
    apply Submodule.subset_span
    refine Or.inr ⟨N.transmissionOf direction vector e, List.mem_map_of_mem (hmem e), hr, ?_⟩
    rw [← hv]
    rfl

omit [Field F] [DecidableEq J] in
theorem load_scheduledCode (direction : N.E → Bool) (vector : N.E → J → F) (stage : N.E → ℕ)
    (e : N.E) : N.load (N.scheduledCode direction vector stage) e = 1 := by
  classical
  unfold load scheduledCode
  rw [List.countP_map, (List.mergeSort_perm _ _).countP_eq]
  have h1 := List.count_eq_one_of_mem (Finset.nodup_toList (Finset.univ : Finset N.E))
    (Finset.mem_toList.mpr (Finset.mem_univ e))
  rw [List.count_eq_countP] at h1
  rw [← h1]
  congr 1

end Network

end B0073
