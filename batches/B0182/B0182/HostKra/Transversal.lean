module

public import B0182.HostKra.OppositeFaces

@[expose] public section

namespace B0182

open Finset

attribute [local simp] append_addNat

variable {n : ℕ}

theorem leftFace_injective : Function.Injective (leftFace (n := n)) := by
  intro v w h
  funext i
  simpa [leftFace] using congrFun h (Fin.castAdd n i)

theorem vertexWeight_mono {u v : Fin n → Bool} (h : u ≤ v) : vertexWeight u ≤ vertexWeight v := by
  rw [vertexWeight_eq_sum, vertexWeight_eq_sum]
  refine sum_le_sum fun i _ => ?_
  cases hu : u i
  · simp
  · have hi : v i = true := top_le_iff.1 (show true ≤ v i by rw [← hu]; exact h i)
    simp [hi]

theorem leftFace_mem_range_iff {x : Fin (n + n) → Bool} :
    x ∈ Set.range leftFace ↔ ∀ i, x (Fin.natAdd n i) = false := by
  constructor
  · rintro ⟨v, rfl⟩ i
    simp [leftFace]
  · intro h
    refine ⟨fun i => x (Fin.castAdd n i), funext fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [leftFace, Fin.append_left, Fin.append_right, h]

theorem rightFace_mem_range_iff {x : Fin (n + n) → Bool} :
    x ∈ Set.range rightFace ↔ ∀ i, x (Fin.castAdd n i) = false := by
  constructor
  · rintro ⟨v, rfl⟩ i
    simp [rightFace]
  · intro h
    refine ⟨fun i => x (Fin.natAdd n i), funext fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [rightFace, h]

theorem isLowerSet_range_leftFace : IsLowerSet (Set.range (leftFace (n := n))) := by
  intro v u h hv
  refine leftFace_mem_range_iff.2 fun i => le_bot_iff.1 ?_
  exact (h _).trans_eq (leftFace_mem_range_iff.1 hv i)

theorem isLowerSet_range_rightFace : IsLowerSet (Set.range (rightFace (n := n))) := by
  intro v u h hv
  refine rightFace_mem_range_iff.2 fun i => le_bot_iff.1 ?_
  exact (h _).trans_eq (rightFace_mem_range_iff.1 hv i)

def lowerFaceVertices (i : Fin n) : Set (Fin (n + n) → Bool) :=
  {v | v (Fin.castAdd n i) = false ∧ vertexWeight v < n}

theorem isLowerSet_lowerFaceVertices (i : Fin n) : IsLowerSet (lowerFaceVertices i) := by
  intro v u h hv
  exact ⟨le_bot_iff.1 ((h _).trans_eq hv.1), lt_of_le_of_lt (vertexWeight_mono h) hv.2⟩

theorem forall_transversalVertex {P : (Fin (n + n) → Bool) → Prop} (i : Fin n)
    (hr : ∀ x ∈ Set.range rightFace, P x)
    (hl : ∀ x ∈ lowerFaceVertices i, P x)
    (hc : ∀ (s : Finset (Fin n)) (j : Fin n), j ∈ s → ∀ v,
      (∀ w, w ≠ v → P (transversalCube s j w)) → P (transversalCube s j v))
    (s : Finset (Fin n)) (hs : i ∉ s) : P (transversalVertex s) := by
  induction s using Finset.induction_on with
  | empty => exact hr _ (rightFace_mem_range_iff.2 fun a => by simp [transversalVertex])
  | @insert j s hj ih =>
    have hi : i ∉ s := fun h => hs (mem_insert_of_mem h)
    have hjs := mem_insert_self j s
    rw [← transversalCube_top hjs]
    apply hc _ j hjs
    intro w hw
    by_cases h : ∀ a, a ≠ j → w a = true
    · have h0 : w j = false := Bool.eq_false_iff.2 fun he => hw (funext fun a => by
        by_cases e : a = j
        · exact e.symm ▸ he
        · exact h a e)
      rw [transversalCube_eq_erase h0 h, erase_insert hj]
      exact ih hi
    · push Not at h
      obtain ⟨a, ha, hw⟩ := h
      exact hl _ ⟨by simp only [transversalCube, Fin.append_left, ite_eq_right hs],
        vertexWeight_transversalCube hjs ha
        (Bool.eq_false_iff.2 hw)⟩

theorem leftFace_of_transversalCube {P : (Fin (n + n) → Bool) → Prop}
    {v : Fin n → Bool} {i : Fin n} (hi : v i = true)
    (hl : ∀ w, w ≠ v → P (leftFace w))
    (hr : ∀ x ∈ Set.range rightFace, P x)
    (ha : ∀ x ∈ lowerFaceVertices i, P x)
    (hc : ∀ (s : Finset (Fin n)) (j : Fin n), j ∈ s → ∀ v,
      (∀ w, w ≠ v → P (transversalCube s j w)) → P (transversalCube s j v)) :
    P (leftFace v) := by
  rw [← transversalCube_univ hi]
  apply hc _ i (mem_univ i)
  intro w hw
  cases h : w i with
  | true =>
    rw [transversalCube_univ h]
    exact hl _ hw
  | false =>
    by_cases h' : ∀ j, j ≠ i → w j = true
    · rw [transversalCube_eq_erase h h']
      exact forall_transversalVertex i hr ha hc _ (notMem_erase _ _)
    · push Not at h'
      obtain ⟨a, ha', hw⟩ := h'
      exact ha _ ⟨by simp [transversalCube, h], vertexWeight_transversalCube (mem_univ i)
        ha' (Bool.eq_false_iff.2 hw)⟩

end B0182
