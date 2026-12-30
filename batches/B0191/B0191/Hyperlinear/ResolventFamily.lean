module

public import B0191.Hyperlinear.CornerExpansion
public import B0191.Hyperlinear.ScaledResolvent

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {c : ℝ} {L : List (ComplexMatrix d)}

def resolventDifference (c : ℝ) (L : List (ComplexMatrix d)) (i : Fin L.length) :
    ComplexMatrix d :=
  (resolventDifferences c 0 L)[i.val]'(by rw [length_resolventDifferences]; exact i.isLt)

theorem sum_resolventDifference_map {M : Type*} [AddCommMonoid M]
    (c : ℝ) (L : List (ComplexMatrix d)) (g : ComplexMatrix d → M) :
    (∑ i, g (resolventDifference c L i)) = ((resolventDifferences c 0 L).map g).sum := by
  let D := resolventDifferences c 0 L
  let e : Fin L.length ≃ Fin D.length := finCongr (length_resolventDifferences c 0 L).symm
  have he : (∑ i, g (resolventDifference c L i)) = ∑ i, g (D.get i) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [he, ← Fin.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem sum_resolventDifference (c : ℝ) (L : List (ComplexMatrix d)) :
    ∑ i, resolventDifference c L i = 1 - resolvent (c • L.sum) := by
  simpa [sum_resolventDifferences, resolvent] using sum_resolventDifference_map c L id

theorem IsProjectionList.resolventDifference_posSemidef (h : IsProjectionList L)
    (hc : 0 ≤ c) (i : Fin L.length) : (resolventDifference c L i).PosSemidef :=
  posSemidef_resolventDifferences Matrix.PosSemidef.zero hc h _ (List.getElem_mem ..)

theorem IsProjectionList.posSemidef_take (h : IsProjectionList L) (i : ℕ) :
    (L.take i).sum.PosSemidef :=
  IsProjectionList.posSemidef (fun x hx => h x (List.mem_of_mem_take hx))

theorem IsProjectionSequence.get {E : ComplexMatrix d → ℝ} {r : ComplexMatrix d}
    {κ α : ℝ} (h : IsProjectionSequence E r 0 κ α L) (i : Fin L.length) :
    IsProjectionStep E r (L.take i.val).sum κ α (L.get i) := by
  have he := List.take_append_drop i.val L
  rw [List.drop_eq_getElem_cons i.isLt] at he
  simpa only [zero_add, List.get_eq_getElem] using h.1 _ _ _ he.symm

theorem IsProjectionList.spectralCut_prefix (h : IsProjectionList L)
    (hc : 0 < c) {s γ : ℝ} (hs : γ ≤ s) (i : Fin L.length) :
    c * γ * ‖matrixVector ((L.take i.val).sum * spectralCut s (resolventDifference c L i))‖ ^ 2 ≤
      ‖matrixVector (L.get i)‖ ^ 2 := by
  have hp := h _ (List.get_mem L i)
  rw [resolventDifference, getElem_resolventDifferences _ _ _ _ i.isLt,
    List.take_add_one, List.getElem?_eq_getElem i.isLt]
  simp only [Option.toList_some, List.sum_append, List.sum_singleton, smul_add, zero_add]
  rw [List.get_eq_getElem] at hp ⊢
  exact spectralCut_resolvent_drop (h.posSemidef_take _) hp.1 hp.2 hc hs

theorem IsProjectionList.sum_spectralCut_prefix (h : IsProjectionList L)
    (hc : 0 < c) {s γ : ℝ} (hγ : 0 < γ) (hs : γ ≤ s) :
    (∑ i, ‖matrixVector ((L.take i.val).sum *
        spectralCut s (resolventDifference c L i))‖ ^ 2) ≤
      (L.map fun p => ‖matrixVector p‖ ^ 2).sum / (c * γ) := by
  rw [le_div_iff₀ (by positivity), mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h.spectralCut_prefix hc hs i).trans_eq ?_
  let g (p : ComplexMatrix d) := ‖matrixVector p‖ ^ 2
  change (∑ i, (g ∘ L.get) i) = _
  rw [← Fin.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

theorem normalizedTrace_finset_sum {ι : Type*} (s : Finset ι) (x : ι → ComplexMatrix d) :
    normalizedTrace (∑ i ∈ s, x i) = ∑ i ∈ s, normalizedTrace (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalizedTrace]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, normalizedTrace_add, ih]

theorem IsProjectionList.sum_spectralCut_mul (h : IsProjectionList L)
    (hc : 0 ≤ c) {s γ : ℝ} (hγ : 0 < γ) (hs : γ ≤ s) (Y : ComplexMatrix d) :
    (∑ i, ‖matrixVector (Y * spectralCut s (resolventDifference c L i))‖ ^ 2) ≤
      ‖matrixVector Y‖ ^ 2 / γ := by
  rw [le_div_iff₀ hγ, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => spectralCut_mul_bound
    (h.resolventDifference_posSemidef hc i) hs Y).trans ?_
  rw [← normalizedTrace_finset_sum, ← Finset.mul_sum, sum_resolventDifference,
    mul_sub, mul_one, normalizedTrace_sub, normalizedTrace_star_mul]
  exact sub_le_self _ (normalizedTrace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self Y)
    (resolvent_posDef (h.posSemidef.smul hc)).posSemidef)

end

end B0191
