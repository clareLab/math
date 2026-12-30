module

public import B0191.Hyperlinear.ResolventDifferences

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A : ComplexMatrix d} {c : ℝ} {L : List (ComplexMatrix d)}

def resolventDifferences (c : ℝ) (A : ComplexMatrix d) :
    List (ComplexMatrix d) → List (ComplexMatrix d)
  | [] => []
  | f :: l => (resolvent A - resolvent (A + c • f)) :: resolventDifferences c (A + c • f) l

theorem sum_resolventDifferences (c : ℝ) (A : ComplexMatrix d) (L : List (ComplexMatrix d)) :
    (resolventDifferences c A L).sum = resolvent A - resolvent (A + c • L.sum) := by
  induction L generalizing A with
  | nil => simp [resolventDifferences]
  | cons p l ih =>
    rw [resolventDifferences, List.sum_cons, ih, sub_add_sub_cancel, List.sum_cons,
      smul_add, add_assoc]

theorem length_resolventDifferences (c : ℝ) (A : ComplexMatrix d) (L : List (ComplexMatrix d)) :
    (resolventDifferences c A L).length = L.length := by
  induction L generalizing A with
  | nil => rfl
  | cons p l ih => simp [resolventDifferences, ih]

theorem getElem_resolventDifferences (c : ℝ) (A : ComplexMatrix d) (L : List (ComplexMatrix d))
    (i : ℕ) (hi : i < L.length) :
    (resolventDifferences c A L)[i]'(by rwa [length_resolventDifferences]) =
      resolvent (A + c • (L.take i).sum) - resolvent (A + c • (L.take (i + 1)).sum) := by
  induction L generalizing A i with
  | nil => simp at hi
  | cons p l ih =>
    cases i with
    | zero => simp [resolventDifferences]
    | succ i =>
      simp only [resolventDifferences, List.getElem_cons_succ, List.take_succ_cons,
        List.sum_cons, smul_add, ← add_assoc]
      exact ih _ _ (by simpa using hi)

theorem posSemidef_resolventDifferences (ha : A.PosSemidef) (hc : 0 ≤ c)
    (h : IsProjectionList L) : ∀ X ∈ resolventDifferences c A L, X.PosSemidef := by
  induction L generalizing A with
  | nil => simp [resolventDifferences]
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hb := (projection_posSemidef hp.1 hp.2).smul hc
    intro X hx
    rw [resolventDifferences, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact resolvent_antitone ha hb
    exact ih (ha.add hb) (fun q hq => h q (List.mem_cons_of_mem _ hq)) X hx

theorem resolventDifferences_commutator (ha : A.PosSemidef) (hc : 0 ≤ c)
    (h : IsProjectionList L) (u : ComplexMatrix d) :
    let E := fun x => ‖matrixVector (u * x - x * u)‖ ^ 2
    ((resolventDifferences c A L).map E).sum ≤ commutatorForm A u + 2 * c * (L.map E).sum := by
  induction L generalizing A with
  | nil => simpa [resolventDifferences] using commutatorForm_nonneg ha u
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hb := (projection_posSemidef hp.1 hp.2).smul hc
    have hu := ih (ha.add hb) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ht := commutatorForm_difference ha hp.1 hp.2 hc u
    dsimp only at hu ht ⊢
    rw [resolventDifferences, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    linarith only [hu, ht]

theorem energy_resolventDifferences {G : Type} (S : Finset G) (U : G → UnitaryMatrix d)
    (hc : 0 ≤ c) (h : IsProjectionList L) :
    ((resolventDifferences c 0 L).map (commutatorEnergy S U)).sum ≤
      2 * c * (L.map (commutatorEnergy S U)).sum := by
  let F (a : G) (p : ComplexMatrix d) :=
    ‖matrixVector ((U a).val * p - p * (U a).val)‖ ^ 2
  have he (l : List (ComplexMatrix d)) :
      (l.map (commutatorEnergy S U)).sum =
        (∑ g ∈ S, (l.map (F g)).sum) / (4 * S.card) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
      rfl
  rw [he, he, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  have ht := resolventDifferences_commutator Matrix.PosSemidef.zero hc h (U a).val
  simpa only [commutatorForm, traceForm, mul_zero, zero_mul, sub_self, normalizedTrace,
    Matrix.trace_zero, Complex.zero_re, zero_div, zero_add] using ht

end

end B0191
