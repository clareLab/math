module

public import B0179.Gate.Basic

@[expose] public noncomputable section

namespace B0179

open B0177

open RankProfile

namespace Circuit

variable (C : Circuit) {h : Profile C.size}

theorem evaluate_defect_eq (h : Profile C.size) :
    evaluate C.defect h = evaluate C.axisDefect h +
      (∑ a, ∑ p, evaluate (C.graphDefect p a) h) + (∑ p, evaluate (C.identityDefect p) h) +
      (∑ g, evaluate (C.productDefect (C.mulGate g).1 (C.mulGate g).2.1 (C.mulGate g).2.2) h) +
      (∑ a, (evaluate (C.productDefect a C.one a) h + evaluate (C.productDefect C.one a a) h)) +
      (∑ g, evaluate (C.adderDefect g) h) := by
  simp only [defect, evaluate_add, evaluate_sum]

variable {C}

theorem condForm_nonneg (hp : IsPolymatroid h) (S T : Finset C.Label) :
    0 ≤ evaluate (C.condForm S T) h := IsPolymatroid.conditional_nonneg hp _ _

theorem mutualForm_nonneg (hp : IsPolymatroid h) (S T : Finset C.Label) :
    0 ≤ evaluate (C.mutualForm S T) h := IsPolymatroid.mutualInfo_nonneg hp _ _

theorem complementForm_nonneg (hp : IsPolymatroid h) (X Z E : Finset C.Label) :
    0 ≤ evaluate (C.complementForm X Z E) h := IsPolymatroid.complement_nonneg hp _ _ _

theorem adderDefect_eq (g : Fin C.addGates) (h : Profile C.size) :
    evaluate (C.adderDefect g) h =
      evaluate (C.complementForm {C.adder g} Finset.univ {C.axis 1, C.axis 2}) h +
      evaluate (C.condForm {C.adder g} {C.graph 0 (C.addGate g).1, C.axis 2}) h +
      evaluate (C.condForm {C.adder g} {C.graph 2 (C.addGate g).2.1, C.axis 1}) h +
      evaluate (C.condForm {C.adder g} {C.graph 2 (C.addGate g).2.2, C.graph 1 C.one}) h := by
  simp only [adderDefect, evaluate_add]

theorem axisDefect_eq (h : Profile C.size) :
    evaluate C.axisDefect h = evaluate (C.mutualForm {C.axis 0} {C.axis 1}) h +
      evaluate (C.mutualForm {C.axis 0, C.axis 1} {C.axis 2}) h +
      evaluate (C.condForm Finset.univ {C.axis 0, C.axis 1, C.axis 2}) h := by
  simp only [axisDefect, evaluate_add]

theorem defect_parts_nonneg (hp : IsPolymatroid h) :
    0 ≤ evaluate C.axisDefect h ∧ (∀ p a, 0 ≤ evaluate (C.graphDefect p a) h) ∧
      (∀ p, 0 ≤ evaluate (C.identityDefect p) h) ∧
      (∀ a b c, 0 ≤ evaluate (C.productDefect a b c) h) ∧
      ∀ g, 0 ≤ evaluate (C.adderDefect g) h := by
  refine ⟨?_, fun p a => complementForm_nonneg hp _ _ _, fun p => complementForm_nonneg hp _ _ _,
    fun a b c => condForm_nonneg hp _ _, fun g => ?_⟩
  · rw [axisDefect_eq]
    linarith [mutualForm_nonneg hp {C.axis 0} {C.axis 1},
      mutualForm_nonneg hp {C.axis 0, C.axis 1} {C.axis 2},
      condForm_nonneg hp Finset.univ {C.axis 0, C.axis 1, C.axis 2}]
  · rw [adderDefect_eq]
    linarith [complementForm_nonneg hp {C.adder g} Finset.univ {C.axis 1, C.axis 2},
      condForm_nonneg hp {C.adder g} {C.graph 0 (C.addGate g).1, C.axis 2},
      condForm_nonneg hp {C.adder g} {C.graph 2 (C.addGate g).2.1, C.axis 1},
      condForm_nonneg hp {C.adder g} {C.graph 2 (C.addGate g).2.2, C.graph 1 C.one}]

theorem defect_parts_le (hp : IsPolymatroid h) :
    evaluate C.axisDefect h ≤ evaluate C.defect h ∧
      (∀ p a, evaluate (C.graphDefect p a) h ≤ evaluate C.defect h) ∧
      (∀ p, evaluate (C.identityDefect p) h ≤ evaluate C.defect h) ∧
      (∀ g, evaluate (C.productDefect (C.mulGate g).1 (C.mulGate g).2.1 (C.mulGate g).2.2) h ≤
        evaluate C.defect h) ∧
      (∀ a, evaluate (C.productDefect a C.one a) h ≤ evaluate C.defect h) ∧
      (∀ a, evaluate (C.productDefect C.one a a) h ≤ evaluate C.defect h) ∧
      ∀ g, evaluate (C.adderDefect g) h ≤ evaluate C.defect h := by
  obtain ⟨n₀, n₁, n₂, n₃, n₄⟩ := defect_parts_nonneg (C := C) hp
  have s₁ : 0 ≤ ∑ a, ∑ p, evaluate (C.graphDefect p a) h :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun p _ => n₁ p a
  have s₂ : 0 ≤ ∑ p, evaluate (C.identityDefect p) h := Finset.sum_nonneg fun p _ => n₂ p
  have s₃ : 0 ≤ ∑ g, evaluate (C.productDefect (C.mulGate g).1 (C.mulGate g).2.1
      (C.mulGate g).2.2) h := Finset.sum_nonneg fun g _ => n₃ _ _ _
  have s₄ : 0 ≤ ∑ a, (evaluate (C.productDefect a C.one a) h +
      evaluate (C.productDefect C.one a a) h) :=
    Finset.sum_nonneg fun a _ => add_nonneg (n₃ _ _ _) (n₃ _ _ _)
  have s₅ : 0 ≤ ∑ g, evaluate (C.adderDefect g) h := Finset.sum_nonneg fun g _ => n₄ g
  have e := evaluate_defect_eq C h
  refine ⟨by linarith, fun p a => ?_, fun p => ?_, fun g => ?_, fun a => ?_, fun a => ?_,
    fun g => ?_⟩
  · have t₁ := Finset.single_le_sum (f := fun p => evaluate (C.graphDefect p a) h)
      (fun p _ => n₁ p a) (Finset.mem_univ p)
    have t₂ := Finset.single_le_sum (f := fun a => ∑ p, evaluate (C.graphDefect p a) h)
      (fun a _ => Finset.sum_nonneg fun p _ => n₁ p a) (Finset.mem_univ a)
    linarith
  · have t₁ := Finset.single_le_sum (f := fun p => evaluate (C.identityDefect p) h)
      (fun p _ => n₂ p) (Finset.mem_univ p)
    linarith
  · have t₁ := Finset.single_le_sum (f := fun g => evaluate (C.productDefect (C.mulGate g).1
      (C.mulGate g).2.1 (C.mulGate g).2.2) h) (fun g _ => n₃ _ _ _) (Finset.mem_univ g)
    linarith
  · have t₁ := Finset.single_le_sum (f := fun a => evaluate (C.productDefect a C.one a) h +
      evaluate (C.productDefect C.one a a) h)
      (fun a _ => add_nonneg (n₃ _ _ _) (n₃ _ _ _)) (Finset.mem_univ a)
    linarith [n₃ C.one a a]
  · have t₁ := Finset.single_le_sum (f := fun a => evaluate (C.productDefect a C.one a) h +
      evaluate (C.productDefect C.one a a) h)
      (fun a _ => add_nonneg (n₃ _ _ _) (n₃ _ _ _)) (Finset.mem_univ a)
    linarith [n₃ a C.one a]
  · have t₁ := Finset.single_le_sum (f := fun g => evaluate (C.adderDefect g) h)
      (fun g _ => n₄ g) (Finset.mem_univ g)
    linarith

end Circuit

end B0179
