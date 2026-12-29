module

public import B0180.Ram.Logic

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {A M base : ℕ}

def Statement.writesArray (j : ℕ) : Statement → Bool
  | .skip => false
  | .write j' _ _ => j' == j
  | .writeMemory _ _ => false
  | .seq a b => a.writesArray j || b.writesArray j
  | .ite _ a b => a.writesArray j || b.writesArray j
  | .loop _ a => a.writesArray j

def Statement.writesMemory : Statement → Bool
  | .skip => false
  | .write _ _ _ => false
  | .writeMemory _ _ => true
  | .seq a b => a.writesMemory || b.writesMemory
  | .ite _ a b => a.writesMemory || b.writesMemory
  | .loop _ a => a.writesMemory

theorem BigStep.arrays_eq {s : Statement} {σ σ' : State} {k : ℕ}
    (h : BigStep A M base s σ k σ') (j : ℕ) (hj : s.writesArray j = false) :
    σ'.arrays j = σ.arrays j := by
  induction h with
  | skip => rfl
  | write =>
    simp only [Statement.writesArray, beq_eq_false_iff_ne] at hj
    exact Function.update_of_ne (Ne.symm hj) _ _
  | writeMemory => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Statement.writesArray, Bool.or_eq_false_iff] at hj
    rw [ih₂ hj.2, ih₁ hj.1]
  | iteTrue _ _ _ _ ih =>
    simp only [Statement.writesArray, Bool.or_eq_false_iff] at hj
    exact ih hj.1
  | iteFalse _ _ _ ih =>
    simp only [Statement.writesArray, Bool.or_eq_false_iff] at hj
    exact ih hj.2
  | loopExit => rfl
  | loopStep _ _ _ _ _ ih₁ ih₂ =>
    rw [ih₂ hj, ih₁ (by simpa [Statement.writesArray] using hj)]

theorem BigStep.memory_eq {s : Statement} {σ σ' : State} {k : ℕ}
    (h : BigStep A M base s σ k σ') (hm : s.writesMemory = false) : σ'.memory = σ.memory := by
  induction h with
  | skip => rfl
  | write => rfl
  | writeMemory => simp [Statement.writesMemory] at hm
  | seq _ _ ih₁ ih₂ =>
    simp only [Statement.writesMemory, Bool.or_eq_false_iff] at hm
    rw [ih₂ hm.2, ih₁ hm.1]
  | iteTrue _ _ _ _ ih =>
    simp only [Statement.writesMemory, Bool.or_eq_false_iff] at hm
    exact ih hm.1
  | iteFalse _ _ _ ih =>
    simp only [Statement.writesMemory, Bool.or_eq_false_iff] at hm
    exact ih hm.2
  | loopExit => rfl
  | loopStep _ _ _ _ _ ih₁ ih₂ =>
    rw [ih₂ hm, ih₁ (by simpa [Statement.writesMemory] using hm)]

theorem Spec.frame {s : Statement} {P Q R : State → Prop} {T : ℕ} (h : Spec A M base s P Q T)
    (hR : ∀ σ k σ', BigStep A M base s σ k σ' → R σ → R σ') :
    Spec A M base s (fun σ => P σ ∧ R σ) (fun σ => Q σ ∧ R σ) T := by
  rintro σ ⟨hP, hRσ⟩
  obtain ⟨k, σ', hk, hkT, hQ⟩ := h σ hP
  exact ⟨k, σ', hk, hkT, hQ, hR σ k σ' hk hRσ⟩

end B0180.Ram
