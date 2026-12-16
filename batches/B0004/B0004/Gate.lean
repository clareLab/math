import B0004.Local

namespace B0004

open Finset Statements

def par3 (f : Fin 3 → Bool) : Bool := f 0 ^^ f 1 ^^ f 2

def gv (z : Fin 9 → Bool) (j m : Fin 3) : Bool :=
  z ⟨3 * j + m, by have := j.isLt; have := m.isLt; omega⟩

abbrev ClauseOK (z : Fin 9 → Bool) (j : Fin 3) : Prop :=
  (gv z j 0 = true ∨ gv z j 1 = false ∨ gv z j 2 = true) ∧
    (gv z j 0 = false ∨ gv z j 1 = true ∨ gv z j 2 = true)

abbrev GateLocal (z : Fin 9 → Bool) (d l : Bool) : Prop :=
  (∀ j, par3 (gv z j) = d) ∧ par3 (fun j => gv z j 2) = (d ^^ l) ∧ ∀ j, ClauseOK z j

abbrev Kern (δ : Fin 9 → Bool) : Prop :=
  (∀ j : Fin 3, par3 (gv δ j) = false) ∧ par3 (fun j => gv δ j 2) = false

lemma kern_exists (a b : Fin 9) :
    ∃ δ : Fin 9 → Bool, Kern δ ∧ δ a = true ∧ (b ≠ a → δ b = false) := by
  obtain ⟨m, -, h⟩ : ∃ m ∈ [3, 24, 192, 54, 390, 432, 53, 389, 46, 424, 326, 368],
      Kern (fun k => m.testBit k) ∧ m.testBit a = true ∧ (b ≠ a → m.testBit b = false) := by
    revert a b; decide
  exact ⟨_, h⟩

lemma even_clauses (r s w : Bool) (h : (r ^^ s ^^ w) = false) :
    (r = true ∨ s = false ∨ w = true) ∧ (r = false ∨ s = true ∨ w = true) := by
  revert r s w; decide

lemma par3_xor (f g : Fin 3 → Bool) : par3 (fun m => f m ^^ g m) = (par3 f ^^ par3 g) := by
  simp [par3, Bool.xor_left_comm]

lemma gateLocal_flip {z δ : Fin 9 → Bool} {l : Bool} (hz : GateLocal z false l) (hδ : Kern δ) :
    GateLocal (fun k => z k ^^ δ k) false l := by
  have e1 : ∀ j, par3 (gv (fun k => z k ^^ δ k) j) = false := fun j =>
    (par3_xor (gv z j) (gv δ j)).trans (by rw [hz.1 j, hδ.1 j]; rfl)
  exact ⟨e1, (par3_xor (fun j => gv z j 2) (fun j => gv δ j 2)).trans (by
    rw [hz.2.1, hδ.2]; cases l <;> rfl), fun j => even_clauses _ _ _ (e1 j)⟩

lemma gateLocal_true_true (z : Fin 9 → Bool) : ¬ GateLocal z true true := by
  revert z; decide +kernel

noncomputable def cnt (d l : Bool) : ℕ := (univ.filter fun z : Fin 9 → Bool => GateLocal z d l).card

lemma cnt_false (l : Bool) : cnt false l = cnt false false := by revert l; decide

lemma cnt_true_true : cnt true true = 0 := by decide +kernel

lemma cnt_false_pos : 0 < cnt false false := by decide

lemma cnt_true_false_pos : 0 < cnt true false := by decide

noncomputable def pcnt (b : Bool) : ℕ := (univ.filter fun f : Fin 3 → Bool => par3 f = b).card

lemma pcnt_eq (b : Bool) : pcnt b = pcnt false := by revert b; decide

lemma pcnt_pos : 0 < pcnt false := by decide

end B0004
