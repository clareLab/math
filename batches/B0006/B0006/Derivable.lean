module

public import B0006.Space

@[expose] public section

namespace B0006
open Finset Statements

def Short (w : Nat) (X : Formula) : Prop :=
  ∃ C : Clause, ProperClause C ∧ C.card ≤ w ∧ X = asDNF C

def Clausal (w : Nat) (D : Family) (X : Formula) := Semantic D X ∧ Short w X

def Derivable (Q : BlockCNF) (k s : Nat) (D : Family) (l : Nat)
    (rule : Family → Formula → Prop) : Prop :=
  ∃ d t, DNFDerivation Q k s rule ∅ D d t ∧ t ≤ l

variable {Q : BlockCNF} {k s l n : Nat} {D E : Family} {rule : Family → Formula → Prop}

theorem Statements.Within.subset (h : Within k s D) (sub : E ⊆ D) : Within k s E :=
  ⟨(card_le_card sub).trans h.1, fun v hv => h.2 v (sub hv)⟩

theorem Derivable.empty : Derivable Q k s ∅ 0 rule :=
  ⟨0, 0, .refl (by simp [Within]), le_rfl⟩

theorem Derivable.mono (h : Derivable Q k s D l rule) (le : l ≤ n) : Derivable Q k s D n rule := by
  obtain ⟨u, v, run, hlen⟩ := h
  exact ⟨u, v, run, hlen.trans le⟩

theorem Derivable.add_with (h : Derivable Q k s D l rule) (valid : Within k s (D ∪ E))
    (lift : ∀ {D D' X}, D ⊆ D' → rule D X → rule D' X)
    (ok : ∀ X ∈ E, X ∈ Q.image asDNF ∨ rule D X) :
    Derivable Q k s (D ∪ E) (l + E.card) rule := by
  induction E using Finset.induction_on with
  | empty => simpa
  | @insert X E fresh ih =>
    rw [union_insert] at valid ⊢
    obtain ⟨u, v, path, le⟩ := ih (valid.subset (subset_insert ..))
      (fun Z hz => ok Z (mem_insert_of_mem hz))
    rw [card_insert_of_notMem fresh, ← Nat.add_assoc]
    rcases ok X (mem_insert_self ..) with ax | sem
    · exact ⟨_, _, path.tail (.download ax) valid, Nat.succ_le_succ le⟩
    · have step : rule (D ∪ E) X := lift subset_union_left sem
      exact ⟨_, _, path.tail (.infer step) valid, Nat.succ_le_succ le⟩

theorem Derivable.erase (h : Derivable Q k s D l rule) (sub : E ⊆ D) :
    Derivable Q k s E l rule := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases same : E = D
    · exact same.symm ▸ h
    obtain ⟨v, hv, miss⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, same⟩)
    obtain ⟨u, t, run, le⟩ := h
    exact ih _ (erase_ssubset hv)
      ⟨_, _, run.tail (.forget hv) (Within.subset run.last (erase_subset ..)), le⟩
      (fun _ hx => mem_erase.mpr ⟨fun e => miss (e ▸ hx), sub hx⟩)

theorem Derivable.refute (h : Derivable Q k s D l rule) (done : (∅ : Formula) ∈ D) :
    ∃ u v, Refutes Q k s rule u v ∧ v ≤ l := by
  obtain ⟨u, v, path, le⟩ := h
  exact ⟨u, v, ⟨D, path, done⟩, le⟩

theorem Derivable.add_clausal {w : Nat} (h : Derivable Q k s D l (Clausal w))
    (valid : Within k s (D ∪ E)) (ok : ∀ X ∈ E, X ∈ Q.image asDNF ∨ Clausal w D X) :
    Derivable Q k s (D ∪ E) (l + E.card) (Clausal w) :=
  h.add_with valid (fun sub sem => ⟨fun a ha => sem.1 a (fun Y hy => ha Y (sub hy)), sem.2⟩) ok

def Narrow (k : Nat) (X : Family) : Prop := ∀ d ∈ X, ∀ t ∈ d, t.card ≤ k

theorem Narrow.union (h : Narrow k D) (g : Narrow k E) : Narrow k (D ∪ E) :=
  fun d hd => (mem_union.mp hd).elim (h d) (g d)

theorem narrow_axioms (hk : 0 < k) (F : BlockCNF) : Narrow k (F.image asDNF) := by
  intro d hd t ht
  obtain ⟨C, _, rfl⟩ := mem_image.mp hd
  obtain ⟨x, _, rfl⟩ := mem_image.mp ht
  exact (card_singleton _).le.trans hk

theorem narrow_false : Narrow k {∅} := by simp [Narrow]

end B0006
