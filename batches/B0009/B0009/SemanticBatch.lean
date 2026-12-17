module

public import B0009.RepeatedTime
public import B0009.ProjectionLimits

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def Built (Q : BlockCNF) (k s : Nat) (D : Family) (l : Nat)
    (rule : Family → Formula → Prop := Semantic) : Prop :=
  ∃ d t, Source Q k s rule ∅ D d t ∧ t ≤ l

variable {Q : BlockCNF} {k s l n : Nat} {D E : Family} {rule : Family → Formula → Prop}

theorem _root_.B0009.Statements.Within.subset (h : Within k s D) (sub : E ⊆ D) : Within k s E :=
  ⟨(card_le_card sub).trans h.1, fun v hv => h.2 v (sub hv)⟩

theorem Built.empty : Built Q k s ∅ 0 rule :=
  ⟨0, 0, .idle (by simp [Within]), le_rfl⟩

theorem Built.mono (h : Built Q k s D l rule) (le : l ≤ n) : Built Q k s D n rule := by
  obtain ⟨u, v, run, price⟩ := h
  exact ⟨u, v, run, price.trans le⟩

theorem Built.add_with (h : Built Q k s D l rule) (valid : Within k s (D ∪ E))
    (lift : ∀ {D D' X}, D ⊆ D' → rule D X → rule D' X)
    (ok : ∀ X ∈ E, X ∈ Q.image asDNF ∨ rule D X) :
    Built Q k s (D ∪ E) (l + E.card) rule := by
  induction E using Finset.induction_on with
  | empty => simpa
  | @insert X E fresh ih =>
    rw [union_insert] at valid ⊢
    obtain ⟨u, v, path, le⟩ := ih (valid.subset (subset_insert ..))
      (fun Z hz => ok Z (mem_insert_of_mem hz))
    rw [card_insert_of_notMem fresh, ← Nat.add_assoc]
    rcases ok X (mem_insert_self ..) with ax | sem
    · exact ⟨_, _, path.next (.load ax) valid, Nat.succ_le_succ le⟩
    · have step : rule (D ∪ E) X := lift subset_union_left sem
      exact ⟨_, _, path.next (.infer step) valid, Nat.succ_le_succ le⟩

theorem Built.erase (h : Built Q k s D l rule) (sub : E ⊆ D) : Built Q k s E l rule := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases same : E = D
    · exact same.symm ▸ h
    obtain ⟨v, hv, miss⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, same⟩)
    obtain ⟨u, t, run, le⟩ := h
    exact ih _ (erase_ssubset hv)
      ⟨_, _, run.next (.drop hv) (Within.subset run.last (erase_subset ..)), le⟩
      (fun _ hx => mem_erase.mpr ⟨fun e => miss (e ▸ hx), sub hx⟩)

theorem Built.refute (h : Built Q k s D l rule) (done : (∅ : Formula) ∈ D) :
    ∃ u v, Refutes Q k s rule u v ∧ v ≤ l := by
  obtain ⟨u, v, path, le⟩ := h
  exact ⟨u, v, ⟨D, path, done⟩, le⟩

def Narrow (k : Nat) (X : Family) : Prop := ∀ d ∈ X, ∀ t ∈ d, t.card ≤ k

theorem narrow_axioms (hk : 0 < k) (F : BlockCNF) : Narrow k (F.image asDNF) := by
  intro d hd t ht
  obtain ⟨C, _, rfl⟩ := mem_image.mp hd
  obtain ⟨x, _, rfl⟩ := mem_image.mp ht
  exact (card_singleton _).le.trans hk

end B0009.Resolution
