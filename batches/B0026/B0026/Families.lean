module

public import B0026.IntervalPartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0026

open Finset

variable {I J X Y : Type*}

def AllNonempty (s : I → Finset X) : Prop := ∀ i, (s i).Nonempty

def total [Fintype I] (s : I → Finset X) : ℕ := ∑ i, (s i).card

abbrev FamPartition (I X : Type*) [Fintype I] (d : ℕ) :=
  IntervalPartition (α := I → Finset X) AllNonempty total d

def MeetsAllBlocks (S : Finset (I × X)) : Prop := ∀ i, ∃ x, (i, x) ∈ S

def RowsNonempty (c : I → J → Finset X) : Prop := ∀ i, ∃ j, (c i j).Nonempty

def partsSize [Fintype I] [Fintype J] (c : I → J → Finset X) : ℕ := ∑ i, ∑ j, (c i j).card

section Sets

variable [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def traces : Finset (I × X) ≃ (I → Finset X) where
  toFun S i := univ.filter fun x => (i, x) ∈ S
  invFun s := univ.filter fun p => p.2 ∈ s p.1
  left_inv S := by ext ⟨i, x⟩; simp
  right_inv s := by funext i; ext x; simp

theorem traces_le_iff (S T : Finset (I × X)) : traces S ≤ traces T ↔ S ≤ T := by
  constructor
  · intro h ⟨i, x⟩ hx
    have := h i (by simpa [traces] using hx)
    simpa [traces] using this
  · intro h i x hx
    simp only [traces, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and] at hx ⊢
    exact h hx

theorem allNonempty_traces (S : Finset (I × X)) : AllNonempty (traces S) ↔ MeetsAllBlocks S := by
  simp [AllNonempty, MeetsAllBlocks, traces, Finset.Nonempty]

theorem total_traces (S : Finset (I × X)) : total (traces S) = S.card := by
  simp only [total, traces, Equiv.coe_fn_mk, card_filter]
  rw [← Fintype.sum_prod_type' (fun i x => if (i, x) ∈ S then 1 else 0)]
  simp

theorem nonempty_traces (S : Finset (I × X)) : S.Nonempty ↔ ∃ i, (traces S i).Nonempty := by
  simp [traces, Finset.Nonempty]

def IntervalPartition.toSets {d : ℕ} (C : FamPartition I X d) :
    IntervalPartition (α := Finset (I × X)) MeetsAllBlocks card d :=
  C.comap traces traces_le_iff allNonempty_traces total_traces

def IntervalPartition.toFam {d : ℕ}
    (C : IntervalPartition (α := Finset (I × X)) MeetsAllBlocks card d) : FamPartition I X d :=
  C.map traces traces_le_iff allNonempty_traces total_traces

end Sets

def reindex {A : Type*} (f : I ≃ J) : (I → A) ≃ (J → A) where
  toFun s j := s (f.symm j)
  invFun t i := t (f i)
  left_inv s := by funext i; simp
  right_inv t := by funext j; simp

def mapValues {A B : Type*} (g : A ≃ B) : (I → A) ≃ (I → B) where
  toFun s i := g (s i)
  invFun t i := g.symm (t i)
  left_inv s := by funext i; simp
  right_inv t := by funext i; simp

def split {A : Type*} : (I ⊕ J → A) ≃ (I → A) × (J → A) where
  toFun s := (fun i => s (Sum.inl i), fun j => s (Sum.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv s := by funext k; cases k <;> rfl
  right_inv p := rfl

variable [Fintype I] {d e : ℕ}

def IntervalPartition.blocks [Fintype J] (C : FamPartition I X d) (f : I ≃ J) :
    FamPartition J X d :=
  C.map (reindex f)
    (fun s t => by
      simp only [reindex, Equiv.coe_fn_mk]
      constructor
      · intro h i
        simpa using h (f i)
      · intro h j
        exact h _)
    (fun s => by
      simp only [AllNonempty, reindex, Equiv.coe_fn_mk]
      constructor
      · intro h i
        simpa using h (f i)
      · intro h j
        exact h _)
    (fun s => by
      simp only [total, reindex, Equiv.coe_fn_mk]
      exact Equiv.sum_comp f.symm (fun i => (s i).card))

def IntervalPartition.points (C : FamPartition I X d) (g : X ≃ Y) : FamPartition I Y d :=
  C.map (mapValues g.finsetCongr)
    (fun s t => by
      simp only [mapValues, Equiv.coe_fn_mk, Equiv.finsetCongr_apply]
      constructor
      · intro h i
        exact (map_subset_map).1 (h i)
      · intro h i
        exact (map_subset_map).2 (h i))
    (fun s => by simp [AllNonempty, mapValues])
    (fun s => by simp [total, mapValues])

def IntervalPartition.sum [Fintype J] (A : FamPartition I X d) (B : FamPartition J X e) :
    FamPartition (I ⊕ J) X (d + e) :=
  (A.prod B).comap split
    (fun s t => by
      simp only [split]
      constructor
      · rintro ⟨h₁, h₂⟩ (i | j)
        · exact h₁ i
        · exact h₂ j
      · intro h
        exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩)
    (fun s => by simp only [AllNonempty, Sum.forall]; exact Iff.rfl)
    (fun s => by simp only [total, Fintype.sum_sum_type]; rfl)

def IntervalPartition.single [Unique I]
    (C : IntervalPartition (α := Finset X) Finset.Nonempty card d) : FamPartition I X d :=
  C.comap (Equiv.funUnique I (Finset X))
    (fun s t => by
      simp only [Equiv.funUnique_apply]
      constructor
      · intro h i
        rw [Unique.eq_default i]
        exact h
      · intro h
        exact h default)
    (fun s => by
      simp only [Equiv.funUnique_apply, AllNonempty]
      constructor
      · intro h i
        rw [Unique.eq_default i]
        exact h
      · intro h
        exact h default)
    (fun s => by simp [total])

def IntervalPartition.pair (A : IntervalPartition (α := Finset X) Finset.Nonempty card d)
    (B : IntervalPartition (α := Finset X) Finset.Nonempty card e) : FamPartition Bool X (d + e) :=
  (A.prod B).comap (Equiv.boolArrowEquivProd (Finset X))
    (fun s t => by
      simp only [Equiv.boolArrowEquivProd_apply, Prod.mk_le_mk]
      constructor
      · rintro ⟨h₁, h₂⟩ (_ | _)
        · exact h₁
        · exact h₂
      · intro h
        exact ⟨h false, h true⟩)
    (fun s => by simp [AllNonempty, Bool.forall_bool])
    (fun s => by simp [total, add_comm])

def IntervalPartition.ofParts [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (C : IntervalPartition (α := I → J → Finset X) RowsNonempty partsSize d) :
    FamPartition I (J × X) d :=
  C.map (mapValues traces.symm)
    (fun s t => by
      simp only [mapValues, Equiv.coe_fn_mk]
      constructor
      · intro h i
        have := h i
        rwa [← traces_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      · intro h i
        rw [← traces_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h i)
    (fun s => by
      simp only [AllNonempty, RowsNonempty, mapValues, Equiv.coe_fn_mk, nonempty_traces,
        Equiv.apply_symm_apply])
    (fun s => by
      simp only [total, partsSize, mapValues, Equiv.coe_fn_mk]
      refine sum_congr rfl fun i _ => ?_
      rw [← total_traces, Equiv.apply_symm_apply, total])

end B0026
