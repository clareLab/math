module

public import B0190.Pictures.Reachability
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace B0190.Statements

noncomputable section

variable {α : Type*} {a b : List α} {g : Geometry}

theorem index_equiv_of_perm (h : a.Perm b) :
    ∃ e : Fin a.length ≃ Fin b.length, ∀ i, b.get (e i) = a.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x a b _ ih =>
    obtain ⟨e, he⟩ := ih
    let f : Fin (a.length + 1) ≃ Fin (b.length + 1) :=
      { toFun := Fin.cases 0 (fun j => (e j).succ)
        invFun := Fin.cases 0 (fun j => (e.symm j).succ)
        left_inv := by intro i; cases i using Fin.cases <;> simp
        right_inv := by intro i; cases i using Fin.cases <;> simp }
    refine ⟨f, ?_⟩
    change ∀ i : Fin (a.length + 1), (x :: b).get (f i) = (x :: a).get i
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact he i
  | swap x y a =>
    let f : Fin (a.length + 2) → Fin (a.length + 2) :=
      Fin.cases (Fin.succ 0) (Fin.cases 0 (fun i => i.succ.succ))
    have hf : Function.Involutive f := by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    refine ⟨⟨f, f, hf, hf⟩, ?_⟩
    change ∀ i : Fin (a.length + 2), (x :: y :: a).get (f i) = (y :: x :: a).get i
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := ih'
    exact ⟨e.trans f, fun i => (hf (e i)).trans (he i)⟩

def cyclicShift (n k : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      have hh : i.val + k ≡ j.val + k [MOD n] := congrArg Fin.val h
      exact Fin.ext ((hh.add_right_cancel' k).eq_of_lt_of_lt i.isLt j.isLt)))

theorem Geometry.Rearranges.exists_equiv (h : g.Rearranges a b) :
    ∃ (e : Fin a.length ≃ Fin b.length) (σ : ℕ → ℕ),
      (∀ i, b.get (e i) = a.get i) ∧ (∀ i, (e i).val = σ i) ∧ g.Allows a.length σ := by
  cases g with
  | planar =>
    change b = a at h
    subst b
    exact ⟨Equiv.refl _, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | braided =>
    obtain ⟨e, he⟩ := index_equiv_of_perm h
    refine ⟨e, fun i => if hi : i < a.length then (e ⟨i, hi⟩).val else 0, he, ?_, trivial⟩
    intro i
    simp [i.isLt]
  | annular =>
    obtain ⟨k, hk⟩ := h.symm
    have hl : a.length = b.length := by simp [hk]
    let e := (cyclicShift a.length k).trans (finCongr hl)
    refine ⟨e, fun i => (i + k) % a.length, ?_, fun _ => rfl, k, fun _ _ => rfl⟩
    intro i
    have ha (j : ℕ) (hj : j < a.length) :
        a[j] = b[(j + k) % b.length]'(Nat.mod_lt _ (by omega)) := by
      subst a
      rw [List.getElem_rotate]
    rw [List.get_eq_getElem, List.get_eq_getElem, ha]
    congr 1
    change (i.val + k) % a.length = _
    exact congrArg (fun n => (i.val + k) % n) hl

end

end B0190.Statements
