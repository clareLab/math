module

public import B0190.Statements.Pictures
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace B0190

noncomputable section

open Statements

variable {V E : Type*} [Fintype E] [DecidableEq V]

def incidentSum (s : E → Option V) (w : E → ℕ) (v : V) :=
  ∑ e, if s e = some v then w e else 0

theorem incidentSum_add (s : E → Option V) (w z : E → ℕ) (v : V) :
    incidentSum s (w + z) v = incidentSum s w v + incidentSum s z v := by
  simp only [incidentSum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by split <;> simp

theorem incidentSum_single [DecidableEq E] (s : E → Option V) (a : E) (v : V) :
    incidentSum s (fun e => if e = a then 1 else 0) v = if s a = some v then 1 else 0 := by
  unfold incidentSum
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun e _ h => by simp [h]]
  simp

theorem exists_incoming_flow (s t : E → Option V) (h : V → ℕ)
    (ht : ∀ v, ∃ e, t e = some v)
    (hh : ∀ e v w, s e = some v → t e = some w → h v < h w) (a : E) :
    ∃ z : E → ℕ, ∀ v, incidentSum t z v = incidentSum s z v + if s a = some v then 1 else 0 := by
  classical
  suffices he : ∀ v, ∃ z : E → ℕ, ∀ w,
      incidentSum t z w = incidentSum s z w + if v = w then 1 else 0 by
    cases ha : s a with
    | none => exact ⟨0, fun v => by simp [incidentSum]⟩
    | some v => simpa using he v
  intro v
  induction v using WellFounded.induction (measure h).wf with
  | h v ih =>
    obtain ⟨e, he⟩ := ht v
    obtain ⟨z, hz⟩ : ∃ z : E → ℕ, ∀ w, incidentSum t z w =
        incidentSum s z w + if s e = some w then 1 else 0 := by
      cases hu : s e with
      | none => exact ⟨0, fun w => by simp [incidentSum]⟩
      | some u => simpa using ih u (hh e u v hu he)
    refine ⟨z + (fun b => if b = e then 1 else 0), fun w => ?_⟩
    rw [incidentSum_add, incidentSum_add, incidentSum_single, incidentSum_single, hz, he]
    simp

theorem exists_positive_flow [Fintype V] (s t : E → Option V) (h : V → ℕ)
    (hs : ∀ v, ∃ e, s e = some v) (ht : ∀ v, ∃ e, t e = some v)
    (hh : ∀ e v w, s e = some v → t e = some w → h v < h w) :
    ∃ z : E → ℕ, (∀ e, 0 < z e) ∧ ∀ v, incidentSum s z v = incidentSum t z v := by
  classical
  let M := Finset.univ.sup h
  have hr (e v w) (hv : t e = some v) (hw : s e = some w) : M - h v < M - h w := by
    have := hh e w v hw hv
    have hm : h v ≤ M := Finset.le_sup (f := h) (Finset.mem_univ _)
    omega
  choose L hl using exists_incoming_flow s t h ht hh
  choose R hr' using exists_incoming_flow t s (fun v => M - h v) hs hr
  let z := fun a => L a + R a + (fun b => if b = a then 1 else 0)
  have he (a v) : incidentSum s (z a) v = incidentSum t (z a) v := by
    simp only [z, incidentSum_add, incidentSum_single]
    rw [hl, hr']
    omega
  have hsum (u : E → Option V) (v : V) :
      incidentSum u (fun e => ∑ a, z a e) v = ∑ a, incidentSum u (z a) v := by
    unfold incidentSum
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : u e = some v <;> simp [h]
  refine ⟨fun e => ∑ a, z a e, fun e => ?_, fun v => ?_⟩
  · exact lt_of_lt_of_le (show 0 < z e e by simp [z])
      (Finset.single_le_sum (f := fun a => z a e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  · rw [hsum, hsum]
    exact Finset.sum_congr rfl fun a _ => he a v

end

end B0190
