module

public import B0064.Statements.Main
public import B0040.Basic.LinSys
public import B0040.CubeSystem.Solutions

@[expose] public section

namespace B0064

open B0040

section Cast

variable {m : ℕ}

theorem natCast_ne_zero_of_lt {a : ℕ} (h0 : 0 < a) (h : a < m) : (a : ZMod m) ≠ 0 := by
  intro e
  have := ZMod.val_natCast_of_lt h
  rw [e, ZMod.val_zero] at this
  omega

theorem one_ne_zero_of_two_le (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have := natCast_ne_zero_of_lt (m := m) (a := 1) one_pos (by omega)
  rwa [Nat.cast_one] at this

theorem val_neg_natCast {a : ℕ} (h0 : 0 < a) (h : a < m) : (-(a : ZMod m)).val = m - a := by
  have : NeZero m := ⟨by omega⟩
  rw [ZMod.neg_val, ite_eq_right (natCast_ne_zero_of_lt h0 h), ZMod.val_natCast_of_lt h]

end Cast

theorem consPositions_nodup {V : Type} {r : ℕ} (c : LinCons V r) : (consPositions c).Nodup := by
  cases c <;> simp [consPositions]

section Rows

variable {r p m : ℕ} {L : LinList r} {S : LinSys p}

theorem liftRow_normal (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r) (ρ : LiftRow L S) :
    ((liftRow m ρ).map Prod.fst).Nodup ∧ ∀ x ∈ liftRow m ρ, x.2 ≠ 0 := by
  have hpm : p < m := by rw [hm]; nlinarith
  have hrm : r < m := by rw [hm]; nlinarith
  have h1 : (1 : ZMod m) ≠ 0 := one_ne_zero_of_two_le (by omega)
  have h2 : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h1
  have hpz : (p : ZMod m) ≠ 0 := natCast_ne_zero_of_lt (by omega) hpm
  have hrz : (r : ZMod m) ≠ 0 := natCast_ne_zero_of_lt (by omega) hrm
  have : NeZero p := ⟨by omega⟩
  cases ρ with
  | cons i =>
    refine ⟨?_, ?_⟩
    · rw [liftRow, List.map_map]
      exact (consPositions_nodup _).map fun a b e => by simpa using e
    · intro x hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      exact h1
  | occ i k => exact ⟨by simp [liftRow], by simp [liftRow, h1, h2]⟩
  | var v => exact ⟨by simp [liftRow], by simp [liftRow, hrz, h2]⟩
  | root => exact ⟨by simp [liftRow], by simp [liftRow, h1]⟩
  | copyPow d v => exact ⟨by simp [liftRow], by simp [liftRow, hpz]⟩
  | auxPow d => exact ⟨by simp [liftRow], by simp [liftRow, hpz]⟩
  | link d v => exact ⟨by simp [liftRow], by simp [liftRow, h1, h2]⟩
  | copyRow d ρ =>
    have hnd : (((S.row ρ).map fun x => (LiftVar.copy (L := L) d x.1, (x.2.val : ZMod m))).map
        Prod.fst).Nodup := by
      rw [List.map_map]
      have e : (Prod.fst ∘ fun x : S.V × ZMod p => (LiftVar.copy (L := L) d x.1,
          (x.2.val : ZMod m))) = (LiftVar.copy d) ∘ Prod.fst := rfl
      rw [e, ← List.map_map]
      exact (S.nodup ρ).map fun a b e => by simpa using e
    have hval : ∀ x ∈ S.row ρ, ((x.2.val : ℕ) : ZMod m) ≠ 0 := fun x hx =>
      natCast_ne_zero_of_lt (Nat.pos_of_ne_zero fun e => S.ne_zero ρ x hx
        ((ZMod.val_eq_zero _).mp e)) ((ZMod.val_lt _).trans hpm)
    by_cases hb : S.rhs ρ = 0
    · simp only [liftRow, hb, ite_true, List.append_nil]
      refine ⟨hnd, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hval y hy
    · simp only [liftRow, hb, ite_false]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.map_append]
        refine hnd.append (by simp) ?_
        simp
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hval y hy
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact neg_ne_zero.mpr (natCast_ne_zero_of_lt
            (Nat.pos_of_ne_zero fun e => hb ((ZMod.val_eq_zero _).mp e))
            ((ZMod.val_lt _).trans hpm))

theorem liftSystem_row (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r) (ρ : LiftRow L S) :
    (liftSystem m L S).row ρ = liftRow m ρ :=
  ofRaw_row (liftRow_normal hp hr hm ρ).1 (liftRow_normal hp hr hm ρ).2

theorem liftRhs_cons_val (hr : 2 ≤ r) (hrm : r < m) (i : Fin L.cons.length) :
    (liftRhs (S := S) m (.cons i)).val = (L.cons[i].rhs).toNat := by
  show ((L.cons[i].rhs : ℤ) : ZMod m).val = _
  cases L.cons[i] with
  | zero x => simp [LinCons.rhs]
  | tri x y z c =>
    have : NeZero r := ⟨by omega⟩
    simp only [LinCons.rhs, Int.cast_natCast, Int.toNat_natCast]
    exact ZMod.val_natCast_of_lt ((ZMod.val_lt c).trans hrm)

end Rows

end B0064
