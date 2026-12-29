module

public import B0179.Machine.Assignment

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

theorem bounds {i : Fin n} {r : Row} (hr : r ≠ .unused) (h : (A.read i).row = r) :
    (A.read i).time ≤ limit m t r ∧ (A.read i).offset < d.count (A.read i).time r := by
  have H := A.valid i (by rw [h]; exact hr)
  unfold Valid at H
  rwa [h] at H

theorem read_input (s : Fin 32) {i : Fin n} (hi : A.continuing i) :
    A.read (A.write (A.inputTarget s i)) = A.inputTarget s i := by
  have h := (A.bounds (by decide : Row.input ≠ .unused) hi.1).2
  apply A.right
  refine ⟨hi.2, ?_⟩
  simp only [inputTarget, count, pow_succ', mul_assoc] at h ⊢
  omega

theorem read_entry {i : Fin n} (hi : A.block .input m i) :
    A.read (A.write (A.entryTarget i)) = A.entryTarget i := by
  have h := (A.bounds (by decide : Row.input ≠ .unused) hi.1).2
  apply A.right
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [entryTarget, count, ↓reduceIte, d.entry, hi.2] at h ⊢
  exact h

theorem input_inj (s u : Fin 32) (i j : Fin n) (hi : A.continuing i) (hj : A.continuing j)
    (h : A.write (A.inputTarget s i) = A.write (A.inputTarget u j)) : s = u ∧ i = j := by
  have he := congrArg A.read h
  rw [A.read_input s hi, A.read_input u hj] at he
  simp only [inputTarget, Cell.mk.injEq] at he
  refine ⟨by omega, A.read_inj (by rw [hi.1]; simp) ?_⟩
  exact Cell.ext (hi.1.trans hj.1.symm) (by omega) (by omega)

theorem entry_inj (i j : Fin n) (hi : A.block .input m i) (hj : A.block .input m j)
    (h : A.write (A.entryTarget i) = A.write (A.entryTarget j)) : i = j := by
  have he := congrArg A.read h
  rw [A.read_entry hi, A.read_entry hj] at he
  have ho := congrArg Cell.offset he
  exact A.read_inj (by rw [hi.1]; simp) (Cell.ext (hi.1.trans hj.1.symm)
    (hi.2.trans hj.2.symm) ho)

theorem input_partition (i : Fin n) :
    A.row .input i ↔ A.continuing i ∨ A.block .input m i := by
  constructor
  · intro h
    have H : (A.read i).time ≤ m := (A.bounds (by decide : Row.input ≠ .unused) h).1
    exact H.lt_or_eq.imp (fun a => ⟨h, a⟩) (fun a => ⟨h, a⟩)
  · exact Or.rec (fun h => h.1) (fun h => h.1)

variable (F : Type u) [Field F]

theorem input_support (s : Fin 32) :
    A.inputMatrix F s =
      projection F (A.row .input) * A.inputMatrix F s * projection F A.continuing := by
  refine injection_support F (fun i hi => ⟨hi, ?_⟩)
  rw [row, A.read_input s hi]
  rfl

theorem input_inverse (s u : Fin 32) :
    (A.inputMatrix F s)ᵀ * A.inputMatrix F u =
      if s = u then projection F A.continuing else 0 :=
  inverse_product F (fun _ => A.continuing) (fun l i => A.write (A.inputTarget l i))
    A.input_inj s u

theorem input_shift [CharZero F] (hk : 0 < M.counters) (s : Fin 32) :
    powers F (A.value ⟨0, hk⟩) * A.inputMatrix F s =
      A.inputMatrix F s * constant F 2 * powers F (A.value ⟨0, hk⟩) := by
  apply injection_shift F Shift.up _ (by simp)
  intro i hi
  have hr : (A.read i).row = .input := hi.1
  simp only [value, A.read_input s hi]
  simp [inputTarget, hr, Shift.apply]

theorem entry_support :
    A.entryMatrix F = projection F (A.region 0 M.start) * A.entryMatrix F *
      projection F (A.block .input m) := by
  refine injection_support F (fun i hi => ⟨hi, ?_⟩)
  rw [region, A.read_entry hi]
  exact ⟨rfl, rfl⟩

theorem entry_inverse :
    (A.entryMatrix F)ᵀ * A.entryMatrix F = projection F (A.block .input m) := by
  have H := inverse_product F (fun _ : Unit => A.block .input m)
    (fun _ i => A.write (A.entryTarget i))
    (fun _ _ i j hi hj h => ⟨Subsingleton.elim _ _, A.entry_inj i j hi hj h⟩) () ()
  simpa only [↓reduceIte, entryMatrix] using H

theorem entry_counter (j : Fin M.counters) :
    powers F (A.value j) * A.entryMatrix F =
      if j.val = 0 then A.entryMatrix F * powers F (A.value j) else A.entryMatrix F := by
  split
  · next hj =>
    apply injection_diagonal
    intro i hi
    simp only [value, A.read_entry hi]
    simp [entryTarget, config, initial, hi.1, hi.2, hj]
  · next hj =>
    have H : powers F (A.value j) * A.entryMatrix F =
        A.entryMatrix F * diagonal (fun _ => 1) := by
      apply injection_diagonal
      intro i hi
      simp only [value, A.read_entry hi]
      simp [entryTarget, config, initial, hj]
    simpa using H

end Multiplicity.Layout

end B0179.Machine
