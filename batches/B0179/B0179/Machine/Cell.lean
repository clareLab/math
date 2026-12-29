module

public import B0179.Machine.Binary

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

inductive Row where
  | input
  | output
  | merge
  | state (s : Fin 2)
  | unused
  deriving DecidableEq, Fintype

@[ext]
structure Cell where
  row : Row
  time : ℕ
  offset : ℕ
  deriving DecidableEq

namespace Multiplicity

variable {M : Machine} {m t n : ℕ} {β : ℝ} (d : Multiplicity M m t β)

def count (j : ℕ) : Row → ℕ
  | .input => 32 ^ j * d.start
  | .output => 32 ^ j * d.result
  | .merge => 32 * (32 ^ j * d.result)
  | .state s => if s = 0 then d.primary j else d.secondary j
  | .unused => 0

def limit (m t : ℕ) : Row → ℕ
  | .state _ => t
  | _ => m

def Valid (c : Cell) := c.time ≤ limit m t c.row ∧ c.offset < d.count c.time c.row

structure Layout (n : ℕ) where
  read : Fin n → Cell
  write : Cell → Fin n
  valid : ∀ i, (read i).row ≠ .unused → d.Valid (read i)
  left : ∀ i, (read i).row ≠ .unused → write (read i) = i
  right : ∀ c, d.Valid c → read (write c) = c

abbrev Address :=
  Σ r : Row, Σ j : Fin (limit m t r + 1), Fin (d.count j.val r)

def cell (a : d.Address) : Cell := ⟨a.1, a.2.1.val, a.2.2.val⟩

def address (c : Cell) (hc : d.Valid c) : d.Address :=
  ⟨c.row, ⟨c.time, Nat.lt_succ_of_le hc.1⟩, ⟨c.offset, hc.2⟩⟩

theorem cell_valid (a : d.Address) : d.Valid (d.cell a) :=
  ⟨Nat.le_of_lt_succ a.2.1.isLt, a.2.2.isLt⟩

theorem exists_layout : ∃ n, Nonempty (Binary.Clock n) ∧ Nonempty (d.Layout n) := by
  classical
  let k := Fintype.card d.Address
  let n := 2 ^ k * 2
  have hn : k < n := by
    have := Nat.lt_two_pow_self (n := k)
    unfold n
    omega
  let e : d.Address ≃ Fin k := Fintype.equivFin _
  let read (i : Fin n) : Cell :=
    if h : i.val < k then d.cell (e.symm ⟨i.val, h⟩) else ⟨.unused, 0, 0⟩
  let write (c : Cell) : Fin n :=
    if h : d.Valid c then (e (d.address c h)).castLE hn.le else ⟨k, hn⟩
  refine ⟨n, ⟨⟨k, rfl⟩⟩, ⟨⟨read, write, ?_, ?_, ?_⟩⟩⟩
  · intro i
    unfold read
    split
    · exact fun _ => cell_valid _ _
    · simp
  · intro i
    unfold read
    split
    · next hi =>
      intro _
      let a := e.symm ⟨i.val, hi⟩
      change write (d.cell a) = i
      have ha : d.address (d.cell a) (d.cell_valid a) = a := rfl
      simp only [write, cell_valid, ↓reduceDIte, ha]
      apply Fin.ext
      simp [a]
    · simp
  · intro c hc
    simp only [read, write, hc, ↓reduceDIte, Fin.val_castLE, Fin.isLt]
    change d.cell (e.symm (e (d.address c hc))) = _
    rw [Equiv.symm_apply_apply]
    rfl

namespace Layout

variable {d} (A : d.Layout n)

theorem read_inj {i j : Fin n} (hi : (A.read i).row ≠ .unused)
    (h : A.read i = A.read j) : i = j := by
  have hj : (A.read j).row ≠ .unused := by rwa [← h]
  exact (A.left i hi).symm.trans ((congrArg A.write h).trans (A.left j hj))

def block (r : Row) (j : ℕ) (i : Fin n) : Prop :=
  (A.read i).row = r ∧ (A.read i).time = j

def blockEquiv (r : Row) (hr : r ≠ .unused) (j : ℕ) (hj : j ≤ limit m t r) :
    Fin (d.count j r) ≃ {i // A.block r j i} where
  toFun x := ⟨A.write ⟨r, j, x.val⟩, by
    have hv : d.Valid ⟨r, j, x.val⟩ := ⟨hj, x.isLt⟩
    simp [block, A.right _ hv]⟩
  invFun i := ⟨(A.read i.val).offset, by
    have hi : (A.read i.val).row ≠ .unused := by rw [i.property.1]; exact hr
    have h := (A.valid _ hi).2
    rwa [i.property.1, i.property.2] at h⟩
  left_inv x := by
    have hv : d.Valid ⟨r, j, x.val⟩ := ⟨hj, x.isLt⟩
    apply Fin.ext
    simp [A.right _ hv]
  right_inv i := by
    have hi : (A.read i.val).row ≠ .unused := by rw [i.property.1]; exact hr
    apply Subtype.ext
    change A.write ⟨r, j, (A.read i.val).offset⟩ = i.val
    have h : (⟨r, j, (A.read i.val).offset⟩ : Cell) = A.read i.val :=
      Cell.ext i.property.1.symm i.property.2.symm rfl
    rw [h, A.left _ hi]

end Layout

end Multiplicity

end B0179.Machine
