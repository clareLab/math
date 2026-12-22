module

public import B0013.WideInstance
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0013.Wide
open Statements Finset

variable {h m n M : Nat}

theorem clause_bits {N : Nat} {c : Clause} (idx : ∀ l ∈ c, l.1 < N) :
    Bits.width c ≤ 1 + c.length * (2*N+3) := by
  induction c with
  | nil => simp
  | cons l c ih =>
    have lt := idx l (List.mem_cons_self ..)
    have sm : l.1.size ≤ N := Nat.size_le.mpr (lt.trans Nat.lt_two_pow_self)
    have rest := ih (fun i hi => idx i (List.mem_cons_of_mem _ hi))
    rw [Bits.width_cons, Bits.width_pair, Bits.width_nat, Bits.width_bit,
      List.length_cons, Nat.succ_mul c.length]
    omega

theorem formula_bits {d N : Nat} {f : CNF} (width : Width f d) (idx : Indexed f N) :
    Bits.width f ≤ 1 + f.length * (2 + d*(2*N+3)) := by
  induction f with
  | nil => simp
  | cons c f ih =>
    have old := ih (fun i hi => width _ (List.mem_cons_of_mem _ hi))
      (fun i hi => idx _ (List.mem_cons_of_mem _ hi))
    have cap := (clause_bits (idx c (List.mem_cons_self ..))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (width c (List.mem_cons_self ..))) 1)
    rw [Bits.width_cons, List.length_cons, Nat.succ_mul]
    omega

def scale (h : Nat) := (factor h + h + 3)*2^degree h + 1
def bitBound (d B : Nat) := 3*B+1+(1+B*(2+d*(2*B+3)))

theorem dimension (wide : 0 < h) (pos : 0 < M) (n : Nat) :
    let m := side h M
    nvars h m n ≤ scale h * (n+M) ∧ rowCount h m ≤ scale h * (n+M) := by
  intro m
  have sm : 0 < m := side_pos h M
  have a : m^degree h ≤ 2^degree h * M := padding h pos
  have b := dominant wide sm
  have le : m ≤ m^degree h := Nat.le_self_pow (by simp [degree]) _
  have aux : n + (factor h+h+3)*(m^degree h) ≤ scale h * (n+M) := by
    have hle := Nat.mul_le_mul_left (factor h+h+3) a
    unfold scale
    rw [Nat.add_mul _ 1 (n+M), one_mul, Nat.mul_add _ n M]
    rw [← Nat.mul_assoc] at hle
    omega
  constructor
  · rw [nvars_eq]
    refine le_trans ?_ aux
    linarith only [(linear h m sm).trans (Nat.mul_le_mul_left _ le),
      Nat.mul_le_mul_left h b, Nat.zero_le (m^degree h)]
  exact (rowCount_le wide sm).trans ((Nat.le_add_left _ n).trans aux)

theorem width_toInstance_le [NeZero M] (wide : 0 < h) (f : Three n M) :
    Bits.width (toInstance (negate h f)) ≤ bitBound (h+2) (scale h*(n+M)) := by
  obtain ⟨len, rows⟩ := dimension wide (NeZero.pos M) n
  obtain ⟨width, count, idx⟩ := within (emit_size wide (negate h f))
  have small : Indexed (matrix (negate h f)) (scale h*(n+M)) :=
    fun c hc l hl => (idx c hc l hl).trans_le len
  rw [Raw.bit_length, toInstance]
  simp only [label_count]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)
  exact (formula_bits width small).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count.trans rows)) _)

def multiplier (h : Nat) := (2*factor h)^degree h

theorem existCount_pow_le [NeZero M] (h : Nat) (f : Three n M) :
    Raw.existCount (toInstance (negate h f)) ^ exponent (h+2) ≤ multiplier h * M := by
  rw [existCount_toInstance, degree_eq]
  calc
    _ ≤ (factor h * side h M)^degree h :=
      Nat.pow_le_pow_left (linear _ _ (side_pos h M)) _
    _ ≤ factor h ^ degree h * (2^degree h * M) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (padding _ (NeZero.pos _))
    _ = _ := by unfold multiplier; rw [mul_pow]; ac_rfl

end B0013.Wide
