module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0144

def bitIndicator (n y : ℕ) : ℕ := if n.testBit y then 1 else 0

def bitValue : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, y => bitIndicator x y + 2 * bitValue xs y

def addTail : ℕ → List ℕ → List ℕ
  | c, [] => bif c == 0 then [] else [c]
  | c, y :: ys => (y ^^^ c) :: addTail (y &&& c) ys

def addPlanes : ℕ → List ℕ → List ℕ → List ℕ
  | c, [], ys => addTail c ys
  | c, x :: xs, ys => (x ^^^ ys.headD 0 ^^^ c) ::
      addPlanes ((x &&& ys.headD 0) ||| (c &&& (x ^^^ ys.headD 0))) xs ys.tail

def comparisonStep (e x h : ℕ) : ℕ := (h ^^^ (x &&& h)) ||| (e ^^^ ((x ^^^ h) &&& e))

def comparisonTail : ℕ → List ℕ → ℕ
  | e, [] => e
  | e, y :: ys => comparisonTail (y ||| e) ys

def comparisonPlane : ℕ → List ℕ → List ℕ → ℕ
  | e, [], ys => comparisonTail e ys
  | e, x :: xs, ys => comparisonPlane (comparisonStep e x (ys.headD 0)) xs ys.tail

def selectPlanes (s : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys.map (· &&& s)
  | x :: xs, ys => ((ys.headD 0 &&& s) ||| (x ^^^ (x &&& s))) :: selectPlanes s xs ys.tail

def scalePlanes : List Bool → List ℕ → List ℕ
  | [], _ => []
  | b :: bs, v => addPlanes 0 (if b then v else []) (0 :: scalePlanes bs v)

def binaryDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | f + 1, n => (n % 2 == 1) :: binaryDigits f (n / 2)

def digitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * digitValue bs

theorem bitIndicator_le (n y : ℕ) : bitIndicator n y ≤ 1 := by
  unfold bitIndicator
  split_ifs <;> omega

theorem bitIndicator_zero (y : ℕ) : bitIndicator 0 y = 0 := by
  simp [bitIndicator]

theorem bitValue_eq_head_tail (ys : List ℕ) (y : ℕ) :
    bitValue ys y = bitIndicator (ys.headD 0) y + 2 * bitValue ys.tail y := by
  cases ys with
  | nil => simp [bitValue, bitIndicator_zero]
  | cons x xs => rfl

theorem bitValue_addTail : ∀ (c : ℕ) (ys : List ℕ) (y : ℕ),
    bitValue (addTail c ys) y = bitValue ys y + bitIndicator c y
  | c, [], y => by
    cases h : (c == 0)
    · simp [addTail, h, bitValue]
    · simp [addTail, bitValue, (beq_iff_eq.mp h), bitIndicator_zero]
  | c, x :: xs, y => by
    simp only [addTail, bitValue]
    rw [bitValue_addTail _ xs y]
    simp only [bitIndicator, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit y <;> cases c.testBit y <;> simp <;> omega

theorem bitValue_addPlanes : ∀ (c : ℕ) (xs ys : List ℕ) (y : ℕ),
    bitValue (addPlanes c xs ys) y = bitValue xs y + bitValue ys y + bitIndicator c y
  | c, [], ys, y => by simp [addPlanes, bitValue_addTail, bitValue]
  | c, x :: xs, ys, y => by
    simp only [addPlanes, bitValue]
    rw [bitValue_addPlanes _ xs ys.tail y, bitValue_eq_head_tail ys y]
    simp only [bitIndicator, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
    cases x.testBit y <;> cases (ys.headD 0).testBit y <;> cases c.testBit y <;> simp <;> omega

theorem testBit_comparisonTail : ∀ (e : ℕ) (ys : List ℕ) (y : ℕ),
    (comparisonTail e ys).testBit y = decide (0 < bitValue ys y ∨ (bitValue ys y = 0 ∧
      e.testBit y = true))
  | e, [], y => by simp [comparisonTail, bitValue]
  | e, x :: xs, y => by
    simp only [comparisonTail, bitValue]
    rw [testBit_comparisonTail _ xs y, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Nat.testBit_or, bitIndicator, Bool.or_eq_true]
    rcases Bool.eq_false_or_eq_true (x.testBit y) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (e.testBit y) with he | he <;> simp [hx, he] <;> omega

theorem testBit_comparisonPlane : ∀ (e : ℕ) (xs ys : List ℕ) (y : ℕ),
    (comparisonPlane e xs ys).testBit y = decide (bitValue xs y < bitValue ys y ∨
      (bitValue xs y = bitValue ys y ∧ e.testBit y = true))
  | e, [], ys, y => by
    simp only [comparisonPlane]
    rw [testBit_comparisonTail, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, bitValue]
    rcases Bool.eq_false_or_eq_true (e.testBit y) with he | he <;> simp [he]
    omega
  | e, x :: xs, ys, y => by
    simp only [comparisonPlane]
    rw [Bool.eq_iff_iff, testBit_comparisonPlane _ xs ys.tail y, decide_eq_true_eq,
      decide_eq_true_eq, bitValue_eq_head_tail ys y]
    simp only [bitValue, comparisonStep, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      bitIndicator]
    generalize ys.headD 0 = h₀
    cases x.testBit y <;> cases h₀.testBit y <;> cases e.testBit y <;> simp <;> omega

theorem testBit_comparisonPlane_of_testBit {e : ℕ} {y : ℕ} (he : e.testBit y = true)
    (xs ys : List ℕ) :
    (comparisonPlane e xs ys).testBit y = decide (bitValue xs y ≤ bitValue ys y) := by
  rw [testBit_comparisonPlane, he]
  simp only [decide_eq_decide, and_true]
  omega

theorem bitValue_selectPlanes : ∀ (s : ℕ) (xs ys : List ℕ) (y : ℕ),
    bitValue (selectPlanes s xs ys) y = if s.testBit y then bitValue ys y else bitValue xs y
  | s, [], ys, y => by
    induction ys with
    | nil => simp [selectPlanes, bitValue]
    | cons z zs ih =>
      simp only [selectPlanes, List.map_cons, bitValue] at ih ⊢
      rw [ih]
      simp only [bitIndicator, Nat.testBit_and]
      cases s.testBit y <;> simp
  | s, x :: xs, ys, y => by
    simp only [selectPlanes, bitValue]
    rw [bitValue_selectPlanes s xs ys.tail y, bitValue_eq_head_tail ys y]
    simp only [bitIndicator, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit y <;> cases (ys.headD 0).testBit y <;> cases s.testBit y <;> simp

theorem bitValue_scalePlanes : ∀ (bs : List Bool) (v : List ℕ) (y : ℕ),
    bitValue (scalePlanes bs v) y = digitValue bs * bitValue v y
  | [], v, y => by simp [scalePlanes, digitValue, bitValue]
  | b :: bs, v, y => by
    rw [scalePlanes, bitValue_addPlanes]
    simp only [bitValue, digitValue, bitIndicator_zero]
    rw [bitValue_scalePlanes bs v y]
    cases b <;> simp [bitValue] <;> ring

theorem digitValue_binaryDigits : ∀ (f n : ℕ), digitValue (binaryDigits f n) = n % 2 ^ f
  | 0, n => by simp [binaryDigits, digitValue, Nat.mod_one]
  | f + 1, n => by
    simp only [binaryDigits, digitValue]
    rw [digitValue_binaryDigits f (n / 2), pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem bitValue_scalePlanes_binaryDigits {f n : ℕ} (hn : n < 2 ^ f) (v : List ℕ) (y : ℕ) :
    bitValue (scalePlanes (binaryDigits f n) v) y = n * bitValue v y := by
  rw [bitValue_scalePlanes, digitValue_binaryDigits, Nat.mod_eq_of_lt hn]

end B0144
