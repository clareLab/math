module

public import B0015.Registers.Arith

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

abbrev Bits (d : ℕ) : Type := Fin d → Bool

def natBits (d j : ℕ) : Bits d := fun k => j.testBit k.val

def bitsNat {d : ℕ} (a : Bits d) : ℕ :=
  (List.finRange d).foldr (fun k acc => (if a k then 2 ^ k.val else 0) + acc) 0

def lowBits (e k : ℕ) : List Bool := List.ofFn (fun i : Fin e => k.testBit i.val)

def bsum (w : ℕ) (f : ℕ → Bool) : ℕ := ((List.range w).map fun i => if f i then 2 ^ i else 0).sum

theorem bsum_succ (w : ℕ) (f : ℕ → Bool) :
    bsum (w + 1) f = bsum w f + (if f w then 2 ^ w else 0) := by
  simp [bsum, List.range_succ]

theorem bsum_lt (f : ℕ → Bool) : ∀ w, bsum w f < 2 ^ w
  | 0 => by simp [bsum]
  | w + 1 => by
      rw [bsum_succ, pow_succ]
      have := bsum_lt f w
      split_ifs <;> omega

theorem testBit_bsum (f : ℕ → Bool) : ∀ w i, (bsum w f).testBit i = (decide (i < w) && f i)
  | 0, i => by simp [bsum]
  | w + 1, i => by
      rw [bsum_succ]
      have hlt := bsum_lt f w
      have ih := testBit_bsum f w
      by_cases hf : f w
      · rw [ite_eq_left hf, Nat.add_comm]
        rcases Nat.lt_trichotomy i w with h | h | h
        · rw [Nat.testBit_two_pow_add_gt h, ih]
          simp [h, show i < w + 1 by omega]
        · subst h
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
          simp [hf]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [pow_succ]; omega)
            (Nat.pow_le_pow_right (by omega) h))]
          simp [show ¬ i < w + 1 by omega]
      · rw [ite_eq_right hf, Nat.add_zero, ih]
        by_cases h : i = w
        · subst h
          simp [hf]
        · simp [show (i < w + 1) ↔ (i < w) by omega]

theorem bsum_congr (w : ℕ) (f g : ℕ → Bool) (h : ∀ i < w, f i = g i) : bsum w f = bsum w g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bsum, testBit_bsum]
  by_cases hi : i < w
  · simp [hi, h i hi]
  · simp [hi]

theorem bsum_ne_zero (w : ℕ) (f : ℕ → Bool) : bsum w f ≠ 0 ↔ ∃ i < w, f i = true := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bsum, Nat.zero_testBit]
    by_cases hi : i < w
    · simp [hi, hc i hi]
    · simp [hi]
  · rintro ⟨i, hi, hf⟩ h
    have := testBit_bsum f w i
    rw [h, Nat.zero_testBit] at this
    simp [hi, hf] at this

def lnum (r : List Bool) : ℕ := bsum r.length fun i => r.getD i false

theorem getD_lowBits (w j i : ℕ) (h : i < w) : (lowBits w j).getD i false = j.testBit i := by
  simp [lowBits, List.getD_eq_getElem?_getD, h]

theorem length_lowBits (w j : ℕ) : (lowBits w j).length = w := by simp [lowBits]

theorem foldl_rev_range (F : ℕ → ℕ → ℕ) : ∀ (m : ℕ) (a : ℕ),
    ((List.range m).reverse).foldl F a = dfold (fun t y => F y t) m a
  | 0, _ => rfl
  | m + 1, a => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, foldl_rev_range F m, dfold]

theorem map_val_finRange (d : ℕ) : (List.finRange d).map Fin.val = List.range d := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem foldr_finRange_sum (d : ℕ) (g : Fin d → ℕ) :
    (List.finRange d).foldr (fun k acc => g k + acc) 0 = ((List.finRange d).map g).sum := by
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

def extB {d : ℕ} (a : Bits d) (i : ℕ) : Bool := if h : i < d then a ⟨i, h⟩ else false

theorem bitsNat_eq {d : ℕ} (a : Bits d) : bitsNat a = bsum d (extB a) := by
  rw [bitsNat, foldr_finRange_sum, bsum, ← map_val_finRange, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [extB, k.isLt]

theorem testBit_bitsNat {d : ℕ} (a : Bits d) (i : ℕ) : (bitsNat a).testBit i = extB a i := by
  rw [bitsNat_eq, testBit_bsum]
  by_cases h : i < d <;> simp [h, extB]

theorem ext_eq_extB {d : ℕ} (a : Bits d) (i : ℕ) : ext a i = extB a i := rfl

theorem natBits_two_pow (d k : ℕ) (hk : k < d) :
    natBits d (2 ^ k) = fun l => decide (l = (⟨k, hk⟩ : Fin d)) := by
  funext l
  simp only [natBits, Nat.testBit_two_pow, Fin.ext_iff]
  exact decide_eq_decide.2 eq_comm

theorem dfold_find (Q : ℕ → Prop) [DecidablePred Q] : ∀ m a,
    dfold (fun i x => if Q i then i else x) m a = ((List.range m).find? Q).getD a
  | 0, a => rfl
  | m + 1, a => by
      rw [dfold, dfold_find Q m, List.range_succ, List.find?_append]
      cases h : (List.range m).find? Q with
      | some i => simp
      | none =>
          by_cases hq : Q m <;> simp [hq]

end B0015.Poly
