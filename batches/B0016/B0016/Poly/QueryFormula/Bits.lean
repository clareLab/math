module

public import B0016.Poly.QueryFormula.Arith
public import B0016.Defs.Field

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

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

theorem remStep_length (f r : List Bool) (c : Bool) (hr : r.length = f.length) :
    (remStep f r c).length = f.length := by
  simp [remStep, hr]
  omega

theorem remStep_getD (f r : List Bool) (c : Bool) (hr : r.length = f.length) (hw : 0 < f.length)
    (i : ℕ) (hi : i < f.length) :
    (remStep f r c).getD i false =
      ((if i = 0 then c else r.getD (i - 1) false) ^^ (r.getD (f.length - 1) false &&
        f.getD i false)) := by
  have hne : r ≠ [] := by
    intro h
    rw [h] at hr
    simp at hr
    omega
  have hlast : r.getLastD false = r.getD (f.length - 1) false := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hr]
  rw [remStep, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hlast]
  have h1 : (c :: r.dropLast)[i]? = some (if i = 0 then c else r.getD (i - 1) false) := by
    rcases i with _ | i
    · simp
    · simp only [List.getElem?_cons_succ, List.getElem?_dropLast]
      rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp [List.getElem?_eq_getElem (show i < r.length by omega)]
  rw [h1, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def remN (w j : ℕ) (c : Bool) (R : ℕ) : ℕ :=
  bsum w fun i => (if i = 0 then c else R.testBit (i - 1)) ^^ (R.testBit (w - 1) && j.testBit i)

theorem lnum_remStep (w j : ℕ) (r : List Bool) (c : Bool) (hw : 0 < w) (hr : r.length = w) :
    lnum (remStep (lowBits w j) r c) = remN w j c (lnum r) := by
  rw [lnum, remStep_length _ _ _ (by rw [hr, length_lowBits]), length_lowBits, remN]
  apply bsum_congr
  intro i hi
  rw [remStep_getD _ _ _ (by rw [hr, length_lowBits]) (by rw [length_lowBits]; omega) i
    (by rw [length_lowBits]; omega), length_lowBits, getD_lowBits _ _ _ hi, lnum, hr,
    testBit_bsum, testBit_bsum]
  by_cases h0 : i = 0
  · simp [h0, show w - 1 < w by omega]
  · simp [h0, show i - 1 < w by omega, show w - 1 < w by omega]

theorem foldl_rev_range (F : ℕ → ℕ → ℕ) : ∀ (m : ℕ) (a : ℕ),
    ((List.range m).reverse).foldl F a = dfold (fun t y => F y t) m a
  | 0, _ => rfl
  | m + 1, a => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, foldl_rev_range F m, dfold]

def cbit (d k t : ℕ) : Bool := if t = d then true else k.testBit t

theorem monicOf_eq (d k : ℕ) : monicOf d k = (List.range (d + 1)).map (cbit d k) := by
  apply List.ext_getElem
  · simp [monicOf, lowBits]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, cbit]
    simp only [monicOf, lowBits, List.length_append, List.length_ofFn,
      List.length_singleton] at h1
    by_cases hi : i = d
    · subst hi
      simp [monicOf, lowBits, List.getElem_append_right]
    · rw [ite_eq_right hi]
      simp only [monicOf, lowBits]
      rw [List.getElem_append_left (by simp; omega)]
      simp

theorem monicOf_rev (d k : ℕ) :
    (monicOf d k).reverse = ((List.range (d + 1)).reverse).map (cbit d k) := by
  rw [monicOf_eq, List.map_reverse]

def premN (w j d k : ℕ) : ℕ := dfold (fun t R => remN w j (cbit d k t) R) (d + 1) 0

theorem prem_fold (w j : ℕ) (hw : 0 < w) : ∀ (a : List Bool) (r : List Bool), r.length = w →
    lnum (a.foldl (remStep (lowBits w j)) r) = a.foldl (fun R c => remN w j c R) (lnum r) ∧
      (a.foldl (remStep (lowBits w j)) r).length = w
  | [], _, hr => ⟨rfl, hr⟩
  | c :: a, r, hr => by
      have hl : (remStep (lowBits w j) r c).length = w := by
        rw [remStep_length _ _ _ (by rw [hr, length_lowBits]), length_lowBits]
      obtain ⟨h1, h2⟩ := prem_fold w j hw a _ hl
      refine ⟨?_, h2⟩
      rw [List.foldl_cons, List.foldl_cons, h1, lnum_remStep w j r c hw hr]

theorem any_iff_lnum (r : List Bool) : r.any id = decide (lnum r ≠ 0) := by
  rw [lnum]
  by_cases h : ∃ i < r.length, r.getD i false = true
  · have := (bsum_ne_zero _ _).2 h
    obtain ⟨i, hi, hv⟩ := h
    rw [List.getD_eq_getElem _ _ hi] at hv
    simp only [this, ne_eq, not_false_eq_true, decide_true]
    exact List.any_eq_true.2 ⟨r[i], List.getElem_mem hi, hv⟩
  · have h0 : bsum r.length (fun i => r.getD i false) = 0 := by
      by_contra hc
      exact h ((bsum_ne_zero _ _).1 hc)
    rw [h0]
    simp only [ne_eq, not_true_eq_false, decide_false]
    apply List.any_eq_false.2
    intro x hx hxv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact hxv⟩

theorem prem_any (e j d k : ℕ) :
    (prem (lowBits (e + 1) j) (monicOf d k)).any id = decide (premN (e + 1) j d k ≠ 0) := by
  have hr : (List.replicate (lowBits (e + 1) j).length false).length = e + 1 := by
    simp [length_lowBits]
  obtain ⟨h1, -⟩ := prem_fold (e + 1) j (by omega) (monicOf d k).reverse _ hr
  have h0 : lnum (List.replicate (lowBits (e + 1) j).length false) = 0 := by
    rw [lnum]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bsum, Nat.zero_testBit]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.length_replicate]
    split_ifs <;> simp
  rw [any_iff_lnum, prem, h1, h0, monicOf_rev, List.foldl_map, foldl_rev_range, premN]

theorem noSmallFactor_eq (d k : ℕ) : noSmallFactor d k = (List.range (d / 2)).all fun e =>
    (List.range (2 ^ (e + 1))).all fun j => decide (premN (e + 1) j d k ≠ 0) := by
  simp only [noSmallFactor, prem_any]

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

def xmulN (d M A B k R : ℕ) : ℕ :=
  bsum d fun i => ((decide (i ≠ 0) && R.testBit (i - 1)) ^^ (R.testBit (d - 1) && M.testBit i)) ^^
    (B.testBit k && A.testBit i)

def fmulN (d M A B : ℕ) : ℕ := dfold (fun k R => xmulN d M A B k R) d 0

theorem modulus_getD (d i : ℕ) (h : i < d) : (modulus d).getD i false = (modIndex d).testBit i := by
  rw [modulus, monicOf, List.getD_append _ _ _ _ (by simp [lowBits]; exact h), getD_lowBits _ _ _ h]

theorem fmul_step (d A B : ℕ) (r : Bits d) (k : Fin d) :
    bitsNat (mat (fadd d (xtimeWith d (modulus d) r)
      (if natBits d B k then natBits d A else fzero d))) =
      xmulN d (modIndex d) A B k.val (bitsNat r) := by
  rw [mat_eq, bitsNat_eq, xmulN]
  apply bsum_congr
  intro i hi
  have h1 : d - 1 < d := by omega
  simp only [testBit_bitsNat, extB, hi, dite_true, fadd, xtimeWith, ext_eq_extB,
    modulus_getD d i hi, natBits, h1]
  by_cases hb : B.testBit k.val
  · simp [hb]
    rfl
  · simp [hb, fzero]

theorem fmul_num (d A B : ℕ) :
    bitsNat (fmul d (natBits d A) (natBits d B)) = fmulN d (modIndex d) A B := by
  have key : ∀ (l : List (Fin d)) (r : Bits d), bitsNat (l.foldl (fun r k => mat (fadd d
      (xtimeWith d (modulus d) r) (if natBits d B k then natBits d A else fzero d))) r) =
      (l.map Fin.val).foldl (fun R k => xmulN d (modIndex d) A B k R) (bitsNat r) := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons k l ih =>
        intro r
        rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, fmul_step]
  have h0 : bitsNat (fzero d) = 0 := by
    rw [bitsNat_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bsum]
    simp [extB, fzero]
  rw [fmul, key, h0, List.map_reverse, map_val_finRange, foldl_rev_range, fmulN]

theorem natBits_two_pow (d k : ℕ) (hk : k < d) :
    natBits d (2 ^ k) = fun l => decide (l = (⟨k, hk⟩ : Fin d)) := by
  funext l
  simp only [natBits, Nat.testBit_two_pow, Fin.ext_iff]
  exact decide_eq_decide.2 eq_comm

theorem mulMat_num (d T : ℕ) (i k : Fin d) :
    mulMat d (natBits d T) i k = (fmulN d (modIndex d) T (2 ^ k.val)).testBit i.val := by
  rw [mulMat_apply, ← fmul_num, testBit_bitsNat, natBits_two_pow d k.val k.isLt]
  simp [extB, i.isLt]

theorem dfold_find (Q : ℕ → Prop) [DecidablePred Q] : ∀ m a,
    dfold (fun i x => if Q i then i else x) m a = ((List.range m).find? Q).getD a
  | 0, a => rfl
  | m + 1, a => by
      rw [dfold, dfold_find Q m, List.range_succ, List.find?_append]
      cases h : (List.range m).find? Q with
      | some i => simp
      | none =>
          by_cases hq : Q m <;> simp [hq]

theorem modIndex_eq (d : ℕ) : modIndex d =
    dfold (fun i x => if noSmallFactor d i then i else x) (2 ^ d) 0 := by
  rw [modIndex, dfold_find (fun i => noSmallFactor d i = true)]
  simp

end B0016.Poly
