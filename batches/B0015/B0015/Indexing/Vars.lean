module

public import B0015.Indexing.Bits
public import B0015.Pruning.Rejection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0015.Search

open B0015.Statements Finset

variable {n d : ℕ}

def auxSize (d : ℕ) : ℕ := 1 + 4 * 2^d + 2 * (2^d * 2^d)

def auxIndex (d : ℕ) : Aux d ≃ Fin (auxSize d) :=
  let cell := cellIndex d
  let e := join (Equiv.refl (Fin 1))
    (join (Equiv.refl (Side d)) (join (Equiv.refl (Side d))
    (join (Equiv.refl (Side d)) (join (Equiv.refl (Side d))
    (join cell cell)))))
  e.trans (finCongr (by unfold auxSize; ring))

theorem size_eq (n d : ℕ) : size n d = n + auxSize d := by
  unfold size auxSize
  ring

def uEqAt (n i : ℕ) : ℕ := n + 1 + i

def uLeAt (n d i : ℕ) : ℕ := n + 1 + 2^d + i

def vEqAt (n d i : ℕ) : ℕ := n + 1 + 2 * 2^d + i

def vLeAt (n d i : ℕ) : ℕ := n + 1 + 3 * 2^d + i

def selectorAt (n d c : ℕ) : ℕ := n + 1 + 4 * 2^d + c

def codeVarAt (n d c : ℕ) : ℕ := n + 1 + 4 * 2^d + 2^d * 2^d + c

theorem numbering_inr (q : Aux d) :
    (numbering n d (.inr q)).val = n + (auxIndex d q).val := rfl

theorem numbering_src (i : Fin n) : (numbering n d (src i)).val = i.val := rfl

theorem auxIndex_polarity (j : Fin 1) : (auxIndex d (.inl j)).val = 0 := by
  have e := Fin.eq_zero j
  subst e
  rfl

theorem auxIndex_uEq (i : Side d) : (auxIndex d (.inr (.inl i))).val = 1 + i.val := rfl

theorem auxIndex_uLe (i : Side d) :
    (auxIndex d (.inr (.inr (.inl i)))).val = 1 + (2^d + i.val) := rfl

theorem auxIndex_vEq (i : Side d) :
    (auxIndex d (.inr (.inr (.inr (.inl i))))).val = 1 + (2^d + (2^d + i.val)) := rfl

theorem auxIndex_vLe (i : Side d) :
    (auxIndex d (.inr (.inr (.inr (.inr (.inl i)))))).val =
      1 + (2^d + (2^d + (2^d + i.val))) := rfl

theorem auxIndex_selector (ij : Cell d) :
    (auxIndex d (.inr (.inr (.inr (.inr (.inr (.inl ij))))))).val =
      1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) := rfl

theorem auxIndex_codeVar (ij : Cell d) :
    (auxIndex d (.inr (.inr (.inr (.inr (.inr (.inr ij))))))).val =
      1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) := rfl

theorem numbering_polarity : (numbering n d polarity).val = n := by
  rw [polarity, numbering_inr, auxIndex_polarity]
  rfl

theorem numbering_uEq (i : Side d) : (numbering n d (uEq i)).val = uEqAt n i.val := by
  rw [uEq, numbering_inr, auxIndex_uEq, uEqAt]
  omega

theorem numbering_uLe (i : Side d) : (numbering n d (uLe i)).val = uLeAt n d i.val := by
  rw [uLe, numbering_inr, auxIndex_uLe, uLeAt]
  omega

theorem numbering_vEq (i : Side d) : (numbering n d (vEq i)).val = vEqAt n d i.val := by
  rw [vEq, numbering_inr, auxIndex_vEq, vEqAt]
  omega

theorem numbering_vLe (i : Side d) : (numbering n d (vLe i)).val = vLeAt n d i.val := by
  rw [vLe, numbering_inr, auxIndex_vLe, vLeAt]
  omega

theorem numbering_selector (ij : Cell d) :
    (numbering n d (selector ij)).val = selectorAt n d (cellIndex d ij).val := by
  rw [selector, numbering_inr, auxIndex_selector, selectorAt]
  omega

theorem numbering_codeVar (ij : Cell d) :
    (numbering n d (codeVar ij)).val = codeVarAt n d (cellIndex d ij).val := by
  rw [codeVar, numbering_inr, auxIndex_codeVar, codeVarAt]
  omega

def auxAt (d t q : ℕ) : Bool :=
  if q = 0 then tagSign t
  else if q < 1 + 2^d then tagSign t ^^ decide (tagRow d t = q - 1)
  else if q < 1 + 2 * 2^d then tagSign t ^^ decide (tagRow d t ≤ q - 1 - 2^d)
  else if q < 1 + 3 * 2^d then tagSign t ^^ decide (tagCol d t = q - 1 - 2 * 2^d)
  else if q < 1 + 4 * 2^d then tagSign t ^^ decide (tagCol d t ≤ q - 1 - 3 * 2^d)
  else if q < 1 + 4 * 2^d + 2^d * 2^d then
    tagSign t ^^ decide (q - 1 - 4 * 2^d = tagCol d t + 2^d * tagRow d t)
  else codeBitAt d (tagRow d t) (tagCol d t) (tagSign t) (q - 1 - 4 * 2^d - 2^d * 2^d)

theorem auxBits_eq (t : Tag d) (q : Aux d) :
    auxBits t q = auxAt d (tagIndex d t).val (auxIndex d q).val := by
  have hm := Nat.two_pow_pos d
  rcases q with j | i | i | i | i | ij | ij
  · rw [auxIndex_polarity, auxAt, ite_eq_left rfl, tagSign_eq]
    rfl
  · have hi := i.isLt
    have h1 : ¬ (1 + i.val = 0) := by omega
    have h2 : 1 + i.val < 1 + 2^d := by omega
    have e : 1 + i.val - 1 = i.val := by omega
    show (t.2.2 ^^ decide (binary d t.1 = i)) = _
    rw [auxIndex_uEq, auxAt, ite_eq_right h1, ite_eq_left h2, tagSign_eq, tagRow_eq, e]
    congr 1
  · have hi := i.isLt
    have h1 : ¬ (1 + (2^d + i.val) = 0) := by omega
    have h2 : ¬ (1 + (2^d + i.val) < 1 + 2^d) := by omega
    have h3 : 1 + (2^d + i.val) < 1 + 2 * 2^d := by omega
    have e : 1 + (2^d + i.val) - 1 - 2^d = i.val := by omega
    show (t.2.2 ^^ decide (binary d t.1 ≤ i)) = _
    rw [auxIndex_uLe, auxAt, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, tagSign_eq,
      tagRow_eq, e]
    congr 1
  · have hi := i.isLt
    have h1 : ¬ (1 + (2^d + (2^d + i.val)) = 0) := by omega
    have h2 : ¬ (1 + (2^d + (2^d + i.val)) < 1 + 2^d) := by omega
    have h3 : ¬ (1 + (2^d + (2^d + i.val)) < 1 + 2 * 2^d) := by omega
    have h4 : 1 + (2^d + (2^d + i.val)) < 1 + 3 * 2^d := by omega
    have e : 1 + (2^d + (2^d + i.val)) - 1 - 2 * 2^d = i.val := by omega
    show (t.2.2 ^^ decide (binary d t.2.1 = i)) = _
    rw [auxIndex_vEq, auxAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
      tagSign_eq, tagCol_eq, e]
    congr 1
  · have hi := i.isLt
    have h1 : ¬ (1 + (2^d + (2^d + (2^d + i.val))) = 0) := by omega
    have h2 : ¬ (1 + (2^d + (2^d + (2^d + i.val))) < 1 + 2^d) := by omega
    have h3 : ¬ (1 + (2^d + (2^d + (2^d + i.val))) < 1 + 2 * 2^d) := by omega
    have h4 : ¬ (1 + (2^d + (2^d + (2^d + i.val))) < 1 + 3 * 2^d) := by omega
    have h5 : 1 + (2^d + (2^d + (2^d + i.val))) < 1 + 4 * 2^d := by omega
    have e : 1 + (2^d + (2^d + (2^d + i.val))) - 1 - 3 * 2^d = i.val := by omega
    show (t.2.2 ^^ decide (binary d t.2.1 ≤ i)) = _
    rw [auxIndex_vLe, auxAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_left h5, tagSign_eq, tagCol_eq, e]
    congr 1
  · have hc := cellIndex_lt ij
    have h1 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) = 0) := by omega
    have h2 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) < 1 + 2^d) := by
      omega
    have h3 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) <
        1 + 2 * 2^d) := by omega
    have h4 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) <
        1 + 3 * 2^d) := by omega
    have h5 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) <
        1 + 4 * 2^d) := by omega
    have h6 : 1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) <
        1 + 4 * 2^d + 2^d * 2^d := by omega
    have e : 1 + (2^d + (2^d + (2^d + (2^d + (cellIndex d ij).val)))) - 1 - 4 * 2^d =
        (cellIndex d ij).val := by omega
    show (t.2.2 ^^ (decide (t.1 = ij.1) && decide (t.2.1 = ij.2))) = _
    rw [auxIndex_selector, auxAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, tagSign_eq, tagCol_eq, tagRow_eq, e,
      ← Bool.decide_and]
    congr 1
    exact decide_eq_decide.mpr (cellIndex_eq_iff ij t.1 t.2.1)
  · have hc := cellIndex_lt ij
    have h1 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) =
        0) := by omega
    have h2 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) <
        1 + 2^d) := by omega
    have h3 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) <
        1 + 2 * 2^d) := by omega
    have h4 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) <
        1 + 3 * 2^d) := by omega
    have h5 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) <
        1 + 4 * 2^d) := by omega
    have h6 : ¬ (1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) <
        1 + 4 * 2^d + 2^d * 2^d) := by omega
    have e : 1 + (2^d + (2^d + (2^d + (2^d + (2^d * 2^d + (cellIndex d ij).val))))) - 1 -
        4 * 2^d - 2^d * 2^d = (cellIndex d ij).val := by omega
    show codeBit t ij = _
    rw [auxIndex_codeVar, auxAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, tagSign_eq, tagCol_eq, tagRow_eq, e,
      codeBit_eq]

theorem auxAt_index (t : Tag d) (q : Aux d) :
    auxAt d (tagIndex d t).val (auxIndex d q).val = auxBits t q := (auxBits_eq t q).symm

theorem readAux_eq (z : Assignment) (q : Aux d) :
    readAux n d z q = z (n + (auxIndex d q).val) := rfl

theorem score_readAux (z : Assignment) (t : Tag d) :
    score (readAux n d z) t =
      ∑ k ∈ range (auxSize d), agreement (z (n + k)) (auxAt d (tagIndex d t).val k) := by
  let f (k : ℕ) := agreement (z (n + k)) (auxAt d (tagIndex d t).val k)
  let g (k : Fin (auxSize d)) := f k.val
  have point (q : Aux d) : agreement (readAux n d z q) (auxBits t q) = g (auxIndex d q) := by
    rw [auxBits_eq]
    rfl
  calc score (readAux n d z) t = ∑ q, g (auxIndex d q) := sum_congr rfl fun q _ => point q
    _ = ∑ k, g k := Equiv.sum_comp (auxIndex d) g
    _ = ∑ k ∈ range (auxSize d), f k := Fin.sum_univ_eq_sum_range f _

theorem score_readAux_index (z : Assignment) (t : Fin (width d)) :
    score (readAux n d z) ((tagIndex d).symm t) =
      ∑ k ∈ range (auxSize d), agreement (z (n + k)) (auxAt d t.val k) := by
  rw [score_readAux, Equiv.apply_symm_apply]

def agreeAt (n d : ℕ) (z : Assignment) (t : ℕ) : ℕ :=
  (List.range (auxSize d)).countP fun k => z (n + k) == auxAt d t k

theorem sum_agreement (a b : ℕ → Bool) (P : ℕ) :
    ∑ k ∈ range P, agreement (a k) (b k) =
      2 * ((List.range P).countP fun k => a k == b k : ℕ) - (P : ℚ) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, ih, List.range_succ, List.countP_append, List.countP_singleton]
    unfold agreement
    by_cases h : a P = b P
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      push_cast
      ring
    · have h' : (a P == b P) = false := by simpa using h
      simp only [h, h', ↓reduceIte, Bool.false_eq_true]
      push_cast
      ring

theorem score_count (z : Assignment) (t : Fin (width d)) :
    score (readAux n d z) ((tagIndex d).symm t) =
      2 * (agreeAt n d z t.val : ℚ) - (auxSize d : ℚ) := by
  rw [score_readAux_index, sum_agreement]
  rfl

theorem low_iff (z : Assignment) (t : Fin (width d)) :
    score (readAux n d z) ((tagIndex d).symm t) ≤ 3 - (2:ℚ)^d ↔
      2 * agreeAt n d z t.val + 2^d ≤ auxSize d + 3 := by
  rw [score_count]
  constructor
  · intro h
    have h' : (2 * agreeAt n d z t.val + 2^d : ℚ) ≤ auxSize d + 3 := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (2 * agreeAt n d z t.val + 2^d : ℚ) ≤ auxSize d + 3 := by exact_mod_cast h
    linarith

end B0015.Search
