module

public import B0015.Registers.Decode

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def offsets (a : ℕ) (ys : List Word) : List ℕ :=
  (List.range ys.length).map fun j => a + (serWords (ys.take j)).length

theorem offsets_length (a : ℕ) (ys : List Word) : (offsets a ys).length = ys.length := by
  simp [offsets]

theorem offsets_getD (a : ℕ) (ys : List Word) (j : ℕ) (hj : j < ys.length) :
    (offsets a ys).getD j 0 = a + (serWords (ys.take j)).length := by
  rw [List.getD_eq_getElem _ _ (by rw [offsets_length]; exact hj)]
  simp [offsets]

theorem serWords_length (ys : List Word) :
    (serWords ys).length = 1 + (ys.flatMap serBits).length := by
  simp only [serWords, List.length_cons]
  omega

theorem serWords_take_succ (ys : List Word) (j : ℕ) (hj : j < ys.length) :
    (serWords (ys.take (j + 1))).length = (serWords (ys.take j)).length + 1 + ys[j].length := by
  rw [serWords_length, serWords_length, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, List.flatMap_append, List.length_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, serBits, List.length_cons,
    List.length_map]
  omega

theorem wlay (A post : List ℕ) (ys : List Word) (j : ℕ) (hj : j < ys.length) (i : ℕ)
    (hi : i < (serBits ys[j]).length) :
    (A ++ serWords ys ++ post).getD (A.length + (serWords (ys.take j)).length + i) 0 =
      (serBits ys[j]).getD i 0 := by
  have hf : ys.flatMap serBits = (ys.take j).flatMap serBits ++ serBits ys[j] ++
      (ys.drop (j + 1)).flatMap serBits := by
    conv_lhs => rw [← List.take_append_drop j ys]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hj, List.flatMap_cons, List.append_assoc]
  have e : A ++ serWords ys ++ post = (A ++ [ys.length] ++ (ys.take j).flatMap serBits) ++
      serBits ys[j] ++ ((ys.drop (j + 1)).flatMap serBits ++ post) := by
    have : serWords ys = ys.length :: ys.flatMap serBits := rfl
    rw [this, hf]
    simp
  have hp : A.length + (serWords (ys.take j)).length + i =
      (A ++ [ys.length] ++ (ys.take j).flatMap serBits).length + i := by
    rw [serWords_length]
    simp only [List.length_append, List.length_singleton]
    omega
  rw [e, hp, getD_at _ _ _ _ hi]

theorem wlay_count (A post : List ℕ) (ys : List Word) :
    (A ++ serWords ys ++ post).getD A.length 0 = ys.length := by
  have : A ++ serWords ys ++ post = A ++ [ys.length] ++ (ys.flatMap serBits ++ post) := by
    simp [serWords]
  rw [this, show A.length = A.length + 0 by rfl, getD_at _ _ _ _ (by simp)]
  rfl

theorem wlay_bit (A post : List ℕ) (ys : List Word) (j : ℕ) (hj : j < ys.length) (i : ℕ)
    (hi : i < ys[j].length) :
    (A ++ serWords ys ++ post).getD (A.length + (serWords (ys.take j)).length + (1 + i)) 0 =
      bitNat ys[j][i] := by
  rw [wlay A post ys j hj (1 + i) (by simp [serBits]; omega), show 1 + i = i + 1 by omega,
    serBits, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; exact hi),
    List.getElem_map]

theorem wlay_len (A post : List ℕ) (ys : List Word) (j : ℕ) (hj : j < ys.length) :
    (A ++ serWords ys ++ post).getD (A.length + (serWords (ys.take j)).length) 0 =
      ys[j].length := by
  have := wlay A post ys j hj 0 (by simp [serBits])
  rw [Nat.add_zero] at this
  rw [this]
  rfl

theorem wlay_tab (A post : List ℕ) (ys : List Word) (j : ℕ) (hj : j < ys.length) :
    (A ++ serWords ys ++ offsets A.length ys ++ post).getD
      (A.length + (serWords ys).length + j) 0 = A.length + (serWords (ys.take j)).length := by
  rw [show A.length + (serWords ys).length + j = (A ++ serWords ys).length + j by simp,
    getD_at _ _ _ _ (by rw [offsets_length]; exact hj), offsets_getD _ _ _ hj]

theorem bitNat_wordBit (w : Word) (i : ℕ) (hi : i < w.length) :
    bitNat (wordBit w i) = bitNat w[i] := by
  rw [wordBit, List.getD_eq_getElem _ _ hi]

theorem bitNat_wordBit_ge (w : Word) (i : ℕ) (hi : w.length ≤ i) : bitNat (wordBit w i) = 0 := by
  rw [wordBit, List.getD_eq_default _ _ hi]
  rfl

def wstepE (q : ℕ) : Ex := addE (.bv 1) (addE (.num 1) (.get q (.bv 1)))

def roffE (q : ℕ) (s j : Ex) : Ex := .fold j (addE s (.num 1)) (wstepE q)

def wbaseE (q : ℕ) (b : Ex) : Ex := cposE q b (.get q b)

def wcountE (q : ℕ) (s : Ex) : Ex := .get q s

def wendE (q : ℕ) (s : Ex) : Ex := roffE q s (wcountE q s)

def rlenE (q : ℕ) (s j : Ex) : Ex := .get q (roffE q s j)

def rbitE (q : ℕ) (s j i : Ex) : Ex := .get q (addE (roffE q s j) (addE (.num 1) i))

def wordBitE (q : ℕ) (s j i : Ex) : Ex :=
  .ifz (ltE j (wcountE q s)) (.num 0) (.ifz (ltE i (rlenE q s j)) (.num 0) (rbitE q s j i))

def tabE (q : ℕ) (t j : Ex) : Ex := .get q (addE t j)

def tlenE (q : ℕ) (t j : Ex) : Ex := .get q (tabE q t j)

def tbitE (q : ℕ) (t j i : Ex) : Ex := .get q (addE (tabE q t j) (addE (.num 1) i))

def tableWordBitE (q : ℕ) (s t j i : Ex) : Ex :=
  .ifz (ltE j (wcountE q s)) (.num 0) (.ifz (ltE i (tlenE q t j)) (.num 0) (tbitE q t j i))

section Sem

variable {L : ℕ → List ℕ} {q : ℕ} {A post : List ℕ} {ys : List Word} {s : Ex} {β : List ℕ}

theorem roffE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) (j : Ex)
    (hj : j.sem L β ≤ ys.length) :
    (roffE q s j).sem L β = A.length + (serWords (ys.take (j.sem L β))).length := by
  simp only [roffE, wstepE, Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero, hs]
  rw [dfold_const (fun a => a + (1 + (L q).getD a 0))]
  generalize j.sem L β = k at hj
  induction k with
  | zero => simp [serWords]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), serWords_take_succ _ _ (by omega), hL,
        wlay_len A post ys k (by omega)]
      omega

theorem wcountE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) :
    (wcountE q s).sem L β = ys.length := by
  simp only [wcountE, Ex.sem, hs, hL, wlay_count]

theorem wendE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) :
    (wendE q s).sem L β = A.length + (serWords ys).length := by
  rw [wendE, roffE_sem hL hs _ (by rw [wcountE_sem hL hs]), wcountE_sem hL hs, List.take_length]

theorem rlenE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) (j : Ex)
    (hj : j.sem L β < ys.length) : (rlenE q s j).sem L β = ys[j.sem L β].length := by
  simp only [rlenE, Ex.sem]
  rw [roffE_sem hL hs j hj.le, hL, wlay_len A post ys _ hj]

theorem rbitE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) (j i : Ex)
    (hj : j.sem L β < ys.length) (hi : i.sem L β < ys[j.sem L β].length) :
    (rbitE q s j i).sem L β = bitNat ys[j.sem L β][i.sem L β] := by
  simp only [rbitE, Ex.sem, sem_addE]
  rw [roffE_sem hL hs j hj.le, hL, wlay_bit A post ys _ hj _ hi]

theorem wordBitE_sem (hL : L q = A ++ serWords ys ++ post) (hs : s.sem L β = A.length) (j i : Ex) :
    (wordBitE q s j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)) := by
  simp only [wordBitE, Ex.sem, sem_ltE, wcountE_sem hL hs]
  by_cases hj : j.sem L β < ys.length
  · rw [List.getD_eq_getElem _ _ hj, rlenE_sem hL hs j hj]
    by_cases hi : i.sem L β < ys[j.sem L β].length
    · rw [ite_eq_left hj, ite_eq_right Nat.one_ne_zero, ite_eq_left hi,
        ite_eq_right Nat.one_ne_zero,
        rbitE_sem hL hs j i hj hi, bitNat_wordBit _ _ hi]
    · rw [ite_eq_left hj, ite_eq_right Nat.one_ne_zero, ite_eq_right hi, ite_eq_left rfl,
        bitNat_wordBit_ge ys[j.sem L β] (i.sem L β) (by omega)]
  · rw [ite_eq_right hj, ite_eq_left rfl, List.getD_eq_default _ _ (by omega)]
    exact (bitNat_wordBit_ge [] _ (Nat.zero_le _)).symm

variable {t : Ex}

theorem tabE_sem (hL : L q = A ++ serWords ys ++ offsets A.length ys ++ post)
    (ht : t.sem L β = A.length + (serWords ys).length) (j : Ex) (hj : j.sem L β < ys.length) :
    (tabE q t j).sem L β = A.length + (serWords (ys.take (j.sem L β))).length := by
  simp only [tabE, Ex.sem, sem_addE, ht, hL]
  exact wlay_tab A post ys _ hj

theorem tlenE_sem (hL : L q = A ++ serWords ys ++ offsets A.length ys ++ post)
    (ht : t.sem L β = A.length + (serWords ys).length) (j : Ex) (hj : j.sem L β < ys.length) :
    (tlenE q t j).sem L β = ys[j.sem L β].length := by
  simp only [tlenE, Ex.sem]
  rw [tabE_sem hL ht j hj, hL, List.append_assoc (A ++ serWords ys),
    wlay_len A _ ys _ hj]

theorem tbitE_sem (hL : L q = A ++ serWords ys ++ offsets A.length ys ++ post)
    (ht : t.sem L β = A.length + (serWords ys).length) (j i : Ex) (hj : j.sem L β < ys.length)
    (hi : i.sem L β < ys[j.sem L β].length) :
    (tbitE q t j i).sem L β = bitNat ys[j.sem L β][i.sem L β] := by
  simp only [tbitE, Ex.sem, sem_addE]
  rw [tabE_sem hL ht j hj, hL, List.append_assoc (A ++ serWords ys),
    wlay_bit A _ ys _ hj _ hi]

theorem tableWordBitE_sem (hL : L q = A ++ serWords ys ++ offsets A.length ys ++ post)
    (hs : s.sem L β = A.length) (ht : t.sem L β = A.length + (serWords ys).length)
    (j i : Ex) :
    (tableWordBitE q s t j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)) := by
  have hL' : L q = A ++ serWords ys ++ (offsets A.length ys ++ post) := by
    rw [hL, List.append_assoc (A ++ serWords ys)]
  simp only [tableWordBitE, Ex.sem, sem_ltE, wcountE_sem hL' hs]
  by_cases hj : j.sem L β < ys.length
  · rw [List.getD_eq_getElem _ _ hj, tlenE_sem hL ht j hj]
    by_cases hi : i.sem L β < ys[j.sem L β].length
    · rw [ite_eq_left hj, ite_eq_right Nat.one_ne_zero, ite_eq_left hi,
        ite_eq_right Nat.one_ne_zero,
        tbitE_sem hL ht j i hj hi, bitNat_wordBit _ _ hi]
    · rw [ite_eq_left hj, ite_eq_right Nat.one_ne_zero, ite_eq_right hi, ite_eq_left rfl,
        bitNat_wordBit_ge ys[j.sem L β] (i.sem L β) (by omega)]
  · rw [ite_eq_right hj, ite_eq_left rfl, List.getD_eq_default _ _ (by omega)]
    exact (bitNat_wordBit_ge [] _ (Nat.zero_le _)).symm

end Sem

section Base

variable {L : ℕ → List ℕ} {q : ℕ} {pre post : List ℕ} {G : CNF} {ys : List Word} {b : Ex}
  {β : List ℕ}

theorem wbaseE_sem (hL : L q = pre ++ serCNF G ++ serWords ys ++ post)
    (hb : b.sem L β = pre.length) : (wbaseE q b).sem L β = (pre ++ serCNF G).length := by
  have h' : L q = pre ++ serCNF G ++ (serWords ys ++ post) := by
    rw [hL]
    simp only [List.append_assoc]
  rw [wbaseE, cend_sem h' β hb, List.length_append]

end Base

section Good

theorem poly_wstepE (q : ℕ) : (wstepE q).PolyBounded := by unfold wstepE; poly_tac

theorem poly_roffE (q : ℕ) {s j : Ex} (hs : s.PolyBounded) (hj : j.PolyBounded) :
    (roffE q s j).PolyBounded := by
  refine poly_fold_add hj (poly_addE hs (poly_num 1)) (poly_wstepE q) (1 + X)
    (fun V L β _ hL i _ a => ?_)
  simp only [wstepE, sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, eval_add,
    eval_X, eval_one]
  have hg : (L q).getD a 0 ≤ V := le_trans (getD_le_enc _ _) (hL q)
  omega

theorem poly_wbaseE (q : ℕ) {b : Ex} (hb : b.PolyBounded) : (wbaseE q b).PolyBounded :=
  poly_cposE q hb (poly_get q hb)

theorem poly_wcountE (q : ℕ) {s : Ex} (hs : s.PolyBounded) : (wcountE q s).PolyBounded :=
  poly_get q hs

theorem poly_wendE (q : ℕ) {s : Ex} (hs : s.PolyBounded) : (wendE q s).PolyBounded :=
  poly_roffE q hs (poly_wcountE q hs)

theorem poly_rlenE (q : ℕ) {s j : Ex} (hs : s.PolyBounded) (hj : j.PolyBounded) :
    (rlenE q s j).PolyBounded :=
  poly_get q (poly_roffE q hs hj)

theorem poly_rbitE (q : ℕ) {s j i : Ex} (hs : s.PolyBounded) (hj : j.PolyBounded)
    (hi : i.PolyBounded) :
    (rbitE q s j i).PolyBounded :=
  poly_get q (poly_addE (poly_roffE q hs hj) (poly_addE (poly_num 1) hi))

theorem poly_wordBitE (q : ℕ) {s j i : Ex} (hs : s.PolyBounded) (hj : j.PolyBounded)
    (hi : i.PolyBounded) :
    (wordBitE q s j i).PolyBounded :=
  poly_ifz (poly_ltE hj (poly_wcountE q hs)) (poly_num 0)
    (poly_ifz (poly_ltE hi (poly_rlenE q hs hj)) (poly_num 0) (poly_rbitE q hs hj hi))

theorem poly_tabE (q : ℕ) {t j : Ex} (ht : t.PolyBounded) (hj : j.PolyBounded) :
    (tabE q t j).PolyBounded :=
  poly_get q (poly_addE ht hj)

theorem poly_tlenE (q : ℕ) {t j : Ex} (ht : t.PolyBounded) (hj : j.PolyBounded) :
    (tlenE q t j).PolyBounded :=
  poly_get q (poly_tabE q ht hj)

theorem poly_tbitE (q : ℕ) {t j i : Ex} (ht : t.PolyBounded) (hj : j.PolyBounded)
    (hi : i.PolyBounded) :
    (tbitE q t j i).PolyBounded :=
  poly_get q (poly_addE (poly_tabE q ht hj) (poly_addE (poly_num 1) hi))

theorem poly_tableWordBitE (q : ℕ) {s t j i : Ex} (hs : s.PolyBounded) (ht : t.PolyBounded)
    (hj : j.PolyBounded)
    (hi : i.PolyBounded) :
    (tableWordBitE q s t j i).PolyBounded :=
  poly_ifz (poly_ltE hj (poly_wcountE q hs)) (poly_num 0)
    (poly_ifz (poly_ltE hi (poly_tlenE q ht hj)) (poly_num 0) (poly_tbitE q ht hj hi))

end Good

end B0015.Poly
