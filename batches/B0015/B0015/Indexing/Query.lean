module

public import B0015.Indexing.Vars
public import B0015.Indexing.Relabel

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

def varNo (n d : ℕ) (w : Var n d) : ℕ := (numbering n d w).val

theorem varNo_src (i : Fin n) : varNo n d (src i) = i.val := numbering_src i

theorem varNo_polarity : varNo n d polarity = n := numbering_polarity

theorem varNo_uEq (i : Side d) : varNo n d (uEq i) = uEqAt n i.val := numbering_uEq i

theorem varNo_uLe (i : Side d) : varNo n d (uLe i) = uLeAt n d i.val := numbering_uLe i

theorem varNo_vEq (i : Side d) : varNo n d (vEq i) = vEqAt n d i.val := numbering_vEq i

theorem varNo_vLe (i : Side d) : varNo n d (vLe i) = vLeAt n d i.val := numbering_vLe i

theorem varNo_selector (ij : Cell d) :
    varNo n d (selector ij) = selectorAt n d (cellIndex d ij).val := numbering_selector ij

theorem varNo_codeVar (ij : Cell d) :
    varNo n d (codeVar ij) = codeVarAt n d (cellIndex d ij).val := numbering_codeVar ij

def paddingAt (n d : ℕ) : CNF :=
  (List.range n).map fun i => [(n,true), (codeVarAt n d 0,false), (i,true)]

def selectsAt (n d : ℕ) : CNF :=
  oneHotAt n (uEqAt n) (uLeAt n d) (2^d) ++ oneHotAt n (vEqAt n d) (vLeAt n d) (2^d) ++
    (List.range (2^d * 2^d)).flatMap fun c =>
      both n (uEqAt n (c / 2^d)) (vEqAt n d (c % 2^d)) (selectorAt n d c)

def linesAt (n d c : ℕ) : CNF :=
  (List.range (2^d * 2^d)).flatMap fun r =>
    guard n (selectorAt n d c) (codeVarAt n d r) (codeBitAt d (c / 2^d) (c % 2^d) false r)
      (codeBitAt d (c / 2^d) (c % 2^d) true r)

def bindAt (n d : ℕ) (tab : ℕ → ℕ → Bool) (k c : ℕ) : CNF :=
  (List.range (min n k)).flatMap fun i =>
    guard n (selectorAt n d c) i (tab (2 * c) i) (tab (2 * c + 1) i)

def queryAt (n d : ℕ) (G : CNF) (tab : ℕ → ℕ → Bool) (k : ℕ) : CNF :=
  G ++ paddingAt n d ++ selectsAt n d ++
    (List.range (2^d * 2^d)).flatMap fun c => linesAt n d c ++ bindAt n d tab k c

def plain (F : Formula (Fin n)) : CNF := relabel Fin.val F

def rowsAt (rows : List Word) (t i : ℕ) : Bool := (rows.getD t []).getD i false

theorem queryCNF_relabel (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    queryCNF F T k = relabel (varNo n d) (compile F T k) := rfl

theorem lift_relabel (F : Formula (Fin n)) : relabel (varNo n d) (lift d F) = plain F := by
  change relabel (varNo n d) (relabel src F) = _
  rw [relabel_relabel]
  exact relabel_congr (fun i => varNo_src i) F

theorem padding_relabel : relabel (varNo n d) (padding n d) = paddingAt n d := by
  unfold relabel padding paddingAt
  rw [List.map_map]
  apply map_finRange
  intro i
  change [(varNo n d polarity, true), (varNo n d (codeVar (zeroCell d)), false),
    (varNo n d (src i), true)] = _
  rw [varNo_polarity, varNo_codeVar, varNo_src, cellIndex_zero]

theorem selects_relabel : relabel (varNo n d) (selects n d) = selectsAt n d := by
  rw [selects, selectsAt, relabel_append, relabel_append,
    relabel_oneHot (varNo n d) (polarity : Var n d) uEq uLe (uEqAt n)
        (uLeAt n d) varNo_uEq varNo_uLe,
    relabel_oneHot (varNo n d) (polarity : Var n d) vEq vLe (vEqAt n d)
        (vLeAt n d) varNo_vEq varNo_vLe,
    varNo_polarity,
    relabel_flatMap]
  congr 1
  apply flatMap_each
  intro c
  simp only [relabel_both, varNo_polarity, varNo_uEq, varNo_vEq, varNo_selector, cellIndex_symm_fst,
    cellIndex_symm_snd, Equiv.apply_symm_apply]

theorem lines_relabel (c : Fin (2^d * 2^d)) :
    relabel (varNo n d) (lines n d ((cellIndex d).symm c)) = linesAt n d c.val := by
  rw [lines, relabel_flatMap, linesAt]
  apply flatMap_each
  intro r
  simp only [relabel_guard, varNo_polarity, varNo_selector, varNo_codeVar, Equiv.apply_symm_apply,
    codeBit_eq, cellIndex_symm_fst, cellIndex_symm_snd]

theorem bind_relabel {T : Table n d} {tab : ℕ → ℕ → Bool}
    (htab : ∀ (t : Tag d) (i : Fin n), tab (tagIndex d t).val i.val = T t i)
    (k : ℕ) (c : Fin (2^d * 2^d)) :
    relabel (varNo n d) (bind T k ((cellIndex d).symm c)) = bindAt n d tab k c.val := by
  rw [bind, relabel_flatMap, bindAt]
  apply flatMap_prefix
  intro i _
  simp only [relabel_guard, varNo_polarity, varNo_selector, varNo_src, Equiv.apply_symm_apply,
    ← htab, tagIndex_cell_false, tagIndex_cell_true]

theorem queryCNF_eq (F : Formula (Fin n)) (T : Table n d) (k : ℕ) {tab : ℕ → ℕ → Bool}
    (htab : ∀ (t : Tag d) (i : Fin n), tab (tagIndex d t).val i.val = T t i) :
    queryCNF F T k = queryAt n d (plain F) tab k := by
  rw [queryCNF_relabel, compile, queryAt, relabel_append, relabel_append, relabel_append,
    lift_relabel, padding_relabel, selects_relabel, relabel_flatMap]
  congr 1
  apply flatMap_each
  intro c
  rw [relabel_append, lines_relabel, bind_relabel htab]

theorem rowsAt_asTable (xs : List (Vec n)) (full : xs.length = width d) (t : Tag d)
    (i : Fin n) : rowsAt (xs.map List.ofFn) (tagIndex d t).val i.val = asTable xs full t i := by
  have h : (tagIndex d t).val < xs.length := by
    rw [full]
    exact (tagIndex d t).isLt
  unfold rowsAt asTable
  simp [List.getD_eq_getElem?_getD, h]

theorem queryCNF_rows (F : Formula (Fin n)) (xs : List (Vec n)) (full : xs.length = width d)
    (k : ℕ) :
    queryCNF F (asTable xs full) k = queryAt n d (plain F) (rowsAt (xs.map List.ofFn)) k :=
  queryCNF_eq F _ k (rowsAt_asTable xs full)

theorem oneHotAt_length (p : ℕ) (g h : ℕ → ℕ) : (oneHotAt p g h (2^d)).length = 8 * 2^d := by
  have adv (p a b z : ℕ) : (advance p a b z).length = 8 := rfl
  have fin (p a pad : ℕ) : (finish p a pad).length = 4 := rfl
  have hm := Nat.two_pow_pos d
  simp only [oneHotAt, List.length_append, stepGate_length, List.length_flatMap, adv, fin,
    List.map_const', List.sum_replicate_nat, List.length_range]
  omega

theorem queryAt_length (G : CNF) (tab : ℕ → ℕ → Bool) (k : ℕ) :
    (queryAt n d G tab k).length = G.length + n + 16 * 2^d + 6 * (2^d)^2 +
      (2^d)^2 * (2 * (2^d)^2 + 2 * min n k) := by
  have two (p a b : ℕ) (lo hi : Bool) : (guard p a b lo hi).length = 2 := rfl
  simp only [queryAt, paddingAt, selectsAt, linesAt, bindAt, List.length_append,
    List.length_map, List.length_range, oneHotAt_length, List.length_flatMap, both_length, two,
    List.map_const', List.sum_replicate_nat]
  ring

end B0015.Search
