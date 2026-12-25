module

public import B0015.Interface.Formula

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

theorem queryCNF_vars (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    vars (queryCNF F T k) = Finset.range (size n d) :=
  number_scope (numbering n d) (compile F T k) (compile_occurs F T k)

theorem queryCNF_varCount (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    varCount (queryCNF F T k) = size n d :=
  varCount_eq (queryCNF_vars F T k)

theorem queryCNF_exact {F : Formula (Fin n)} (valid : Exact F) (T : Table n d) (k : ℕ) :
    Exact (queryCNF F T k) :=
  number_exact (numbering n d) (compile_exact F T k valid)

theorem queryCNF_exact3 {F : Formula (Fin n)} (valid : Exact F) (T : Table n d) (k : ℕ) :
    Exact3 (size n d) (queryCNF F T k) := by
  intro c hc
  refine ⟨((queryCNF_exact valid T k) c hc).1, ((queryCNF_exact valid T k) c hc).2, ?_⟩
  intro l hl
  have mem : l.1 ∈ vars (queryCNF F T k) := mem_vars.mpr ⟨c, hc, l, hl, rfl⟩
  rw [queryCNF_vars, Finset.mem_range] at mem
  exact mem

theorem reply_length (guess : CNF → ℕ → Bool) (q : CNF) :
    (reply guess q).length = varCount q := by
  simp [reply]

theorem wordBit_reply (guess : CNF → ℕ → Bool) (q : CNF) {i : ℕ} (h : i < varCount q) :
    wordBit (reply guess q) i = guess q i := by
  simp [wordBit, reply, List.getElem?_range h]

theorem reply_queryCNF_length (guess : CNF → ℕ → Bool) (F : Formula (Fin n)) (T : Table n d)
    (k : ℕ) : (reply guess (queryCNF F T k)).length = size n d := by
  rw [reply_length, queryCNF_varCount]

theorem readVars_reply (guess : CNF → ℕ → Bool) (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    readVars (n := n) (d := d) (wordBit (reply guess (queryCNF F T k))) =
      readVars (guess (queryCNF F T k)) := by
  funext p
  apply wordBit_reply
  rw [queryCNF_varCount]
  exact (numbering n d p).isLt

theorem readAux_reply (guess : CNF → ℕ → Bool) (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    readAux n d (wordBit (reply guess (queryCNF F T k))) =
      readAux n d (guess (queryCNF F T k)) := by
  funext i
  exact congrFun (readVars_reply guess F T k) (.inr i)

theorem prune_reply (guess : CNF → ℕ → Bool) (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    prune F guess T k = lowTag (readAux n d (wordBit (reply guess (queryCNF F T k)))) := by
  rw [readAux_reply]
  rfl

end B0015.Search
