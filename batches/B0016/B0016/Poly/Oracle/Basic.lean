module

public import B0016.Poly.Oracle.OracleHead

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

def SplitPoly : Prop :=
  PolyMap (fun p : ℕ × CNF => p.1 :: serCNF p.2) (fun p : ℕ × CNF => p.1 :: serCNF p.2)
    (fun p => splitFold (max p.1 3) p.2)

def oracleIn (x : CNF × Word) : List ℕ := serCNF x.1 ++ serBits x.2

theorem projG_sem (G : CNF) (rest : List ℕ) : projG.sem (inL (serCNF G ++ rest)) [] = serCNF G := by
  have hL : inL (serCNF G ++ rest) 0 = [] ++ serCNF G ++ rest := by simp [inL]
  have h0 := cend_sem (L := inL (serCNF G ++ rest)) (q := 0) (pre := []) (G := G) (b := .num 0)
    (post := rest) hL [] rfl
  simp only [List.length_nil, zero_add] at h0
  simp only [projG, Gen.sem, Ex.sem, List.getD_cons_zero]
  rw [show e0E.sem (inL (serCNF G ++ rest)) [] = (serCNF G).length from h0]
  have := copy_range (inL (serCNF G ++ rest) 0) (serCNF G) 0 (fun j hj => by
    rw [zero_add, hL, List.nil_append, List.getD_append _ _ _ _ hj])
  simpa using this

theorem proj_polyMap : PolyMap oracleIn serCNF Prod.fst :=
  PolyMap.of_gd projG gd_projG (fun x => projG_sem x.1 (serBits x.2))

def preF (x : CNF × Word) :
    (CNF × Word) × ((ℕ × CNF) × ((ℕ × CNF) × List (ℕ × CNF × List ℕ))) :=
  (x, (varCount x.1, cleanG x.1), norm3 x.1, roundList (norm3 x.1).1 (norm3 x.1).2)

def preSer (y : (CNF × Word) × ((ℕ × CNF) × ((ℕ × CNF) × List (ℕ × CNF × List ℕ)))) :
    List ℕ :=
  oracleIn y.1 ++ ((y.2.1.1 :: serCNF y.2.1.2) ++ ((y.2.2.1.1 :: serCNF y.2.2.1.2) ++
    serRounds y.2.2.2))

theorem pre_polyMap (hs : SplitPoly) : PolyMap oracleIn preSer preF := by
  have hn := proj_polyMap.comp (norm3_polyMap_of_split hs)
  have hc := proj_polyMap.comp clean_polyMap
  have ht := hn.comp roundList_polyMap
  exact (PolyMap.id'.pair (hc.pair (hn.pair ht))).congr (fun x => rfl)

theorem preSer_eq (y : (CNF × Word) × ((ℕ × CNF) × ((ℕ × CNF) × List (ℕ × CNF × List ℕ)))) :
    preSer y = A2ser y.1.1 y.1.2 y.2.1.1 y.2.1.2 y.2.2.1.1 y.2.2.1.2 y.2.2.2 := by
  simp [preSer, A2ser, A2gen, oracleIn]

end B0016.Poly
