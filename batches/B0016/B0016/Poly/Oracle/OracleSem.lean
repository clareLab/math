module

public import B0016.Poly.Oracle.OracleGen

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Copy

theorem copy_range (K X : List ℕ) (b : ℕ) (h : ∀ j < X.length, K.getD (b + j) 0 = X.getD j 0) :
    (List.range X.length).flatMap (fun j => [K.getD (b + j) 0]) = X := by
  rw [flatMap_single_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [h i h2, List.getD_eq_getElem _ _ h2]

theorem getD_split (A B C : List ℕ) (j : ℕ) (h : j < B.length) :
    (A ++ B ++ C).getD (A.length + j) 0 = B.getD j 0 := getD_at A B C j h

end Copy

section RecView

variable {L : ℕ → List ℕ} {A B : List ℕ} {t : ℕ × CNF × List ℕ}

theorem rec_t1 (hL : L 3 = A ++ serRound t ++ B) :
    (L 3).getD A.length 0 = t.1 := by
  rw [hL, show A.length = A.length + 0 from rfl, getD_split _ _ _ _ (by simp [serRound])]
  simp [serRound]

theorem rec_split (hL : L 3 = A ++ serRound t ++ B) :
    L 3 = (A ++ [t.1]) ++ serCNF t.2.1 ++ (t.2.2.length :: t.2.2 ++ B) := by
  rw [hL]
  simp [serRound]

theorem rec_end (hL : L 3 = A ++ serRound t ++ B) (o : Ex) (β : List ℕ)
    (ho : o.sem L β = A.length) :
    (cnfEndE o).sem L β = A.length + 1 + (serCNF t.2.1).length := by
  have h := cend_sem (q := 3) (b := addE o (.num 1)) (rec_split hL) β
    (by simp [ho, Ex.sem])
  simp only [cnfEndE]
  rw [h]
  simp

theorem rec_np (hL : L 3 = A ++ serRound t ++ B) :
    (L 3).getD (A.length + 1 + (serCNF t.2.1).length) 0 = t.2.2.length := by
  have e : L 3 = (A ++ [t.1] ++ serCNF t.2.1) ++ [t.2.2.length] ++ (t.2.2 ++ B) := by
    rw [rec_split hL]
    simp
  rw [e, show A.length + 1 + (serCNF t.2.1).length =
    (A ++ [t.1] ++ serCNF t.2.1).length + 0 by simp; omega, getD_split _ _ _ _ (by simp)]
  rfl

end RecView

section Rec

variable {s n₀ n S base Tl : ℕ} {X Y : List ℕ} {r : Word} {F : CNF} {L : ℕ → List ℕ}

theorem trStep_eq : trStep = addE (addE (cnfEndE (.bv 1)) (.num 1)) (.get 3 (cnfEndE (.bv 1))) :=
  rfl

theorem roundList_get (τ : ℕ) (h : τ < (roundList n F).length) :
    (roundList n F)[τ] = roundOf n F τ := by
  simp [roundList]

theorem roundList_length : (roundList n F).length = roundCount n := by
  simp [roundList]

theorem serRound_length (t : ℕ × CNF × List ℕ) :
    (serRound t).length = 1 + (serCNF t.2.1).length + 1 + t.2.2.length := by
  simp [serRound]
  omega

theorem tsE_sem (dX nX : Ex) (L : ℕ → List ℕ) (β : List ℕ) (d n' : ℕ)
    (hd : dX.sem L β = d) (hn : nX.sem L β = n') (t : Ex) :
    (tsE dX nX t).sem L β = roundRand d n' F (t.sem L β) := by
  rw [roundRand_eq]
  simp only [tsE, sem_addE, sem_mulE, sem_modE, sem_subE, Ex.sem, hd, hn]

theorem randSumE_sem (dX nX τx : Ex) (L : ℕ → List ℕ) (β : List ℕ) (d n' : ℕ)
    (hd : ∀ β', dX.sem L β' = d) (hn : ∀ β', nX.sem L β' = n') :
    (randSumE dX nX τx).sem L β = randOff d n' F (τx.sem L β) := by
  simp only [randSumE, Ex.sem]
  have e : (fun i a => (addE (.bv 1) (tsE (lift 2 dX) (lift 2 nX) (.bv 0))).sem L (i :: a :: β)) =
      (fun i a => a + roundRand d n' F i) := by
    funext i a
    simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    rw [tsE_sem (F := F) _ _ L _ d n' (by rw [sem_lift2]; exact hd β)
      (by rw [sem_lift2]; exact hn β)]
    rfl
  rw [e, dfold_sum]
  simp [randOff]

end Rec

end B0016.Poly
