module

public import B0015.Program.Select

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def paddingG (n m : Ex) : Gen :=
  .loop n (cl3G (lift 1 n) true (codeVarE (lift 1 n) (lift 1 m) (.num 0)) false (.bv 0) true)

def copyG (q : ℕ) (s k : Ex) : Gen := .loop k (.push (.get q (addE (lift 1 s) (.bv 0))))

def liftG (q : ℕ) (b : Ex) : Gen :=
  copyG q (addE b (.num 1)) (subE (cposE q b (.get q b)) (addE b (.num 1)))

def frontG (q : ℕ) (b n m : Ex) : Gen := .app (.app (liftG q b) (paddingG n m)) (selectsG n m)

theorem serClauses_map {α : Type} (l : List α) (f : α → Clause) :
    serClauses (l.map f) = l.flatMap fun a => serClause (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, List.flatMap_cons, ← ih]
      rfl

theorem flatMap_unit_map (l : List ℕ) (f : ℕ → ℕ) : l.flatMap (fun i => [f i]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, ih]
      rfl

theorem range_map_getD (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_paddingG {D : ℕ} (n m : Ex) (hm : m.sem L β = 2 ^ D) :
    (paddingG n m).sem L β = serClauses (Search.paddingAt (n.sem L β) D) := by
  have hm' (c : ℕ) : (lift 1 m).sem L (c :: β) = 2 ^ D := by rw [sem_lift1, hm]
  simp only [paddingG, Gen.sem, sem_cl3G, Search.paddingAt, serClauses_map]
  congr 1
  funext i
  rw [sem_codeVarE L (i :: β) _ _ (hm' i), sem_lift1]
  rfl

theorem sem_copyG (q : ℕ) (s k : Ex) :
    (copyG q s k).sem L β =
      (List.range (k.sem L β)).map fun i => (L q).getD (s.sem L β + i) 0 := by
  simp only [copyG, Gen.sem, Ex.sem, sem_addE, sem_lift1, List.getD_cons_zero]
  exact flatMap_unit_map _ _

theorem sem_liftG {q : ℕ} {b : Ex} {pre post : List ℕ} {G : CNF}
    (hL : L q = pre ++ serCNF G ++ post) (hb : b.sem L β = pre.length) :
    (liftG q b).sem L β = serClauses G := by
  have hlen : (serCNF G).length = (serClauses G).length + 1 := by
    simp [serCNF, serClauses]
  have hl : L q = (pre ++ [G.length]) ++ serClauses G ++ post := by
    rw [hL]
    simp [serCNF, serClauses]
  rw [liftG, sem_copyG, sem_subE, cend_sem hL β hb, sem_addE, hb]
  have e : pre.length + (serCNF G).length - (pre.length + (Ex.num 1).sem L β) =
      (serClauses G).length := by
    show pre.length + (serCNF G).length - (pre.length + 1) = _
    omega
  rw [e]
  calc (List.range (serClauses G).length).map
        (fun i => (L q).getD (pre.length + (Ex.num 1).sem L β + i) 0)
      = (List.range (serClauses G).length).map (fun i => (serClauses G).getD i 0) := by
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        rw [hl, show pre.length + (Ex.num 1).sem L β + i = (pre ++ [G.length]).length + i by
          simp only [List.length_append, List.length_singleton]
          rfl, getD_at _ _ _ _ hi']
    _ = serClauses G := range_map_getD _

theorem sem_frontG {D : ℕ} {q : ℕ} {b : Ex} (n m : Ex) {pre post : List ℕ} {G : CNF}
    (hL : L q = pre ++ serCNF G ++ post) (hb : b.sem L β = pre.length)
    (hm : m.sem L β = 2 ^ D) :
    (frontG q b n m).sem L β =
      serClauses (G ++ Search.paddingAt (n.sem L β) D ++ Search.selectsAt (n.sem L β) D) := by
  simp only [frontG, Gen.sem, sem_liftG L β hL hb, sem_paddingG L β n m hm,
    sem_selectsG L β n m hm, serClauses_append]

end Sem

theorem poly_paddingG {n m : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) :
    (paddingG n m).PolyBounded := by
  have hn' := poly_lift hn 1
  have hm' := poly_lift hm 1
  exact poly_loop hn (poly_cl3G hn' (poly_codeVarE hn' hm' (poly_num 0)) (poly_bv 0) _ _ _)

theorem poly_copyG (q : ℕ) {s k : Ex} (hs : s.PolyBounded) (hk : k.PolyBounded) :
    (copyG q s k).PolyBounded :=
  poly_loop hk (poly_push (poly_get q (poly_addE (poly_lift hs 1) (poly_bv 0))))

theorem poly_liftG (q : ℕ) {b : Ex} (hb : b.PolyBounded) : (liftG q b).PolyBounded :=
  poly_copyG q (poly_addE hb (poly_num 1))
    (poly_subE (poly_cposE q hb (poly_get q hb)) (poly_addE hb (poly_num 1)))

theorem poly_frontG (q : ℕ) {b n m : Ex} (hb : b.PolyBounded) (hn : n.PolyBounded)
    (hm : m.PolyBounded) :
    (frontG q b n m).PolyBounded :=
  poly_app (poly_app (poly_liftG q hb) (poly_paddingG hn hm)) (poly_selectsG hn hm)

end B0015.Poly
