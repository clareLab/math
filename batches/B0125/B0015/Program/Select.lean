module

public import B0015.Program.Gates

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def oneHotAtG (p base m : Ex) : Gen :=
  catG [stepGateG (addE base (.num 0)) p (addE (addE base m) (.num 0)) false,
    .loop (subE m (.num 1))
      (advanceG (lift 1 p) (addE (addE (lift 1 base) (lift 1 m)) (.bv 0))
        (addE (lift 1 base) (addE (.bv 0) (.num 1)))
        (addE (addE (lift 1 base) (lift 1 m)) (addE (.bv 0) (.num 1)))),
    finishG p (addE (addE base m) (subE m (.num 1))) (addE base (.num 0))]

def bothBlockG (n m : Ex) : Gen :=
  .loop (mulE m m)
    (bothG (lift 1 n) (uEqE (lift 1 n) (divE (.bv 0) (lift 1 m)))
      (vEqE (lift 1 n) (lift 1 m) (modE (.bv 0) (lift 1 m)))
      (selectorE (lift 1 n) (lift 1 m) (.bv 0)))

def selectsG (n m : Ex) : Gen :=
  .app (.app (oneHotAtG n (addE n (.num 1)) m)
    (oneHotAtG n (addE (addE n (.num 1)) (mulE (.num 2) m)) m)) (bothBlockG n m)

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_oneHotAtG (p base m : Ex) :
    (oneHotAtG p base m).sem L β =
      serClauses (Search.oneHotAt (p.sem L β) (fun i => base.sem L β + i)
        (fun i => base.sem L β + m.sem L β + i) (m.sem L β)) := by
  simp only [oneHotAtG, sem_catG, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Search.oneHotAt, serClauses_append, serClauses_flatMap, Gen.sem, sem_stepGateG,
    sem_advanceG, sem_finishG, sem_addE, sem_subE, sem_lift1, Ex.sem, List.getD_cons_zero,
    List.append_assoc]

theorem sem_bothBlockG {D : ℕ} (n m : Ex) (hm : m.sem L β = 2 ^ D) :
    (bothBlockG n m).sem L β =
      serClauses ((List.range (2^D * 2^D)).flatMap fun c =>
        Search.both (n.sem L β) (Search.uEqAt (n.sem L β) (c / 2^D))
          (Search.vEqAt (n.sem L β) D (c % 2^D)) (Search.selectorAt (n.sem L β) D c)) := by
  have hm' (c : ℕ) : (lift 1 m).sem L (c :: β) = 2 ^ D := by rw [sem_lift1, hm]
  simp only [bothBlockG, Gen.sem, sem_mulE, hm, serClauses_flatMap, sem_bothG]
  congr 1
  funext c
  rw [sem_uEqE, sem_vEqE L (c :: β) _ _ (hm' c), sem_selectorE L (c :: β) _ _ (hm' c), sem_divE,
    sem_modE, hm', sem_lift1]
  rfl

theorem sem_oneHotAt_uEq {D : ℕ} (n m : Ex) (hm : m.sem L β = 2 ^ D) :
    (oneHotAtG n (addE n (.num 1)) m).sem L β =
      serClauses (Search.oneHotAt (n.sem L β) (Search.uEqAt (n.sem L β))
        (Search.uLeAt (n.sem L β) D) (2^D)) := by
  rw [sem_oneHotAtG, hm]
  rfl

theorem sem_oneHotAt_vEq {D : ℕ} (n m : Ex) (hm : m.sem L β = 2 ^ D) :
    (oneHotAtG n (addE (addE n (.num 1)) (mulE (.num 2) m)) m).sem L β =
      serClauses (Search.oneHotAt (n.sem L β) (Search.vEqAt (n.sem L β) D)
        (Search.vLeAt (n.sem L β) D) (2^D)) := by
  rw [sem_oneHotAtG]
  have e1 : (fun i => (addE (addE n (.num 1)) (mulE (.num 2) m)).sem L β + i) =
      Search.vEqAt (n.sem L β) D := by
    funext i
    simp only [sem_addE, sem_mulE, Ex.sem, hm, Search.vEqAt]
  have e2 : (fun i => (addE (addE n (.num 1)) (mulE (.num 2) m)).sem L β + m.sem L β + i) =
      Search.vLeAt (n.sem L β) D := by
    funext i
    simp only [sem_addE, sem_mulE, Ex.sem, hm, Search.vLeAt]
    omega
  rw [e1, e2, hm]

theorem sem_selectsG {D : ℕ} (n m : Ex) (hm : m.sem L β = 2 ^ D) :
    (selectsG n m).sem L β = serClauses (Search.selectsAt (n.sem L β) D) := by
  simp only [selectsG, Gen.sem, sem_oneHotAt_uEq L β n m hm, sem_oneHotAt_vEq L β n m hm,
    sem_bothBlockG L β n m hm, Search.selectsAt, serClauses_append]

end Sem

theorem poly_oneHotAtG {p base m : Ex} (hp : p.PolyBounded) (hb : base.PolyBounded)
    (hm : m.PolyBounded) :
    (oneHotAtG p base m).PolyBounded := by
  refine poly_catG ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl)
  · exact poly_stepGateG (by poly_tac) hp (by poly_tac) false
  · exact poly_loop (by poly_tac) (poly_advanceG (by poly_tac) (by poly_tac) (by poly_tac)
      (by poly_tac))
  · exact poly_finishG hp (by poly_tac) (by poly_tac)

theorem poly_bothBlockG {n m : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) :
    (bothBlockG n m).PolyBounded := by
  have hn' := poly_lift hn 1
  have hm' := poly_lift hm 1
  exact poly_loop (by poly_tac) (poly_bothG hn' (poly_uEqE hn' (by poly_tac))
    (poly_vEqE hn' hm' (by poly_tac)) (poly_selectorE hn' hm' (poly_bv 0)))

theorem poly_selectsG {n m : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) :
    (selectsG n m).PolyBounded :=
  poly_app (poly_app (poly_oneHotAtG hn (by poly_tac) hm) (poly_oneHotAtG hn (by poly_tac) hm))
    (poly_bothBlockG hn hm)

end B0015.Poly
