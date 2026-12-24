module

public import B0015.Program.Bind

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def bodyG (n d m k bit : Ex) : Gen :=
  .loop (mulE m m)
    (.app (linesG (lift 1 n) (lift 1 d) (lift 1 m) (.bv 0))
      (bindG (lift 1 n) (lift 1 m) (.bv 0) (lift 1 k) (Ex.sh 2 1 bit)))

def queryG (q : ℕ) (b n d m k bit : Ex) : Gen := .app (frontG q b n m) (bodyG n d m k bit)

def countE (q : ℕ) (b n m k : Ex) : Ex :=
  addE (addE (addE (addE (.get q b) n) (mulE (.num 16) m)) (mulE (.num 6) (mulE m m)))
    (mulE (mulE m m) (addE (mulE (.num 2) (mulE m m)) (mulE (.num 2) (minE n k))))

def cnfG (q : ℕ) (b n d m k bit : Ex) : Gen :=
  .app (.push (countE q b n m k)) (queryG q b n d m k bit)

def queryCNFG (q : ℕ) (b n k bit : Ex) : Gen := cnfG q b n (depthE n) (sideE n) k bit

theorem serCNF_eq (G : CNF) : serCNF G = G.length :: serClauses G := rfl

theorem getD_head (pre post : List ℕ) (G : CNF) :
    (pre ++ serCNF G ++ post).getD pre.length 0 = G.length := by
  have h := getD_at pre (serCNF G) post 0 (by simp [serCNF])
  rw [Nat.add_zero] at h
  rw [h]
  rfl

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_bodyG {D : ℕ} {tab : ℕ → ℕ → Bool} (n d m k bit : Ex) (hd : d.sem L β = D)
    (hm : m.sem L β = 2 ^ D) (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (bodyG n d m k bit).sem L β =
      serClauses ((List.range (2^D * 2^D)).flatMap fun c =>
        Search.linesAt (n.sem L β) D c ++ Search.bindAt (n.sem L β) D tab (k.sem L β) c) := by
  simp only [bodyG, Gen.sem, sem_mulE, hm, serClauses_flatMap]
  congr 1
  funext c
  have hd' : (lift 1 d).sem L (c :: β) = D := by rw [sem_lift1, hd]
  have hm' : (lift 1 m).sem L (c :: β) = 2 ^ D := by rw [sem_lift1, hm]
  have hbit' : ∀ t i, (Ex.sh 2 1 bit).sem L (t :: i :: c :: β) = bitNat (tab t i) := by
    intro t i
    rw [Ex.sem_sh]
    exact hbit t i
  rw [sem_linesG L (c :: β) _ _ _ _ hd' hm', sem_bindG L (c :: β) _ _ _ _ _ hm' hbit',
    serClauses_append]
  simp only [sem_lift1, Ex.sem, List.getD_cons_zero]

theorem sem_queryG {D q : ℕ} {b : Ex} (n d m k bit : Ex) {pre post : List ℕ} {G : CNF}
    {tab : ℕ → ℕ → Bool} (hL : L q = pre ++ serCNF G ++ post) (hb : b.sem L β = pre.length)
    (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D)
    (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (queryG q b n d m k bit).sem L β =
      serClauses (Search.queryAt (n.sem L β) D G tab (k.sem L β)) := by
  rw [queryG, Gen.sem, sem_frontG L β n m hL hb hm, sem_bodyG L β n d m k bit hd hm hbit,
    Search.queryAt]
  simp only [serClauses_append]

theorem sem_countE {D q : ℕ} {b : Ex} (n m k : Ex) {pre post : List ℕ} {G : CNF}
    (tab : ℕ → ℕ → Bool) (hL : L q = pre ++ serCNF G ++ post) (hb : b.sem L β = pre.length)
    (hm : m.sem L β = 2 ^ D) :
    (countE q b n m k).sem L β = (Search.queryAt (n.sem L β) D G tab (k.sem L β)).length := by
  rw [Search.queryAt_length]
  simp only [countE, sem_addE, sem_mulE, sem_minE, Ex.sem, hL, hb, getD_head, hm]
  ring

theorem sem_cnfG {D q : ℕ} {b : Ex} (n d m k bit : Ex) {pre post : List ℕ} {G : CNF}
    {tab : ℕ → ℕ → Bool} (hL : L q = pre ++ serCNF G ++ post) (hb : b.sem L β = pre.length)
    (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D)
    (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (cnfG q b n d m k bit).sem L β =
      serCNF (Search.queryAt (n.sem L β) D G tab (k.sem L β)) := by
  rw [cnfG, Gen.sem, sem_queryG L β n d m k bit hL hb hd hm hbit, serCNF_eq]
  simp only [Gen.sem, sem_countE L β n m k tab hL hb hm, List.singleton_append]

theorem sem_cnfG_queryCNF {D q N : ℕ} {b : Ex} (n d m k bit : Ex) {pre post : List ℕ}
    (F : Search.Formula (Fin N)) (T : Search.Table N D) {tab : ℕ → ℕ → Bool}
    (htab : ∀ (t : Search.Tag D) (i : Fin N), tab (Search.tagIndex D t).val i.val = T t i)
    (hL : L q = pre ++ serCNF (Search.plain F) ++ post) (hb : b.sem L β = pre.length)
    (hn : n.sem L β = N) (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D)
    (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (cnfG q b n d m k bit).sem L β = serCNF (Search.queryCNF F T (k.sem L β)) := by
  rw [sem_cnfG L β n d m k bit hL hb hd hm hbit, hn, Search.queryCNF_eq F T _ htab]

theorem sem_queryCNFG {q N : ℕ} {b : Ex} (n k bit : Ex) {pre post : List ℕ}
    (F : Search.Formula (Fin N)) (T : Search.Table N (Search.depth N))
    {tab : ℕ → ℕ → Bool}
    (htab : ∀ (t : Search.Tag (Search.depth N)) (i : Fin N),
      tab (Search.tagIndex (Search.depth N) t).val i.val = T t i)
    (hL : L q = pre ++ serCNF (Search.plain F) ++ post) (hb : b.sem L β = pre.length)
    (hn : n.sem L β = N) (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (queryCNFG q b n k bit).sem L β = serCNF (Search.queryCNF F T (k.sem L β)) := by
  have hd : (depthE n).sem L β = Search.depth N := by rw [sem_depthE, hn]
  have hm : (sideE n).sem L β = 2 ^ Search.depth N := by rw [sem_sideE, hn]
  exact sem_cnfG_queryCNF L β n _ _ k bit F T htab hL hb hn hd hm hbit

theorem sem_queryCNFG_rows {q N : ℕ} {b : Ex} (n k bit : Ex) {pre post : List ℕ}
    (F : Search.Formula (Fin N)) (xs : List (Search.Vec N))
    (full : xs.length = Search.width (Search.depth N))
    (hL : L q = pre ++ serCNF (Search.plain F) ++ post) (hb : b.sem L β = pre.length)
    (hn : n.sem L β = N)
    (hbit : ∀ t i, bit.sem L (t :: i :: β) =
      bitNat (Search.rowsAt (xs.map List.ofFn) t i)) :
    (queryCNFG q b n k bit).sem L β =
      serCNF (Search.queryCNF F (Search.asTable xs full) (k.sem L β)) :=
  sem_queryCNFG L β n k bit F _ (Search.rowsAt_asTable xs full) hL hb hn hbit

end Sem

theorem poly_bodyG {n d m k bit : Ex} (hn : n.PolyBounded) (hd : d.PolyBounded) (hm : m.PolyBounded)
    (hk : k.PolyBounded)
    (hbit : bit.PolyBounded) : (bodyG n d m k bit).PolyBounded := by
  have hn' := poly_lift hn 1
  have hd' := poly_lift hd 1
  have hm' := poly_lift hm 1
  have hk' := poly_lift hk 1
  exact poly_loop (poly_mulE hm hm)
    (poly_app (poly_linesG hn' hd' hm' (poly_bv 0))
      (poly_bindG hn' hm' (poly_bv 0) hk' (poly_sh hbit 2 1)))

theorem poly_queryG (q : ℕ) {b n d m k bit : Ex} (hb : b.PolyBounded) (hn : n.PolyBounded)
    (hd : d.PolyBounded)
    (hm : m.PolyBounded) (hk : k.PolyBounded) (hbit : bit.PolyBounded) :
    (queryG q b n d m k bit).PolyBounded :=
  poly_app (poly_frontG q hb hn hm) (poly_bodyG hn hd hm hk hbit)

theorem poly_countE (q : ℕ) {b n m k : Ex} (hb : b.PolyBounded) (hn : n.PolyBounded)
    (hm : m.PolyBounded) (hk : k.PolyBounded) :
    (countE q b n m k).PolyBounded := by
  unfold countE
  poly_tac

theorem poly_cnfG (q : ℕ) {b n d m k bit : Ex} (hb : b.PolyBounded) (hn : n.PolyBounded)
    (hd : d.PolyBounded)
    (hm : m.PolyBounded) (hk : k.PolyBounded) (hbit : bit.PolyBounded) :
    (cnfG q b n d m k bit).PolyBounded :=
  poly_app (poly_push (poly_countE q hb hn hm hk)) (poly_queryG q hb hn hd hm hk hbit)

theorem poly_queryCNFG (q : ℕ) {b n k bit : Ex} (hb : b.PolyBounded) (hn : n.PolyBounded)
    (hk : k.PolyBounded)
    (hbit : bit.PolyBounded) : (queryCNFG q b n k bit).PolyBounded :=
  poly_cnfG q hb hn (poly_depthE hn) (poly_sideE hn) hk hbit

end B0015.Poly
