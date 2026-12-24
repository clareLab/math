module

public import B0015.Program.Lines

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def bindG (n m c k bit : Ex) : Gen :=
  .loop (minE n k)
    (.app
      (.lett (mulE (.num 2) (lift 1 c))
        (cl3E (lift 2 n) (.num 1) (selectorE (lift 2 n) (lift 2 m) (lift 2 c)) (.num 0) (.bv 1)
          bit))
      (.lett (addE (mulE (.num 2) (lift 1 c)) (.num 1))
        (cl3E (lift 2 n) (.num 0) (selectorE (lift 2 n) (lift 2 m) (lift 2 c)) (.num 1) (.bv 1)
          bit)))

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_bindG {D : ℕ} {tab : ℕ → ℕ → Bool} (n m c k bit : Ex) (hm : m.sem L β = 2 ^ D)
    (hbit : ∀ t i, bit.sem L (t :: i :: β) = bitNat (tab t i)) :
    (bindG n m c k bit).sem L β =
      serClauses (Search.bindAt (n.sem L β) D tab (k.sem L β) (c.sem L β)) := by
  simp only [bindG, Gen.sem, sem_minE, Search.bindAt, serClauses_flatMap]
  congr 1
  funext i
  have hm2 (t : ℕ) : (lift 2 m).sem L (t :: i :: β) = 2 ^ D := by rw [sem_lift2, hm]
  rw [sem_cl3E L _ (A := true) (B := false) rfl rfl (hbit _ _),
    sem_cl3E L _ (A := false) (B := true) rfl rfl (hbit _ _),
    sem_selectorE L _ _ _ (hm2 _), sem_selectorE L _ _ _ (hm2 _)]
  simp only [sem_lift2, sem_mulE, sem_addE, sem_lift1, Ex.sem, List.getD_cons_zero,
    List.getD_cons_succ]
  simp [Search.guard, serClauses]

end Sem

theorem poly_bindG {n m c k bit : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hc : c.PolyBounded)
    (hk : k.PolyBounded)
    (hbit : bit.PolyBounded) : (bindG n m c k bit).PolyBounded := by
  have hn' := poly_lift hn 2
  have hm' := poly_lift hm 2
  have hc' := poly_lift hc 2
  have hc1 := poly_lift hc 1
  exact poly_loop (poly_minE hn hk)
    (poly_app
      (poly_lett (poly_mulE (poly_num 2) hc1)
        (poly_cl3E hn' (poly_num 1) (poly_selectorE hn' hm' hc') (poly_num 0) (poly_bv 1) hbit))
      (poly_lett (poly_addE (poly_mulE (poly_num 2) hc1) (poly_num 1))
        (poly_cl3E hn' (poly_num 0) (poly_selectorE hn' hm' hc') (poly_num 1) (poly_bv 1) hbit)))

end B0015.Poly
