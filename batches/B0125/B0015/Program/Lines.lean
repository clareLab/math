module

public import B0015.Program.Front

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def guardG (p gate z lo hi : Ex) : Gen :=
  .app (cl3E p (.num 1) gate (.num 0) z lo) (cl3E p (.num 0) gate (.num 1) z hi)

def linesG (n d m c : Ex) : Gen :=
  .loop (mulE m m)
    (guardG (lift 1 n) (selectorE (lift 1 n) (lift 1 m) (lift 1 c))
      (codeVarE (lift 1 n) (lift 1 m) (.bv 0))
      (codeBitE (lift 1 d) (lift 1 m) (divE (lift 1 c) (lift 1 m)) (modE (lift 1 c) (lift 1 m))
        (.num 0) (.bv 0))
      (codeBitE (lift 1 d) (lift 1 m) (divE (lift 1 c) (lift 1 m)) (modE (lift 1 c) (lift 1 m))
        (.num 1) (.bv 0)))

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_guardG (p gate z : Ex) {lo hi : Ex} {LO HI : Bool} (hlo : lo.sem L β = bitNat LO)
    (hhi : hi.sem L β = bitNat HI) :
    (guardG p gate z lo hi).sem L β =
      serClauses (Search.guard (p.sem L β) (gate.sem L β) (z.sem L β) LO HI) := by
  rw [guardG, Gen.sem, sem_cl3E L β (A := true) (B := false) rfl rfl hlo,
    sem_cl3E L β (A := false) (B := true) rfl rfl hhi]
  simp [Search.guard, serClauses]

theorem sem_linesG {D : ℕ} (n d m c : Ex) (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D) :
    (linesG n d m c).sem L β =
      serClauses (Search.linesAt (n.sem L β) D (c.sem L β)) := by
  simp only [linesG, Gen.sem, sem_mulE, hm, Search.linesAt, serClauses_flatMap]
  congr 1
  funext r
  have hm' : (lift 1 m).sem L (r :: β) = 2 ^ D := by rw [sem_lift1, hm]
  have hdm : (lift 1 m).sem L (r :: β) = 2 ^ (lift 1 d).sem L (r :: β) := by
    rw [sem_lift1, sem_lift1, hm, hd]
  rw [sem_guardG L (r :: β) _ _ _
    (sem_codeBitE _ _ _ _ _ _ L (r :: β) (P := false) hdm rfl)
    (sem_codeBitE _ _ _ _ _ _ L (r :: β) (P := true) hdm rfl),
    sem_selectorE L (r :: β) _ _ hm', sem_codeVarE L (r :: β) _ _ hm']
  simp only [sem_divE, sem_modE, sem_lift1, hd, hm', Ex.sem, List.getD_cons_zero]

end Sem

theorem poly_guardG {p gate z lo hi : Ex} (hp : p.PolyBounded) (hg : gate.PolyBounded)
    (hz : z.PolyBounded)
    (hlo : lo.PolyBounded)
    (hhi : hi.PolyBounded) : (guardG p gate z lo hi).PolyBounded :=
  poly_app (poly_cl3E hp (poly_num 1) hg (poly_num 0) hz hlo)
    (poly_cl3E hp (poly_num 0) hg (poly_num 1) hz hhi)

theorem poly_linesG {n d m c : Ex} (hn : n.PolyBounded) (hd : d.PolyBounded) (hm : m.PolyBounded)
    (hc : c.PolyBounded) :
    (linesG n d m c).PolyBounded := by
  have hn' := poly_lift hn 1
  have hd' := poly_lift hd 1
  have hm' := poly_lift hm 1
  have hc' := poly_lift hc 1
  exact poly_loop (poly_mulE hm hm)
    (poly_guardG hn' (poly_selectorE hn' hm' hc') (poly_codeVarE hn' hm' (poly_bv 0))
      (poly_codeBitE hd' hm' (poly_divE hc' hm') (poly_modE hc' hm') (poly_num 0) (poly_bv 0))
      (poly_codeBitE hd' hm' (poly_divE hc' hm') (poly_modE hc' hm') (poly_num 1) (poly_bv 0)))

end B0015.Poly
