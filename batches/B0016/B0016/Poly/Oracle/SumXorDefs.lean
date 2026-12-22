module

public import B0016.Poly.Oracle.OracleHead

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Defs

def sumE (n f : Ex) : Ex := .fold n (.num 0) (addE (.bv 1) f)

def xorN (a b : Ex) : Ex := bsumE dE (xorE (tbE (lift 2 a) (.bv 0)) (tbE (lift 2 b) (.bv 0)))

end Defs

section Gd

open Polynomial

theorem gd_sumE {n f : Ex} (hn : n.Gd) (hf : f.Gd) (G : Polynomial ℕ)
    (hG : ∀ V L β, BL β V → LB L V → ∀ i < n.sem L β, ∀ a, f.sem L (i :: a :: β) ≤ G.eval V) :
    (sumE n f).Gd :=
  gd_fold_add hn (gd_num 0) (gd_addE (gd_bv 1) hf) G (fun V L β hβ hL i hi a => by
    have := hG V L β hβ hL i hi a
    simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    omega)

theorem gd_xorN {a b : Ex} (ha : a.Gd) (hb : b.Gd) : (xorN a b).Gd := by
  unfold xorN
  exact gd_bsumE gd_dE (gd_xorE (gd_tbE (gd_lift ha 2) (gd_bv 0)) (gd_tbE (gd_lift hb 2)
    (gd_bv 0)))

end Gd

end B0016.Poly
