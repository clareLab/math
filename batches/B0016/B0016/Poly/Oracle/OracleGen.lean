module

public import B0016.Poly.Oracle.GenCost
public import B0016.Poly.Oracle.Lemmas

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Common

def maxE (a b : Ex) : Ex := .ifz (leE a b) a b

def boolE (a : Ex) : Ex := notE (notE a)

def tsE (dX nX t : Ex) : Ex :=
  addE (mulE (addE dX dX) nX) (mulE (addE (modE t (addE nX (.num 1))) (.num 1))
    (addE (mulE (addE dX dX) (addE (subE (addE nX nX) (.num 1)) (addE nX (.num 1))))
      (addE nX (.num 1))))

def randSumE (dX nX τ : Ex) : Ex :=
  .fold τ (.num 0) (addE (.bv 1) (tsE (lift 2 dX) (lift 2 nX) (.bv 0)))

def powE (e : Ex) : ℕ → Ex
  | 0 => .num 1
  | k + 1 => mulE (powE e k) e

def clogE (x : Ex) : Ex :=
  .fold x (.num 0) (addE (.bv 1) (ltE (cpowE (.bv 0) (lift 2 x)) (lift 2 x)))

end Common

section Rec

def trStep : Ex :=
  addE (addE (cposE 3 (addE (.bv 1) (.num 1)) (.get 3 (addE (.bv 1) (.num 1)))) (.num 1))
    (.get 3 (cposE 3 (addE (.bv 1) (.num 1)) (.get 3 (addE (.bv 1) (.num 1)))))

def cnfEndE (o : Ex) : Ex := cposE 3 (addE o (.num 1)) (.get 3 (addE o (.num 1)))

end Rec

section Gd

open Polynomial

theorem gd_maxE {a b : Ex} (ha : a.Gd) (hb : b.Gd) : (maxE a b).Gd := by unfold maxE; gdt

theorem gd_boolE {a : Ex} (ha : a.Gd) : (boolE a).Gd := by unfold boolE; gdt

theorem gd_tsE {dX nX t : Ex} (hd : dX.Gd) (hn : nX.Gd) (ht : t.Gd) : (tsE dX nX t).Gd := by
  unfold tsE; gdt

theorem tsE_le (dX nX t : Ex) (L : ℕ → List ℕ) (β : List ℕ) (D : ℕ) (hd : dX.sem L β ≤ D)
    (hn : nX.sem L β ≤ D) :
    (tsE dX nX t).sem L β ≤ (D + D) * D + (D + 1) * ((D + D) * (D + D + (D + 1)) + (D + 1)) := by
  simp only [tsE, sem_addE, sem_mulE, sem_modE, sem_subE, Ex.sem]
  have hm : t.sem L β % (nX.sem L β + 1) ≤ D :=
    le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) hn
  gcongr
  omega

theorem gd_randSumE {dX nX τ : Ex} (hd : dX.Gd) (hn : nX.Gd) (hτ : τ.Gd)
    (_ : ∀ L β β', dX.sem L β = dX.sem L β') (_ : ∀ L β β', nX.sem L β = nX.sem L β') :
    (randSumE dX nX τ).Gd := by
  obtain ⟨pd, hpd⟩ := hd.bound
  obtain ⟨pn, hpn⟩ := hn.bound
  have hd2 := gd_lift hd 2
  have hn2 := gd_lift hn 2
  set Dp : Polynomial ℕ := pd + pn + X with hDp
  refine gd_fold_add hτ (gd_num 0) (gd_addE (gd_bv 1) (gd_tsE hd2 hn2 (gd_bv 0)))
    ((Dp + Dp) * Dp + (Dp + 1) * ((Dp + Dp) * (Dp + Dp + (Dp + 1)) + (Dp + 1)))
    (fun V L β hβ hL i _ a => ?_)
  have e1 := hpd V L β hβ hL
  have e2 := hpn V L β hβ hL
  have k := tsE_le (lift 2 dX) (lift 2 nX) (.bv 0) L (i :: a :: β) (Dp.eval V)
    (by rw [sem_lift2, hDp]; simp only [eval_add, eval_X]; omega)
    (by rw [sem_lift2, hDp]; simp only [eval_add, eval_X]; omega)
  simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  have hG : ((Dp + Dp) * Dp + (Dp + 1) * ((Dp + Dp) * (Dp + Dp + (Dp + 1)) + (Dp + 1))).eval V =
      (Dp.eval V + Dp.eval V) * Dp.eval V + (Dp.eval V + 1) * ((Dp.eval V + Dp.eval V) *
        (Dp.eval V + Dp.eval V + (Dp.eval V + 1)) + (Dp.eval V + 1)) := by
    simp only [eval_add, eval_mul, eval_one]
  rw [hG]
  exact Nat.add_le_add_left k a

theorem gd_powE {e : Ex} (he : e.Gd) : ∀ k, (powE e k).Gd
  | 0 => gd_num 1
  | k + 1 => gd_mulE (gd_powE he k) he

theorem gd_clogE {x : Ex} (hx : x.Gd) : (clogE x).Gd := by
  have h2 := gd_lift hx 2
  refine gd_fold_add hx (gd_num 0) (gd_addE (gd_bv 1) (gd_ltE (gd_cpowE (gd_bv 0) h2) h2)) 1
    (fun V L β _ _ i _ a => ?_)
  simp only [sem_addE, sem_ltE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, eval_one]
  split_ifs <;> omega

theorem trStep_le (L : ℕ → List ℕ) (V i a : ℕ) (β : List ℕ) (hL : LB L V) :
    trStep.sem L (i :: a :: β) ≤ a + (3 + V * (1 + 2 * V) + V) := by
  have hc := cposE_le 3 (addE (.bv 1) (.num 1)) (.get 3 (addE (.bv 1) (.num 1))) L (i :: a :: β)
    V hL
  have hg1 : (Ex.get 3 (addE (.bv 1) (.num 1))).sem L (i :: a :: β) ≤ V :=
    le_trans (getD_le_enc _ _) (hL 3)
  have hg2 := le_trans (getD_le_enc (L 3)
    ((cposE 3 (addE (.bv 1) (.num 1)) (.get 3 (addE (.bv 1) (.num 1)))).sem L (i :: a :: β)))
    (hL 3)
  simp only [trStep, sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero] at hc hg1 ⊢
  have : (Ex.get 3 (addE (.bv 1) (.num 1))).sem L (i :: a :: β) * (1 + 2 * V) ≤
      V * (1 + 2 * V) := Nat.mul_le_mul_right _ hg1
  simp only [Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero] at this
  omega

theorem gd_trStep : trStep.Gd := by
  unfold trStep
  have := gd_cposE 3 (b := addE (.bv 1) (.num 1)) (c := .get 3 (addE (.bv 1) (.num 1)))
    (by gdt) (by gdt)
  gdt

theorem gd_cnfEndE {o : Ex} (ho : o.Gd) : (cnfEndE o).Gd :=
  gd_cposE 3 (by gdt) (by gdt)

end Gd

end B0016.Poly
