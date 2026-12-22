module

public import B0016.Poly.Compose
public import B0016.Leaf.Block
public import B0016.Poly.Oracle.XorSem

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

structure LeafIn : Type where
  σ : RandLayout
  s : ℕ
  n : ℕ
  G : CNF
  pins : List ℕ
  i : ℕ
  u : ℕ
  v : ℕ

def serLeafIn (x : LeafIn) : List ℕ :=
  [x.σ.len, x.σ.vec0, x.σ.vec1, x.σ.pin, x.s, deg x.s, 2 ^ deg x.s, x.n, x.i, x.u, x.v,
    x.pins.length] ++ x.pins ++ serCNF x.G

section Prog

def lfPushes : List Ex → Gen
  | [] => .nil
  | a :: as => .app (.push a) (lfPushes as)

def lfIn (j : ℕ) : Ex := .get 0 (.num j)

def lfP (j : ℕ) : Ex := .get 6 (.num j)

def lfHd (e : Ex) : Ex := .get 4 e

def lfSizeE : Ex := addE (addE (addE (.num 1) (mulE (lfIn 7) (lfIn 5))) (lfIn 11)) (lfIn 6)

def lfQfInG : Gen :=
  .app (lfPushes [lfIn 4, lfIn 7, lfIn 6, lfSizeE, lfIn 11])
    (.app (.loop (lfIn 11) (.push (.get 0 (addE (.num 12) (.bv 0)))))
      (.app (.push lfSizeE) (.app (.loop lfSizeE (.push (.bv 0)))
        (.loop (subE (.len 0) (addE (.num 12) (lfIn 11)))
          (.push (.get 0 (addE (addE (.num 12) (lfIn 11)) (.bv 0))))))))

def lfCnfG : Gen :=
  .app (.push (lfHd (.num 2)))
    (.loop (lfHd (.num 2)) (.loop (.num 7)
      (.push (lfHd (addE (addE (.num 3) (mulE (.num 8) (.bv 1))) (.bv 0))))))

def lfEncE : Ex := sumE (.len 5) (addE (.get 5 (.bv 0)) (.num 1))

noncomputable def lfKE (q : Polynomial ℕ) : Ex := polyE q (addE (lfHd (.num 1)) lfEncE)

noncomputable def lfParG (q : Polynomial ℕ) : Gen :=
  lfPushes [lfIn 5, lfIn 6, lfSizeE, lfHd (.num 1), lfHd (.num 2), lfKE q, lfIn 7, lfIn 11,
    lfIn 0, lfIn 1, lfIn 2, lfIn 3, lfIn 8, lfIn 9, lfIn 10]

def lfMbE (T k k' : Ex) : Ex :=
  Ex.relist (fun _ => 6) (tbE (xmulE modIdxE T (cpowE k' PE)) k)

def lfMbG : Gen :=
  .loop (subE (lfP 1) (.num 1)) (.loop (lfP 0) (.loop (lfP 0)
    (.push (lfMbE (addE (.bv 2) (.num 1)) (.bv 1) (.bv 0)))))

def lfMbT (e k k' : Ex) : Ex := .get 7 (addE (mulE (addE (mulE e (lfP 0)) k) (lfP 0)) k')

def lfCbG : Gen :=
  .loop (subE (lfP 1) (.num 1)) (.loop (lfP 0) (.loop (addE (lfP 0) (.num 1))
    (.push (sumE (.bv 0) (lfMbT (.bv 4) (.bv 3) (.bv 0))))))

def lfCbT (e k k' : Ex) : Ex :=
  .get 8 (addE (mulE (addE (mulE e (lfP 0)) k) (addE (lfP 0) (.num 1))) k')

def lfPG : Gen :=
  .loop (subE (lfP 1) (.num 1)) (.loop (addE (lfP 0) (.num 1))
    (.push (sumE (.bv 0) (addE (.num 5) (mulE (.num 4) (lfCbT (.bv 3) (.bv 0) (lfP 0)))))))

def lfPT (e k : Ex) : Ex := .get 9 (addE (mulE e (addE (lfP 0) (.num 1))) k)

def lfRtT (e : Ex) : Ex := lfPT e (lfP 0)

def lfWdE (e : Ex) : Ex :=
  addE (addE (addE (addE (addE (mulE (lfP 6) (lfRtT e)) (.num 1)) (lfP 1)) (lfP 2)) (lfP 5))
    (lfP 3)

def lfBaseG : Gen :=
  .loop (subE (lfP 1) (.num 1)) (.push (addE (lfP 8) (sumE (.bv 0) (lfWdE (.bv 0)))))

def lfBaseT (e : Ex) : Ex := .get 10 e

def lfQuadG (a i : Ex) : Gen :=
  lfPushes [.num 2, a, i, .num 2, a, addE a (.num 1), .num 2, i, addE a (.num 1), .num 2,
    addE a (.num 2), addE a (.num 3)]

def lfRowG : Gen :=
  .lett (addE (addE (.bv 3) (mulE (.bv 1) (lfRtT (.bv 4)))) (lfPT (.bv 4) (.bv 0)))
    (.app (lfPushes [.num 1,
        mulE (eqE (.bv 2) (lfP 12)) (bitE (addE (.bv 5) (.num 1)) (.bv 1) (lfP 1))])
      (.app (lfQuadG (.bv 0) (addE (addE (lfP 9) (mulE (.bv 2) (lfP 0))) (.bv 1)))
        (.loop (lfP 0) (.ifz (lfMbT (.bv 6) (.bv 2) (.bv 0)) .nil
          (lfQuadG
            (addE (.bv 1) (mulE (.num 4) (addE (.num 1) (lfCbT (.bv 6) (.bv 2) (.bv 0)))))
            (addE (addE (lfP 10) (mulE (.bv 3) (lfP 0))) (.bv 0)))))))

def lfNdE : Ex := mulE (lfP 6) (lfP 0)

def lfCoefE (r w e : Ex) : Ex :=
  addE (addE (addE w (mulE (divE r (lfP 0)) (lfRtT e))) (lfPT e (modE r (lfP 0))))
    (addE (.num 4) (mulE (.num 4) (lfCbT e (modE r (lfP 0)) (lfP 0))))

def lfSrcE (v w₁ w e : Ex) : Ex :=
  .ifz v w₁ (.ifz (leE v lfNdE)
    (.ifz (leE v (addE lfNdE (lfP 7)))
      (addE (addE w₁ (.num 1)) (subE (subE (subE v (.num 1)) lfNdE) (lfP 7)))
      (addE (lfP 11) (subE (subE v (.num 1)) lfNdE)))
    (lfCoefE (subE v (.num 1)) w e))

def lfGuardG : Gen :=
  .loop (lfP 2) (.lett (lfSrcE (.bv 0) (.bv 1) (.bv 2) (.bv 3)) (lfPushes [.num 2, .bv 0, .bv 0]))

def lfWnE (w₁ : Ex) : Ex := addE (addE w₁ (.num 1)) (lfP 1)

def lfOracleG : Gen :=
  .app (lfPushes [.num 3, lfP 3, lfP 4])
    (.app (.loop (lfP 4) (.app (.loop (.num 7)
        (.push (lfHd (addE (addE (.num 3) (mulE (.num 8) (.bv 1))) (.bv 0)))))
      (.lett (lfHd (addE (addE (.num 3) (mulE (.num 8) (.bv 0))) (.num 7)))
        (.push (.ifz (ltE (.bv 0) (lfP 2)) (addE (lfWnE (.bv 2)) (subE (.bv 0) (lfP 2)))
          (lfSrcE (.bv 0) (.bv 2) (.bv 3) (.bv 4)))))))
      (.push (addE (lfWnE (.bv 0)) (lfP 2))))

def lfBlockG : Gen :=
  .lett (lfBaseT (.bv 0)) (.lett (addE (.bv 0) (mulE (lfP 6) (lfRtT (.bv 1))))
    (.app (.loop (lfP 6) (.loop (lfP 0) lfRowG))
      (.app (lfPushes [.num 1, .num 1])
        (.app (.loop (lfP 1) (.push (.num 0)))
          (.app lfGuardG (.app (.loop (lfP 5) (.push (.num 0))) lfOracleG))))))

def lfInstrsG : Gen :=
  .app (.loop (lfP 8) (.push (.num 0))) (.loop (subE (lfP 1) (.num 1)) lfBlockG)

def lfTagE (e b : Ex) : Ex :=
  Ex.relist (fun _ => 6)
    (xorN (.get 0 (.num 13)) (xmulE modIdxE (addE e (.num 1)) (xorN (.get 0 (.num 14)) b)))

def lfOutG : Gen :=
  .lett (addE (lfBaseT (.bv 0)) (mulE (lfP 6) (lfRtT (.bv 0))))
    (.app (.loop (lfP 3) (.push (addE (addE (addE (lfWnE (.bv 1)) (lfP 2)) (lfP 5)) (.bv 0))))
      (.push (addE (addE (.bv 0) (.num 1)) (lfTagE (.bv 1) (.bv 2)))))

def lfCountE : Ex :=
  addE (lfP 8) (sumE (subE (lfP 1) (.num 1))
    (addE (addE (addE (addE (mulE (lfP 6) (lfRtT (.bv 0))) (lfP 1)) (lfP 2)) (lfP 5)) (.num 2)))

def lfFinalG : Gen :=
  .loop (.num 2) (.app (.push lfCountE) (.app (.loop (.len 11) (.push (.get 11 (.bv 0))))
    (.app (.push (mulE (subE (lfP 1) (.num 1)) (addE (lfP 3) (.num 1))))
      (.loop (subE (lfP 1) (.num 1)) lfOutG))))

noncomputable def leafStages (q : Polynomial ℕ) : List Gen :=
  [lfQfInG, genA.relist (fun _ => 1), genB.relist (fun _ => 2), genC.relist (fun _ => 3),
    lfCnfG, lfParG q, lfMbG, lfCbG, lfPG, lfBaseG, lfInstrsG, lfFinalG]

end Prog

section Gd

theorem gd_lfPushes : ∀ (es : List Ex), (∀ e ∈ es, e.Gd) → (lfPushes es).Gd
  | [], _ => ggd_nil
  | e :: es, h => ggd_app (ggd_push (h e (by simp)))
      (gd_lfPushes es (fun a ha => h a (by simp [ha])))

theorem gd_lfIn (j : ℕ) : (lfIn j).Gd := gd_get 0 (gd_num j)

theorem gd_lfP (j : ℕ) : (lfP j).Gd := gd_get 6 (gd_num j)

theorem gd_lfHd {e : Ex} (h : e.Gd) : (lfHd e).Gd := gd_get 4 h

theorem gd_lfSizeE : lfSizeE.Gd := by
  unfold lfSizeE
  have := gd_lfIn 5; have := gd_lfIn 6; have := gd_lfIn 7; have := gd_lfIn 11
  gdt

theorem gd_lfQfInG : lfQfInG.Gd := by
  have h0 := gd_lfIn 4; have h1 := gd_lfIn 7; have h2 := gd_lfIn 6; have h3 := gd_lfIn 11
  have h4 := gd_lfSizeE
  refine ggd_app (gd_lfPushes _ (by simp [*])) (ggd_app (ggd_loop h3 (ggd_push (by gdt)))
    (ggd_app (ggd_push h4) (ggd_app (ggd_loop h4 (ggd_push (gd_bv 0)))
      (ggd_loop (by gdt) (ggd_push (by gdt))))))

theorem gd_lfCnfG : lfCnfG.Gd :=
  ggd_app (ggd_push (gd_lfHd (gd_num 2))) (ggd_loop (gd_lfHd (gd_num 2))
    (ggd_loop (gd_num 7) (ggd_push (gd_lfHd (by gdt)))))

theorem getD_le_lf {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (q i : ℕ) : (L q).getD i 0 ≤ V :=
  le_trans (getD_le_enc _ _) (hL q)

theorem lf_get_le {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (q : ℕ) (a : Ex) (β : List ℕ) :
    (Ex.get q a).sem L β ≤ V :=
  getD_le_lf hL q _

theorem lf_num (L : ℕ → List ℕ) (c : ℕ) (β : List ℕ) : (Ex.num c).sem L β = c := rfl

theorem gd_lfEncE : lfEncE.Gd :=
  gd_sumE (gd_len 5) (by gdt) (Polynomial.X + 1) (fun V L β _ hL i _ a => by
    have := lf_get_le hL 5 (.bv 0) (i :: a :: β)
    simp only [sem_addE, lf_num, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega)

theorem gd_lfKE (q : Polynomial ℕ) : (lfKE q).Gd :=
  gd_polyE q (gd_addE (gd_lfHd (gd_num 1)) gd_lfEncE)

theorem gd_lfParG (q : Polynomial ℕ) : (lfParG q).Gd := by
  refine gd_lfPushes _ ?_
  have := gd_lfIn 0; have := gd_lfIn 1; have := gd_lfIn 2; have := gd_lfIn 3
  have := gd_lfIn 5; have := gd_lfIn 6; have := gd_lfIn 7; have := gd_lfIn 8
  have := gd_lfIn 9; have := gd_lfIn 10; have := gd_lfIn 11
  have := gd_lfHd (gd_num 1); have := gd_lfHd (gd_num 2); have := gd_lfKE q
  have := gd_lfSizeE
  simp [*]

theorem gd_lfMbE {T k k' : Ex} (hT : T.Gd) (hk : k.Gd) (hk' : k'.Gd) : (lfMbE T k k').Gd :=
  Ex.gd_relist _ (gd_tbE (gd_xmulE gd_modIdxE hT (gd_cpowE hk' gd_PE)) hk)

theorem gd_lfMbG : lfMbG.Gd := by
  have := gd_lfP 0; have := gd_lfP 1
  exact ggd_loop (by gdt) (ggd_loop (by gdt) (ggd_loop (by gdt)
    (ggd_push (gd_lfMbE (by gdt) (gd_bv 1) (gd_bv 0)))))

theorem gd_lfMbT {e k k' : Ex} (he : e.Gd) (hk : k.Gd) (hk' : k'.Gd) : (lfMbT e k k').Gd := by
  unfold lfMbT; have := gd_lfP 0; gdt

theorem gd_lfCbT {e k k' : Ex} (he : e.Gd) (hk : k.Gd) (hk' : k'.Gd) : (lfCbT e k k').Gd := by
  unfold lfCbT; have := gd_lfP 0; gdt

theorem gd_lfPT {e k : Ex} (he : e.Gd) (hk : k.Gd) : (lfPT e k).Gd := by
  unfold lfPT; have := gd_lfP 0; gdt

theorem gd_lfRtT {e : Ex} (he : e.Gd) : (lfRtT e).Gd := gd_lfPT he (gd_lfP 0)

theorem gd_lfCbG : lfCbG.Gd := by
  have := gd_lfP 0; have := gd_lfP 1
  refine ggd_loop (by gdt) (ggd_loop (by gdt) (ggd_loop (by gdt) (ggd_push ?_)))
  exact gd_sumE (gd_bv 0) (gd_lfMbT (gd_bv 4) (gd_bv 3) (gd_bv 0)) Polynomial.X
    (fun V L β _ hL i _ a => by
      simpa [lfMbT, Ex.sem] using getD_le_lf hL 7 _)

theorem gd_lfPG : lfPG.Gd := by
  have := gd_lfP 0; have := gd_lfP 1
  refine ggd_loop (by gdt) (ggd_loop (by gdt) (ggd_push ?_))
  refine gd_sumE (gd_bv 0) (by have := gd_lfCbT (gd_bv 3) (gd_bv 0) (gd_lfP 0); gdt)
    (5 + 4 * Polynomial.X) (fun V L β _ hL i _ a => ?_)
  have := lf_get_le hL 8 (addE (mulE (addE (mulE (.bv 3) (lfP 0)) (.bv 0))
    (addE (lfP 0) (.num 1))) (lfP 0)) (i :: a :: β)
  simp only [lfCbT, sem_addE, sem_mulE, lf_num, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

theorem lfWdE_le {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (e : Ex) (β : List ℕ) :
    (lfWdE e).sem L β ≤ V * V + 4 * V + 1 := by
  have h6 := getD_le_lf hL 6 6
  have h9 := getD_le_lf hL 9 ((addE (mulE e (addE (lfP 0) (.num 1))) (lfP 0)).sem L β)
  have h1 := getD_le_lf hL 6 1
  have h2 := getD_le_lf hL 6 2
  have h5 := getD_le_lf hL 6 5
  have h3 := getD_le_lf hL 6 3
  simp only [lfWdE, lfRtT, lfPT, lfP, sem_addE, sem_mulE, Ex.sem] at h9 ⊢
  have := Nat.mul_le_mul h6 h9
  omega

theorem gd_lfWdE {e : Ex} (he : e.Gd) : (lfWdE e).Gd := by
  unfold lfWdE; have := gd_lfRtT he; have := gd_lfP 1; have := gd_lfP 2; have := gd_lfP 3
  have := gd_lfP 5; have := gd_lfP 6; gdt

theorem gd_lfBaseG : lfBaseG.Gd := by
  have := gd_lfP 1; have := gd_lfP 8
  refine ggd_loop (by gdt) (ggd_push (gd_addE (gd_lfP 8) ?_))
  refine gd_sumE (gd_bv 0) (gd_lfWdE (gd_bv 0))
    (Polynomial.X * Polynomial.X + 4 * Polynomial.X + 1) (fun V L β _ hL i _ a => ?_)
  have := lfWdE_le hL (.bv 0) (i :: a :: β)
  simpa using this

theorem gd_lfQuadG {a i : Ex} (ha : a.Gd) (hi : i.Gd) : (lfQuadG a i).Gd := by
  refine gd_lfPushes _ ?_
  have := gd_addE ha (gd_num 1); have := gd_addE ha (gd_num 2); have := gd_addE ha (gd_num 3)
  simp [*, gd_num]

theorem gd_lfRowG : lfRowG.Gd := by
  have := gd_lfP 0; have := gd_lfP 1; have := gd_lfP 9; have := gd_lfP 10; have := gd_lfP 12
  have := gd_lfRtT (gd_bv 4); have := gd_lfPT (gd_bv 4) (gd_bv 0)
  have := gd_lfMbT (gd_bv 6) (gd_bv 2) (gd_bv 0); have := gd_lfCbT (gd_bv 6) (gd_bv 2) (gd_bv 0)
  refine ggd_lett (by gdt) (ggd_app (gd_lfPushes _ ?_) (ggd_app (gd_lfQuadG (gd_bv 0) (by gdt))
    (ggd_loop (by gdt) (ggd_ifz (by gdt) ggd_nil (gd_lfQuadG (by gdt) (by gdt))))))
  have : (mulE (eqE (.bv 2) (lfP 12)) (bitE (addE (.bv 5) (.num 1)) (.bv 1) (lfP 1))).Gd := by
    gdt
  simp [*, gd_num]

theorem gd_lfNdE : lfNdE.Gd := gd_mulE (gd_lfP 6) (gd_lfP 0)

theorem gd_lfCoefE {r w e : Ex} (hr : r.Gd) (hw : w.Gd) (he : e.Gd) : (lfCoefE r w e).Gd := by
  unfold lfCoefE
  have := gd_lfP 0
  have := gd_lfRtT he; have := gd_lfPT he (gd_modE hr (gd_lfP 0))
  have := gd_lfCbT he (gd_modE hr (gd_lfP 0)) (gd_lfP 0)
  gdt

theorem gd_lfSrcE {v w₁ w e : Ex} (hv : v.Gd) (h1 : w₁.Gd) (hw : w.Gd) (he : e.Gd) :
    (lfSrcE v w₁ w e).Gd := by
  unfold lfSrcE
  have := gd_lfNdE; have := gd_lfP 7; have := gd_lfP 11
  have := gd_lfCoefE (gd_subE hv (gd_num 1)) hw he
  gdt

theorem gd_lfGuardG : lfGuardG.Gd :=
  ggd_loop (gd_lfP 2) (ggd_lett (gd_lfSrcE (gd_bv 0) (gd_bv 1) (gd_bv 2) (gd_bv 3))
    (gd_lfPushes _ (by simp [gd_num, gd_bv])))

theorem gd_lfWnE {w : Ex} (h : w.Gd) : (lfWnE w).Gd := by
  unfold lfWnE; have := gd_lfP 1; gdt

theorem gd_lfOracleG : lfOracleG.Gd := by
  have := gd_lfP 2; have := gd_lfP 3; have := gd_lfP 4
  have := gd_lfWnE (gd_bv 0); have := gd_lfWnE (gd_bv 2)
  have := gd_lfSrcE (gd_bv 0) (gd_bv 2) (gd_bv 3) (gd_bv 4)
  refine ggd_app (gd_lfPushes _ (by simp [*, gd_num])) (ggd_app (ggd_loop (gd_lfP 4)
    (ggd_app (ggd_loop (gd_num 7) (ggd_push (gd_lfHd (by gdt))))
      (ggd_lett (gd_lfHd (by gdt)) (ggd_push (by gdt))))) (ggd_push (by gdt)))

theorem gd_lfBlockG : lfBlockG.Gd := by
  have := gd_lfP 0; have := gd_lfP 1; have := gd_lfP 5; have := gd_lfP 6
  have := gd_lfRtT (gd_bv 1)
  exact ggd_lett (gd_get 10 (gd_bv 0)) (ggd_lett (by gdt)
    (ggd_app (ggd_loop (gd_lfP 6) (ggd_loop (gd_lfP 0) gd_lfRowG))
      (ggd_app (gd_lfPushes _ (by simp [gd_num]))
        (ggd_app (ggd_loop (gd_lfP 1) (ggd_push (gd_num 0)))
          (ggd_app gd_lfGuardG (ggd_app (ggd_loop (gd_lfP 5) (ggd_push (gd_num 0)))
            gd_lfOracleG))))))

theorem gd_lfInstrsG : lfInstrsG.Gd := by
  have := gd_lfP 1
  exact ggd_app (ggd_loop (gd_lfP 8) (ggd_push (gd_num 0))) (ggd_loop (by gdt) gd_lfBlockG)

theorem gd_lfTagE {e b : Ex} (he : e.Gd) (hb : b.Gd) : (lfTagE e b).Gd :=
  Ex.gd_relist _ (gd_xorN (gd_get 0 (gd_num 13)) (gd_xmulE gd_modIdxE (gd_addE he (gd_num 1))
    (gd_xorN (gd_get 0 (gd_num 14)) hb)))

theorem gd_lfOutG : lfOutG.Gd := by
  have := gd_lfP 2; have := gd_lfP 3; have := gd_lfP 5; have := gd_lfP 6
  have := gd_lfRtT (gd_bv 0); have := gd_lfWnE (gd_bv 1); have := gd_lfTagE (gd_bv 1) (gd_bv 2)
  have := gd_get 10 (gd_bv 0)
  exact ggd_lett (by unfold lfBaseT; gdt) (ggd_app (ggd_loop (gd_lfP 3) (ggd_push (by gdt)))
    (ggd_push (by gdt)))

theorem gd_lfCountE : lfCountE.Gd := by
  have := gd_lfP 1; have := gd_lfP 8
  refine gd_addE (gd_lfP 8) (gd_sumE (by gdt) ?_
    (Polynomial.X * Polynomial.X + 4 * Polynomial.X + 2) (fun V L β _ hL i _ a => ?_))
  · have := gd_lfRtT (gd_bv 0); have := gd_lfP 2; have := gd_lfP 5; have := gd_lfP 6; gdt
  · have h6 := lf_get_le hL 6 (.num 6) (i :: a :: β)
    have h9 := lf_get_le hL 9 (addE (mulE (.bv 0) (addE (lfP 0) (.num 1))) (lfP 0)) (i :: a :: β)
    have h1 := lf_get_le hL 6 (.num 1) (i :: a :: β)
    have h2 := lf_get_le hL 6 (.num 2) (i :: a :: β)
    have h5 := lf_get_le hL 6 (.num 5) (i :: a :: β)
    have := Nat.mul_le_mul h6 h9
    simp only [lfRtT, lfPT, lfP, sem_addE, sem_mulE, lf_num, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at this ⊢
    omega

theorem gd_lfFinalG : lfFinalG.Gd := by
  have := gd_lfP 1; have := gd_lfP 3
  exact ggd_loop (gd_num 2) (ggd_app (ggd_push gd_lfCountE) (ggd_app (ggd_loop (gd_len 11)
    (ggd_push (gd_get 11 (gd_bv 0)))) (ggd_app (ggd_push (by gdt))
      (ggd_loop (by gdt) gd_lfOutG))))

theorem gd_leafStages (q : Polynomial ℕ) : ∀ g ∈ leafStages q, g.Gd := by
  intro g hg
  simp only [leafStages, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gd_lfQfInG
  · exact Gen.gd_relist _ gd_genA
  · exact Gen.gd_relist _ gd_genB
  · exact Gen.gd_relist _ gd_genC
  · exact gd_lfCnfG
  · exact gd_lfParG q
  · exact gd_lfMbG
  · exact gd_lfCbG
  · exact gd_lfPG
  · exact gd_lfBaseG
  · exact gd_lfInstrsG
  · exact gd_lfFinalG

end Gd

section Lists

theorem lf_pushes_sem (L : ℕ → List ℕ) (β : List ℕ) : ∀ es : List Ex,
    (lfPushes es).sem L β = es.map (fun e => e.sem L β)
  | [] => rfl
  | e :: es => by
      simp only [lfPushes, Gen.sem, lf_pushes_sem L β es, List.map_cons, List.singleton_append]

theorem lf_copy (A B C : List ℕ) :
    (List.range B.length).flatMap (fun k => [(A ++ B ++ C).getD (A.length + k) 0]) = B := by
  rw [flatMap_single_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2]

theorem lf_map_range_getD {α β : Type} (l : List α) (d : α) (g : α → β) :
    (List.range l.length).map (fun i => g (l.getD i d)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih, List.map_cons]

theorem lf_flatMap_range_getD {α β : Type} (l : List α) (d : α) (f : α → List β) :
    (List.range l.length).flatMap (fun i => f (l.getD i d)) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, List.flatMap_cons]

theorem lf_blk8 {α : Type} (f : α → List ℕ) (d : α) : ∀ (ents : List α) (P : List ℕ),
    (∀ e ∈ ents, (f e).length = 8) → ∀ j < ents.length, ∀ m < 8,
      (P ++ ents.flatMap f).getD (P.length + 8 * j + m) 0 = (f (ents.getD j d)).getD m 0
  | [], _, _, j, hj, _, _ => by simp at hj
  | e :: es, P, h, 0, _, m, hm => by
      rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by omega),
        show P.length + 8 * 0 + m - P.length = m by omega,
        List.getD_append _ _ _ _ (by rw [h e (by simp)]; exact hm), List.getD_cons_zero]
  | e :: es, P, h, j + 1, hj, m, hm => by
      rw [List.flatMap_cons, ← List.append_assoc, List.getD_cons_succ]
      have h8 := h e (by simp)
      have := lf_blk8 f d es (P ++ f e) (fun a ha => h a (by simp [ha])) j
        (by simp at hj; omega) m hm
      rw [List.length_append, h8] at this
      rw [← this]
      congr 1
      ring

theorem lf_tab1 (f : ℕ → ℕ) (A a : ℕ) (h : a < A) :
    ((List.range A).flatMap fun a => [f a]).getD a 0 = f a := by
  rw [flatMap_single_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem lf_tab2 (f : ℕ → ℕ → ℕ) (A B a b : ℕ) (ha : a < A) (hb : b < B) :
    ((List.range A).flatMap fun a => (List.range B).flatMap fun b => [f a b]).getD (a * B + b) 0 =
      f a b := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_range _ B (fun a => by
    rw [flatMap_single_eq, List.length_map, List.length_range]) A a b ha hb,
    ← List.getD_eq_getElem?_getD, lf_tab1 _ B b hb]

theorem lf_tab3 (f : ℕ → ℕ → ℕ → ℕ) (A B C a b c : ℕ) (ha : a < A) (hb : b < B) (hc : c < C) :
    ((List.range A).flatMap fun a => (List.range B).flatMap fun b => (List.range C).flatMap
      fun c => [f a b c]).getD ((a * B + b) * C + c) 0 = f a b c := by
  rw [show (a * B + b) * C + c = a * (B * C) + (b * C + c) by ring,
    List.getD_eq_getElem?_getD, getElem?_flatMap_range _ (B * C) (fun a =>
      length_flatMap_range_const _ C (fun b => by
        rw [flatMap_single_eq, List.length_map, List.length_range]) B) A a _ ha
      (by nlinarith), ← List.getD_eq_getElem?_getD, lf_tab2 _ B C b c hb hc]

theorem lf_encLen : ∀ l : List ℕ, (encNats l).length = (l.map (· + 1)).sum
  | [] => rfl
  | a :: l => by
      simp only [encNats, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_singleton, List.map_cons, List.sum_cons] at *
      rw [show (List.flatMap (fun k => List.replicate k true ++ [false]) l).length =
        (encNats l).length from rfl, lf_encLen l]

theorem lf_sum_mul (h : ℕ → ℕ) (d : ℕ) : ∀ l : ℕ,
    ((List.range (l * d)).map (fun r => h (r % d))).sum = l * ((List.range d).map h).sum
  | 0 => by simp
  | l + 1 => by
      rw [show (l + 1) * d = l * d + d by ring, List.range_add, List.map_append, List.sum_append,
        lf_sum_mul h d l, List.map_map]
      have : (List.range d).map ((fun r => h (r % d)) ∘ (l * d + ·)) = (List.range d).map h := by
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_apply]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      rw [this]
      ring

theorem lf_sum_mul_add (h : ℕ → ℕ) (d l k : ℕ) (hk : k ≤ d) :
    ((List.range (l * d + k)).map (fun r => h (r % d))).sum =
      l * ((List.range d).map h).sum + ((List.range k).map h).sum := by
  rw [List.range_add, List.map_append, List.sum_append, lf_sum_mul h d l, List.map_map]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro k' hk'
  rw [List.mem_range] at hk'
  simp only [Function.comp_apply]
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem lf_flatMap_range_mul {α : Type} (F : ℕ → List α) (d : ℕ) : ∀ n : ℕ,
    (List.range (n * d)).flatMap F =
      (List.range n).flatMap (fun l => (List.range d).flatMap (fun k => F (l * d + k)))
  | 0 => by simp
  | n + 1 => by
      rw [show (n + 1) * d = n * d + d by ring, List.range_add, List.flatMap_append,
        lf_flatMap_range_mul F d n, List.range_succ, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton]

theorem lf_filter_length (p : ℕ → Bool) : ∀ d : ℕ,
    ((List.range d).filter p).length = ((List.range d).map (fun k => bitNat (p k))).sum
  | 0 => rfl
  | d + 1 => by
      rw [List.range_succ, List.filter_append, List.length_append, List.map_append,
        List.sum_append, lf_filter_length p d]
      cases h : p d <;> simp [h, bitNat]

theorem lf_filter_enum {α : Type} (p : ℕ → Bool) (F : ℕ → ℕ → List α) : ∀ d : ℕ,
    (List.range d).flatMap (fun k => if p k then
      F ((List.range k).map (fun k' => bitNat (p k'))).sum k else []) =
      (List.range ((List.range d).filter p).length).flatMap
        (fun j => F j (((List.range d).filter p).getD j 0))
  | 0 => rfl
  | d + 1 => by
      rw [List.range_succ, List.flatMap_append, lf_filter_enum p F d, List.filter_append,
        List.flatMap_singleton]
      have hf : List.filter p [d] = if p d then [d] else [] := by
        cases h : p d <;> simp [h]
      rw [hf]
      cases h : p d
      · simp only [Bool.false_eq_true, ite_false, List.append_nil]
      · simp only [ite_true, List.length_append, List.length_singleton, List.range_succ,
          List.flatMap_append, List.flatMap_singleton]
        refine congrArg₂ (· ++ ·) (List.flatMap_congr fun j hj => ?_) ?_
        · rw [List.mem_range] at hj
          rw [List.getD_append _ _ _ _ hj]
        · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero,
            lf_filter_length p d]

end Lists

section Rows

def lfQuad (a i : ℕ) : List ℕ := [2, a, i, 2, a, a + 1, 2, i, a + 1, 2, a + 2, a + 3]

def lfSerRow (wr : ℕ) (b : Bool) (ws : List ℕ) : List ℕ :=
  [1, bitNat b] ++ (List.range ws.length).flatMap (fun j => lfQuad (wr + 4 * j) (ws.getD j 0))

theorem lf_xorFold : ∀ (is : List ℕ) (w a : ℕ), w = a + 1 →
    (xorFold w a is).1.flatMap serInstr =
      (List.range is.length).flatMap (fun j => lfQuad (a + 4 * j) (is.getD j 0)) ∧
      (xorFold w a is).2 = a + 4 * is.length
  | [], w, a, _ => by simp [xorFold]
  | i :: is, w, a, hw => by
      obtain ⟨h1, h2⟩ := lf_xorFold is (w + 4) (w + 3) (by omega)
      subst hw
      simp only [xorFold, List.flatMap_append, h1, h2, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨congrArg₂ (· ++ ·) ?_ (List.flatMap_congr fun j _ => ?_), by ring⟩
      · simp [xorG, serInstr, lfQuad]
      · rw [show a + 1 + 3 + 4 * j = a + 4 * (j + 1) by ring]

theorem lf_xorAll (w : ℕ) (b : Bool) (ws : List ℕ) :
    (xorAllG w b ws).1.flatMap serInstr = lfSerRow w b ws ∧
      (xorAllG w b ws).2 = w + 4 * ws.length := by
  obtain ⟨h1, h2⟩ := lf_xorFold ws (w + 1) w rfl
  constructor
  · simp only [xorAllG, List.flatMap_cons, h1, lfSerRow, serInstr]
  · simp only [xorAllG, h2]

def lfDf : Bool × List ℕ := (false, [])

def lfOff (R : List (Bool × List ℕ)) (r : ℕ) : ℕ :=
  ((List.range r).map (fun r' => 1 + 4 * (R.getD r' lfDf).2.length)).sum

theorem lfOff_zero (R : List (Bool × List ℕ)) : lfOff R 0 = 0 := rfl

theorem lfOff_succ (a : Bool × List ℕ) (R : List (Bool × List ℕ)) (r : ℕ) :
    lfOff (a :: R) (r + 1) = 1 + 4 * a.2.length + lfOff R r := by
  simp only [lfOff, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
    List.getD_cons_zero]
  rfl

theorem lf_rowsG : ∀ (R : List (Bool × List ℕ)) (w : ℕ),
    (rowsG w R).1.flatMap serInstr = (List.range R.length).flatMap (fun r =>
      lfSerRow (w + lfOff R r) (R.getD r lfDf).1 (R.getD r lfDf).2) ∧
    (rowsG w R).2 = (List.range R.length).map (fun r =>
      w + lfOff R r + 4 * (R.getD r lfDf).2.length)
  | [], w => by simp [rowsG]
  | a :: R, w => by
      obtain ⟨h1, h2⟩ := lf_rowsG R (w + (1 + 4 * a.2.length))
      obtain ⟨h3, h4⟩ := lf_xorAll w a.1 a.2
      have e : rowsG w (a :: R) = ((xorAllG w a.1 a.2).1 ++ (rowsG (w + (1 + 4 * a.2.length)) R).1,
          (xorAllG w a.1 a.2).2 :: (rowsG (w + (1 + 4 * a.2.length)) R).2) := by
        simp only [rowsG, xorAllG_length]
      rw [e, List.flatMap_append, h1, h3, h4, h2]
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.map_cons, List.map_map, List.getD_cons_zero, List.getD_cons_succ, lfOff_zero,
        lfOff_succ, Function.comp_def, Nat.succ_eq_add_one, Nat.add_zero, Nat.zero_add,
        Nat.add_assoc]
      exact ⟨trivial, trivial⟩

end Rows

section Spec

def lfMbN (d T k k' : ℕ) : Bool := (fmulN d (modIndex d) T (2 ^ k')).testBit k

def lfCbN (d e k k' : ℕ) : ℕ :=
  ((List.range k').map (fun k'' => bitNat (lfMbN d (e + 1) k k''))).sum

def lfPN (d e k : ℕ) : ℕ := ((List.range k).map (fun k'' => 5 + 4 * lfCbN d e k'' d)).sum

def lfRowSer (d a0 a1 i e w l k : ℕ) : List ℕ :=
  [1, bitNat (decide (l = i) && (e + 1).testBit k)] ++
    (lfQuad (w + l * lfPN d e d + lfPN d e k) (a0 + l * d + k) ++
      (List.range d).flatMap (fun k' => if lfMbN d (e + 1) k k' then
        lfQuad (w + l * lfPN d e d + lfPN d e k + 4 * (1 + lfCbN d e k k')) (a1 + l * d + k')
        else []))

def lfS (x : LeafIn) : ℕ := 1 + x.n * deg x.s + x.pins.length + 2 ^ deg x.s

def lfN (x : LeafIn) : ℕ := qfVars x.s x.n x.G.length

def lfB (x : LeafIn) : ℕ := (qfBody x.s x.n x.G x.pins).length

def lfH (x : LeafIn) : CNF := (qfBody x.s x.n x.G x.pins).map Prod.fst

def lfK (q : Polynomial ℕ) (x : LeafIn) : ℕ := blockLen q (lfN x) (lfH x)

def lfX0 (x : LeafIn) : QfIn := ⟨x.s, x.n, lfS x, x.pins, List.range (lfS x), x.G⟩

def lfHead (x : LeafIn) : List ℕ := qfHead (lfX0 x)

def lfSrcN (x : LeafIn) (e w w₁ v : ℕ) : ℕ :=
  if v = 0 then w₁
  else if v ≤ x.n * deg x.s then
    w + (v - 1) / deg x.s * lfPN (deg x.s) e (deg x.s) + lfPN (deg x.s) e ((v - 1) % deg x.s) +
      (4 + 4 * lfCbN (deg x.s) e ((v - 1) % deg x.s) (deg x.s))
  else if v ≤ x.n * deg x.s + x.pins.length then x.σ.pin + (v - 1 - x.n * deg x.s)
  else w₁ + 1 + (v - 1 - x.n * deg x.s - x.pins.length)

def lfRemapN (x : LeafIn) (e w w₁ val : ℕ) : ℕ :=
  if val < lfS x then lfSrcN x e w w₁ val else w₁ + 1 + 2 ^ deg x.s + (val - lfS x)

def lfBlkSer (q : Polynomial ℕ) (x : LeafIn) (e w : ℕ) : List ℕ :=
  (List.range x.n).flatMap (fun l => (List.range (deg x.s)).flatMap
    (fun k => lfRowSer (deg x.s) x.σ.vec0 x.σ.vec1 x.i e w l k)) ++
  ([1, 1] ++ ((List.range (2 ^ deg x.s)).flatMap (fun _ => [0]) ++
    ((List.range (lfS x)).flatMap (fun v =>
        [2, lfSrcN x e w (w + x.n * lfPN (deg x.s) e (deg x.s)) v,
          lfSrcN x e w (w + x.n * lfPN (deg x.s) e (deg x.s)) v]) ++
      ((List.range (lfK q x)).flatMap (fun _ => [0]) ++
        ([3, lfN x, lfB x] ++ ((List.range (lfB x)).flatMap (fun j =>
          (List.range 7).flatMap (fun m => [(lfHead x).getD (3 + 8 * j + m) 0]) ++
            [lfRemapN x e w (w + x.n * lfPN (deg x.s) e (deg x.s))
              ((lfHead x).getD (3 + 8 * j + 7) 0)]) ++
          [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s + lfS x]))))))

def lfTagN (x : LeafIn) (e b : ℕ) : ℕ :=
  bsum (deg x.s) (fun k => x.u.testBit k ^^ (fmulN (deg x.s) (modIndex (deg x.s)) (e + 1)
    (bsum (deg x.s) (fun k' => x.v.testBit k' ^^ b.testBit k'))).testBit k)

def lfOutSer (q : Polynomial ℕ) (x : LeafIn) (e w b : ℕ) : List ℕ :=
  (List.range (lfN x)).flatMap (fun o =>
      [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s + lfS x + lfK q x + o]) ++
    [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + lfTagN x e b]

def lfWdN (q : Polynomial ℕ) (x : LeafIn) (e : ℕ) : ℕ :=
  x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s + lfS x + lfK q x + lfN x

def lfBaseN (q : Polynomial ℕ) (x : LeafIn) (e : ℕ) : ℕ :=
  x.σ.len + ((List.range e).map (lfWdN q x)).sum

def lfCountN (q : Polynomial ℕ) (x : LeafIn) : ℕ :=
  x.σ.len + ((List.range (2 ^ deg x.s - 1)).map (fun e =>
    x.n * lfPN (deg x.s) e (deg x.s) + 2 ^ deg x.s + lfS x + lfK q x + 2)).sum

end Spec

section Bridge

theorem lf_filt (d e k c : ℕ) (hk : k < d) :
    ((List.finRange d).filter (mulMat d (natBits d (e + 1)) ⟨k, hk⟩)).map (fun k' => c + k'.val) =
      ((List.range d).filter (lfMbN d (e + 1) k)).map (c + ·) := by
  rw [← map_val_finRange d, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro k' _
  exact mulMat_num _ _ _ _

theorem lf_row (σ : RandLayout) (d n i e l k : ℕ) (hl : l < n) (hk : k < d) :
    (coefRows σ d n i (natBits d (e + 1))).getD (l * d + k) lfDf =
      (decide (l = i) && (e + 1).testBit k, (σ.vec0 + l * d + k) ::
        ((List.range d).filter (lfMbN d (e + 1) k)).map (σ.vec1 + l * d + ·)) := by
  rw [List.getD_eq_getElem?_getD, coefRows_getElem? σ d n i _ l k hl hk, Option.getD_some,
    lf_filt]
  rfl

theorem lf_row_len (d e k c i0 : ℕ) :
    (i0 :: ((List.range d).filter (lfMbN d (e + 1) k)).map (c + ·)).length = 1 + lfCbN d e k d := by
  rw [List.length_cons, List.length_map, lf_filter_length]
  unfold lfCbN
  ring

theorem lf_off_coef (σ : RandLayout) (d n i e r : ℕ) (hr : r ≤ n * d) :
    lfOff (coefRows σ d n i (natBits d (e + 1))) r =
      ((List.range r).map (fun r' => 5 + 4 * lfCbN d e (r' % d) d)).sum := by
  unfold lfOff
  congr 1
  apply List.map_congr_left
  intro r' hr'
  rw [List.mem_range] at hr'
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hr
      omega
    · exact h
  have hl : r' / d < n := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hk : r' % d < d := Nat.mod_lt _ hd
  have h := lf_row σ d n i e (r' / d) (r' % d) hl hk
  rw [Nat.div_add_mod'] at h
  rw [h, lf_row_len]
  ring

theorem lf_off_lk (σ : RandLayout) (d n i e l k : ℕ) (hlk : l * d + k ≤ n * d) (hk : k ≤ d) :
    lfOff (coefRows σ d n i (natBits d (e + 1))) (l * d + k) = l * lfPN d e d + lfPN d e k := by
  have h := lf_sum_mul_add (fun k'' => 5 + 4 * lfCbN d e k'' d) d l k hk
  rw [lf_off_coef σ d n i e _ hlk, h]
  rfl

theorem lf_serRow_eq (wr c i0 d : ℕ) (b : Bool) (p : ℕ → Bool) :
    lfSerRow wr b (i0 :: ((List.range d).filter p).map (c + ·)) =
      [1, bitNat b] ++ (lfQuad wr i0 ++ (List.range d).flatMap (fun k' => if p k' then
        lfQuad (wr + 4 * (1 + ((List.range k').map (fun k'' => bitNat (p k''))).sum)) (c + k')
        else [])) := by
  rw [lf_filter_enum p (fun j k' => lfQuad (wr + 4 * (1 + j)) (c + k')) d]
  simp only [lfSerRow, List.length_cons, List.length_map, List.range_succ_eq_map,
    List.flatMap_cons, List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]
  congr 2
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj, Nat.succ_eq_add_one, Nat.add_comm j 1]

theorem lf_rows_ser (σ : RandLayout) (d n i e w : ℕ) :
    (rowsG w (coefRows σ d n i (natBits d (e + 1)))).1.flatMap serInstr =
      (List.range n).flatMap (fun l => (List.range d).flatMap
        (fun k => lfRowSer d σ.vec0 σ.vec1 i e w l k)) := by
  rw [(lf_rowsG _ w).1, coefRows_length, lf_flatMap_range_mul]
  apply List.flatMap_congr
  intro l hl
  rw [List.mem_range] at hl
  apply List.flatMap_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [lf_off_lk σ d n i e l k (by nlinarith) hk.le, lf_row σ d n i e l k hl hk, lf_serRow_eq,
    lfRowSer, ← Nat.add_assoc]
  rfl

theorem lf_rows_len (σ : RandLayout) (d n i e w : ℕ) :
    (rowsG w (coefRows σ d n i (natBits d (e + 1)))).1.length = n * lfPN d e d := by
  rw [rowsG_length, ← lf_map_range_getD _ lfDf]
  have h := lf_off_lk σ d n i e n 0 (by omega) (Nat.zero_le _)
  rw [show lfPN d e 0 = 0 from rfl, Nat.add_zero, Nat.add_zero,
    ← coefRows_length σ d n i (natBits d (e + 1))] at h
  unfold lfOff at h
  exact h

theorem lf_rows_out (σ : RandLayout) (d n i e w r : ℕ) (hr : r < n * d) :
    (rowsG w (coefRows σ d n i (natBits d (e + 1)))).2.getD r 0 =
      w + r / d * lfPN d e d + lfPN d e (r % d) + (4 + 4 * lfCbN d e (r % d) d) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hr
    · exact h
  have hl : r / d < n := (Nat.div_lt_iff_lt_mul hd).2 hr
  have hk : r % d < d := Nat.mod_lt _ hd
  have h1 := lf_off_lk σ d n i e (r / d) (r % d) (by rw [Nat.div_add_mod']; omega) hk.le
  have h2 := lf_row σ d n i e (r / d) (r % d) hl hk
  rw [Nat.div_add_mod'] at h1 h2
  rw [(lf_rowsG _ w).2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by rw [coefRows_length]; exact hr), Option.map_some, Option.getD_some,
    h1, h2, lf_row_len]
  ring

theorem lf_coins (m : ℕ) :
    (List.replicate m Instr.coin).flatMap serInstr = (List.range m).flatMap (fun _ => [0]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      rfl

theorem lf_srcPos_lt (d n np : ℕ) (src : Src) : srcPos d n np src < 1 + n * d + np + 2 ^ d := by
  have := Nat.two_pow_pos d
  cases src with
  | one => simp [srcPos]
  | coef l k =>
      simp only [srcPos]
      split_ifs with h
      · have := mul_add_lt h.1 h.2
        omega
      · omega
  | pin p =>
      simp only [srcPos]
      split_ifs <;> omega
  | tab j =>
      simp only [srcPos]
      split_ifs <;> omega

theorem lf_gb_len3 (s n : ℕ) (G : CNF) (pins : List ℕ) :
    ∀ e ∈ qfBody s n G pins, e.1.length = 3 := by
  intro e he
  simp only [qfBody, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  rw [List.length_map]
  exact symBody_len3 s n G pins e' he'

def lfDg : Clause × Guard := ([], (Src.one, true))

def lfBody0 (x : LeafIn) : List (Clause × ℕ) :=
  (qfBody x.s x.n x.G x.pins).map (fun e => (e.1, gwX (lfX0 x) e.2))

theorem lf_head_eq (x : LeafIn) :
    lfHead x = [3, lfN x, lfB x] ++ (lfBody0 x).flatMap (fun e => serClause e.1 ++ [e.2]) := by
  have h := serInstr_qfOracle (lfX0 x)
  simp only [qfOracle, serInstr] at h
  have h2 := List.append_cancel_right h
  rw [lfHead, ← h2, List.length_map]
  rfl

theorem lf_head_ent (x : LeafIn) (j m : ℕ) (hj : j < lfB x) (hm : m < 8) :
    (lfHead x).getD (3 + 8 * j + m) 0 =
      (serClause ((qfBody x.s x.n x.G x.pins).getD j lfDg).1 ++
        [gwX (lfX0 x) ((qfBody x.s x.n x.G x.pins).getD j lfDg).2]).getD m 0 := by
  have h := lf_blk8 (fun e : Clause × ℕ => serClause e.1 ++ [e.2]) (lfDg.1, gwX (lfX0 x) lfDg.2)
    (lfBody0 x) [3, lfN x, lfB x] (fun e he => by
      simp only [lfBody0, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      simp [serClause_length, lf_gb_len3 _ _ _ _ e' he']) j
    (by simp only [lfBody0, List.length_map]; exact hj) m hm
  rw [lf_head_eq]
  simp only [List.length_cons, List.length_nil] at h
  rw [h, lfBody0]
  rw [show ((lfDg.1, gwX (lfX0 x) lfDg.2) : Clause × ℕ) =
    (fun e : Clause × Guard => (e.1, gwX (lfX0 x) e.2)) lfDg from rfl, List.getD_map]

theorem lf_gb_mem (x : LeafIn) (j : ℕ) (hj : j < lfB x) :
    ((qfBody x.s x.n x.G x.pins).getD j lfDg).1.length = 3 :=
  lf_gb_len3 _ _ _ _ _ (by
    have hj' : j < (qfBody x.s x.n x.G x.pins).length := hj
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj')

theorem lf_head_cl (x : LeafIn) (j : ℕ) (hj : j < lfB x) :
    (List.range 7).flatMap (fun m => [(lfHead x).getD (3 + 8 * j + m) 0]) =
      serClause ((qfBody x.s x.n x.G x.pins).getD j lfDg).1 := by
  have hl : (serClause ((qfBody x.s x.n x.G x.pins).getD j lfDg).1).length = 7 := by
    rw [serClause_length, lf_gb_mem x j hj]
  conv_rhs => rw [← range_copy (serClause ((qfBody x.s x.n x.G x.pins).getD j lfDg).1)]
  rw [hl]
  apply List.flatMap_congr
  intro m hm
  rw [List.mem_range] at hm
  rw [lf_head_ent x j m hj (by omega), List.getD_append _ _ _ _ (by omega)]

theorem lf_head_g (x : LeafIn) (j : ℕ) (hj : j < lfB x) :
    (lfHead x).getD (3 + 8 * j + 7) 0 =
      gwX (lfX0 x) ((qfBody x.s x.n x.G x.pins).getD j lfDg).2 := by
  have hl : (serClause ((qfBody x.s x.n x.G x.pins).getD j lfDg).1).length = 7 := by
    rw [serClause_length, lf_gb_mem x j hj]
  rw [lf_head_ent x j 7 hj (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
  rfl

theorem lf_remap (x : LeafIn) (e w w₁ : ℕ) (srcs : List ℕ)
    (hs : ∀ v < lfS x, lfSrcN x e w w₁ v = srcs.getD v 0) (g : Guard) :
    lfRemapN x e w w₁ (gwX (lfX0 x) g) =
      gwF (deg x.s) x.n x.pins.length srcs (w₁ + 1 + 2 ^ deg x.s) g := by
  obtain ⟨src, bb⟩ := g
  have hp : srcPos (deg x.s) x.n x.pins.length src < lfS x :=
    lf_srcPos_lt (deg x.s) x.n x.pins.length src
  cases bb
  · simp only [gwX, gwF, lfX0, lfRemapN, Bool.false_eq_true, ite_false]
    split_ifs with h
    · omega
    · congr 1
      omega
  · simp only [gwX, gwF, lfX0, lfRemapN, ite_true]
    rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_range]
    split_ifs
    exact hs _ hp

end Bridge

section Block

variable (q : Polynomial ℕ) (x : LeafIn)

theorem lf_c2_len (e w : ℕ) :
    (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2.length =
      x.n * deg x.s := by
  rw [rowsG_out_length, coefRows_length]

theorem lf_srcs (e w v : ℕ) (hv : v < lfS x) :
    lfSrcN x e w (w + x.n * lfPN (deg x.s) e (deg x.s)) v =
      (leafSrcs x.σ (deg x.s) x.pins.length (w + x.n * lfPN (deg x.s) e (deg x.s))
        (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2).getD v 0 := by
  have hc2 := lf_c2_len x e w
  unfold lfS at hv
  unfold lfSrcN
  split_ifs with h0 h1 h2
  · subst h0
    rfl
  · have h := leafSrcs_getD_coef x.σ (deg x.s) x.pins.length
      (w + x.n * lfPN (deg x.s) e (deg x.s))
      (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2 (v - 1)
      (by omega)
    rw [show 1 + (v - 1) = v by omega] at h
    rw [h, ← List.getD_eq_getElem _ 0, lf_rows_out _ _ _ _ _ _ _ (by omega)]
  · have h := leafSrcs_getD_pin x.σ (deg x.s) x.pins.length
      (w + x.n * lfPN (deg x.s) e (deg x.s))
      (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2
      (v - 1 - x.n * deg x.s) (by omega)
    rw [hc2, show 1 + x.n * deg x.s + (v - 1 - x.n * deg x.s) = v by omega] at h
    rw [h]
  · have h := leafSrcs_getD_tab x.σ (deg x.s) x.pins.length
      (w + x.n * lfPN (deg x.s) e (deg x.s))
      (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2
      (v - 1 - x.n * deg x.s - x.pins.length) (by omega)
    rw [hc2, show 1 + x.n * deg x.s + x.pins.length + (v - 1 - x.n * deg x.s - x.pins.length) =
      v by omega] at h
    rw [h]

theorem lf_srcs_len (e w : ℕ) :
    (leafSrcs x.σ (deg x.s) x.pins.length (w + x.n * lfPN (deg x.s) e (deg x.s))
      (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2).length =
      lfS x := by
  rw [leafSrcs_length, lf_c2_len]
  rfl

theorem lf_guard_ser (e w : ℕ) :
    (guardG (leafSrcs x.σ (deg x.s) x.pins.length (w + x.n * lfPN (deg x.s) e (deg x.s))
      (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2)).flatMap
        serInstr =
      (List.range (lfS x)).flatMap (fun v =>
        [2, lfSrcN x e w (w + x.n * lfPN (deg x.s) e (deg x.s)) v,
          lfSrcN x e w (w + x.n * lfPN (deg x.s) e (deg x.s)) v]) := by
  rw [guardG, List.flatMap_map, ← lf_flatMap_range_getD _ 0, lf_srcs_len]
  apply List.flatMap_congr
  intro v hv
  rw [List.mem_range] at hv
  rw [← lf_srcs x e w v hv]
  rfl

theorem lf_serInstr_oracle (N : ℕ) (body : List (Clause × ℕ)) (r : ℕ) :
    serInstr (.oracle N body r) =
      [3, N, body.length] ++ body.flatMap (fun e => serClause e.1 ++ [e.2]) ++ [r] := rfl

theorem lf_oracle_ser (e w : ℕ) :
    serInstr (.oracle (qfVars x.s x.n x.G.length) ((qfBody x.s x.n x.G x.pins).map fun g =>
      (g.1, if g.2.2 then (leafSrcs x.σ (deg x.s) x.pins.length
          (w + x.n * lfPN (deg x.s) e (deg x.s))
          (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2).getD
            (srcPos (deg x.s) x.n x.pins.length g.2.1) 0
        else w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s +
          srcPos (deg x.s) x.n x.pins.length g.2.1))
      (w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s +
        (leafSrcs x.σ (deg x.s) x.pins.length (w + x.n * lfPN (deg x.s) e (deg x.s))
          (rowsG w (coefRows x.σ (deg x.s) x.n x.i (natBits (deg x.s) (e + 1)))).2).length)) =
      [3, lfN x, lfB x] ++ ((List.range (lfB x)).flatMap (fun j =>
          (List.range 7).flatMap (fun m => [(lfHead x).getD (3 + 8 * j + m) 0]) ++
            [lfRemapN x e w (w + x.n * lfPN (deg x.s) e (deg x.s))
              ((lfHead x).getD (3 + 8 * j + 7) 0)]) ++
        [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s + lfS x]) := by
  rw [lf_serInstr_oracle, List.length_map, List.flatMap_map,
    ← lf_flatMap_range_getD (qfBody x.s x.n x.G x.pins) lfDg, lf_srcs_len, List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (List.flatMap_congr fun j hj => ?_) rfl)
  rw [List.mem_range] at hj
  rw [lf_head_cl x j hj, lf_head_g x j hj,
    lf_remap x e w _ _ (fun v hv => lf_srcs x e w v hv)]
  rfl

theorem lf_block (u' v' : Bits (deg x.s)) (b : Bool) (e w : ℕ) :
    (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b w (natBits (deg x.s) (e + 1))).1.flatMap
      serInstr = lfBlkSer q x e w := by
  rw [leafBlock_eq]
  dsimp only
  rw [lf_rows_len]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lf_rows_ser, lf_coins, lf_guard_ser, lf_oracle_ser, List.append_assoc]
  rfl

theorem lf_block_len (u' v' : Bits (deg x.s)) (b : Bool) (e w : ℕ) :
    (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b w (natBits (deg x.s) (e + 1))).1.length =
      x.n * lfPN (deg x.s) e (deg x.s) + 2 ^ deg x.s + lfS x + lfK q x + 2 := by
  rw [leafBlock_eq]
  dsimp only
  rw [lf_rows_len]
  simp only [List.length_append, List.length_replicate, guardG_length, lf_srcs_len,
    List.length_cons, List.length_nil, lf_rows_len]
  unfold lfK lfN lfH
  ring

theorem lf_block_width (u' v' : Bits (deg x.s)) (b : Bool) (e w : ℕ) :
    instrsWidth (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b w
      (natBits (deg x.s) (e + 1))).1 = lfWdN q x e := by
  rw [leafBlock_eq]
  dsimp only
  simp only [instrsWidth_append, instrsWidth_det _ (rowsG_det _ _),
      instrsWidth_det _ (guardG_det _),
    guardG_length, instrsWidth_replicate_coin, instrsWidth_cons, instrsWidth_nil, instrWidth]
  rw [lf_rows_len, lf_srcs_len]
  unfold lfWdN lfK lfN lfH
  ring

theorem lf_block_out (u' v' : Bits (deg x.s)) (b : Bool) (e w : ℕ) :
    (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b w (natBits (deg x.s) (e + 1))).2 =
      (List.range (lfN x)).flatMap (fun o =>
        [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 + 2 ^ deg x.s + lfS x + lfK q x + o]) ++
      [w + x.n * lfPN (deg x.s) e (deg x.s) + 1 +
        tagIdx (deg x.s) u' v' (natBits (deg x.s) (e + 1)) b] := by
  rw [leafBlock_eq]
  dsimp only
  rw [lf_rows_len, lf_srcs_len, flatMap_single_eq]
  rfl

end Block

section Decomp

theorem lf_seq {β : Type} (g : ℕ → β → List Instr × List ℕ) : ∀ (m : ℕ) (T : ℕ → β)
    (wd : ℕ → ℕ), (∀ w e, instrsWidth (g w (T e)).1 = wd e) → ∀ w : ℕ,
    seqBlocks g ((List.range m).map T) w =
      ((List.range m).flatMap (fun e => (g (w + ((List.range e).map wd).sum) (T e)).1),
        (List.range m).flatMap (fun e => (g (w + ((List.range e).map wd).sum) (T e)).2))
  | 0, _, _, _, _ => rfl
  | m + 1, T, wd, h, w => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [seqBlocks]
      rw [h w 0, lf_seq g m (T ∘ Nat.succ) (wd ∘ Nat.succ) (fun w e => h w (e + 1)) (w + wd 0)]
      simp only [List.flatMap_cons, List.flatMap_map, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.sum_cons, Function.comp_def, Nat.succ_eq_add_one, List.range_zero,
        List.map_nil, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem lf_leafS (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (u' v' : Bits (deg x.s))
    (b : Bool) :
    leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ u' v' b =
      ⟨List.replicate x.σ.len .coin ++ (List.range (2 ^ deg x.s - 1)).flatMap (fun e =>
          (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b (lfBaseN q x e)
            (natBits (deg x.s) (e + 1))).1),
        (List.range (2 ^ deg x.s - 1)).flatMap (fun e =>
          (leafBlock q x.σ x.s x.n x.G x.pins x.i u' v' b (lfBaseN q x e)
            (natBits (deg x.s) (e + 1))).2)⟩ := by
  rw [leafS_eq, nonzero_eq, lf_seq _ _ _ (lfWdN q x) (fun w e => lf_block_width q x u' v' b e w)]
  rfl

theorem lf_instrs_ser (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (u' v' : Bits (deg x.s))
    (b : Bool) :
    (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ u' v' b).instrs.flatMap serInstr =
      (List.range x.σ.len).flatMap (fun _ => [0]) ++
        (List.range (2 ^ deg x.s - 1)).flatMap (fun e => lfBlkSer q x e (lfBaseN q x e)) := by
  rw [lf_leafS q x hi, List.flatMap_append, lf_coins, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro e _
  exact lf_block q x u' v' b e _

theorem lf_instrs_len (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (u' v' : Bits (deg x.s))
    (b : Bool) :
    (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ u' v' b).instrs.length = lfCountN q x := by
  rw [lf_leafS q x hi, List.length_append, List.length_replicate, List.length_flatMap, lfCountN]
  congr 2
  apply List.map_congr_left
  intro e _
  exact lf_block_len q x u' v' b e _

theorem lf_tag (d u v e : ℕ) (b : Bool) :
    tagIdx d (natBits d u) (natBits d v) (natBits d (e + 1)) b =
      bsum d (fun k => u.testBit k ^^ (fmulN d (modIndex d) (e + 1)
        (bsum d (fun k' => v.testBit k' ^^ (bitNat b).testBit k'))).testBit k) := by
  rw [tagIdx, B0016.Poly.bitsNat_eq]
  apply bsum_congr
  intro k hk
  simp only [extB, hk, ↓reduceDIte, fadd]
  congr 1
  rw [← B0016.Poly.fmul_num, B0016.Poly.testBit_bitsNat]
  simp only [extB, hk, ↓reduceDIte]
  congr 2
  rw [← B0016.natBits_bitsNat (fadd d (natBits d v) (if b then fone d else fzero d)),
    B0016.Poly.bitsNat_eq]
  congr 1
  apply bsum_congr
  intro k' hk'
  cases b <;> simp [extB, hk', fadd, fone, fzero, natBits, bitNat, one_testBit]

theorem lf_outs (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (b : Bool) :
    (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u) (natBits (deg x.s) x.v)
      b).out = (List.range (2 ^ deg x.s - 1)).flatMap (fun e =>
        lfOutSer q x e (lfBaseN q x e) (bitNat b)) := by
  rw [lf_leafS q x hi]
  apply List.flatMap_congr
  intro e _
  rw [lf_block_out, lf_tag]
  rfl

theorem lf_outs_len (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (b : Bool) :
    (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u) (natBits (deg x.s) x.v)
      b).out.length = (2 ^ deg x.s - 1) * (lfN x + 1) := by
  rw [lf_outs q x hi]
  exact length_flatMap_range_const _ _ (fun e => by simp [lfOutSer]) _

end Decomp

section Tables

def lfPar (q : Polynomial ℕ) (x : LeafIn) : List ℕ :=
  [deg x.s, 2 ^ deg x.s, lfS x, lfN x, lfB x, lfK q x, x.n, x.pins.length, x.σ.len, x.σ.vec0,
    x.σ.vec1, x.σ.pin, x.i, x.u, x.v]

def lfMbL (x : LeafIn) : List ℕ :=
  (List.range (2 ^ deg x.s - 1)).flatMap fun e => (List.range (deg x.s)).flatMap fun k =>
    (List.range (deg x.s)).flatMap fun k' => [bitNat (lfMbN (deg x.s) (e + 1) k k')]

def lfCbL (x : LeafIn) : List ℕ :=
  (List.range (2 ^ deg x.s - 1)).flatMap fun e => (List.range (deg x.s)).flatMap fun k =>
    (List.range (deg x.s + 1)).flatMap fun k' => [lfCbN (deg x.s) e k k']

def lfPL (x : LeafIn) : List ℕ :=
  (List.range (2 ^ deg x.s - 1)).flatMap fun e => (List.range (deg x.s + 1)).flatMap fun k =>
    [lfPN (deg x.s) e k]

def lfBaseL (q : Polynomial ℕ) (x : LeafIn) : List ℕ :=
  (List.range (2 ^ deg x.s - 1)).flatMap fun e => [lfBaseN q x e]

def lfInstrsL (q : Polynomial ℕ) (x : LeafIn) : List ℕ :=
  (List.range x.σ.len).flatMap (fun _ => [0]) ++
    (List.range (2 ^ deg x.s - 1)).flatMap (fun e => lfBlkSer q x e (lfBaseN q x e))

def lfFinalL (q : Polynomial ℕ) (x : LeafIn) : List ℕ :=
  (List.range 2).flatMap fun b => [lfCountN q x] ++ (lfInstrsL q x ++
    ([(2 ^ deg x.s - 1) * (lfN x + 1)] ++
      (List.range (2 ^ deg x.s - 1)).flatMap (fun e => lfOutSer q x e (lfBaseN q x e) b)))

variable {q : Polynomial ℕ} {x : LeafIn} {L : ℕ → List ℕ}

theorem lf_P (hP : L 6 = lfPar q x) (j : ℕ) (β : List ℕ) :
    (lfP j).sem L β = (lfPar q x).getD j 0 := by
  simp only [lfP, Ex.sem, hP]

theorem lf_P0 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 0).sem L β = deg x.s := by
  rw [lf_P hP]
  rfl

theorem lf_P1 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 1).sem L β = 2 ^ deg x.s := by
  rw [lf_P hP]
  rfl

theorem lf_P2 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 2).sem L β = lfS x := by
  rw [lf_P hP]
  rfl

theorem lf_P3 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 3).sem L β = lfN x := by
  rw [lf_P hP]
  rfl

theorem lf_P4 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 4).sem L β = lfB x := by
  rw [lf_P hP]
  rfl

theorem lf_P5 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 5).sem L β = lfK q x := by
  rw [lf_P hP]
  rfl

theorem lf_P6 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 6).sem L β = x.n := by
  rw [lf_P hP]
  rfl

theorem lf_P7 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 7).sem L β = x.pins.length := by
  rw [lf_P hP]
  rfl

theorem lf_P8 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 8).sem L β = x.σ.len := by
  rw [lf_P hP]
  rfl

theorem lf_P9 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 9).sem L β = x.σ.vec0 := by
  rw [lf_P hP]
  rfl

theorem lf_P10 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 10).sem L β = x.σ.vec1 := by
  rw [lf_P hP]
  rfl

theorem lf_P11 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 11).sem L β = x.σ.pin := by
  rw [lf_P hP]
  rfl

theorem lf_P12 (hP : L 6 = lfPar q x) (β : List ℕ) : (lfP 12).sem L β = x.i := by
  rw [lf_P hP]
  rfl

theorem lf_bv (i : ℕ) (β : List ℕ) : (Ex.bv i).sem L β = β.getD i 0 := rfl

theorem lf_mbT (hP : L 6 = lfPar q x) (h7 : L 7 = lfMbL x) (e k k' : Ex) (β : List ℕ)
    (he : e.sem L β < 2 ^ deg x.s - 1) (hk : k.sem L β < deg x.s) (hk' : k'.sem L β < deg x.s) :
    (lfMbT e k k').sem L β =
      bitNat (lfMbN (deg x.s) (e.sem L β + 1) (k.sem L β) (k'.sem L β)) := by
  simp only [lfMbT, Ex.sem.eq_5, sem_addE, sem_mulE, lf_P0 hP, h7]
  exact lf_tab3 (fun a b c => bitNat (lfMbN (deg x.s) (a + 1) b c)) _ _ _ _ _ _ he hk hk'

theorem lf_cbT (hP : L 6 = lfPar q x) (h8 : L 8 = lfCbL x) (e k k' : Ex) (β : List ℕ)
    (he : e.sem L β < 2 ^ deg x.s - 1) (hk : k.sem L β < deg x.s) (hk' : k'.sem L β ≤ deg x.s) :
    (lfCbT e k k').sem L β = lfCbN (deg x.s) (e.sem L β) (k.sem L β) (k'.sem L β) := by
  simp only [lfCbT, Ex.sem.eq_5, sem_addE, sem_mulE, lf_P0 hP, lf_num, h8]
  exact lf_tab3 (fun a b c => lfCbN (deg x.s) a b c) _ _ (deg x.s + 1) _ _ _ he hk (by omega)

theorem lf_PT (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (e k : Ex) (β : List ℕ)
    (he : e.sem L β < 2 ^ deg x.s - 1) (hk : k.sem L β ≤ deg x.s) :
    (lfPT e k).sem L β = lfPN (deg x.s) (e.sem L β) (k.sem L β) := by
  simp only [lfPT, Ex.sem.eq_5, sem_addE, sem_mulE, lf_P0 hP, lf_num, h9]
  exact lf_tab2 (fun a b => lfPN (deg x.s) a b) _ (deg x.s + 1) _ _ he (by omega)

theorem lf_RtT (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (e : Ex) (β : List ℕ)
    (he : e.sem L β < 2 ^ deg x.s - 1) :
    (lfRtT e).sem L β = lfPN (deg x.s) (e.sem L β) (deg x.s) := by
  rw [lfRtT, lf_PT hP h9 e _ β he (by rw [lf_P0 hP]), lf_P0 hP]

theorem lf_baseT (h10 : L 10 = lfBaseL q x) (e : Ex) (β : List ℕ)
    (he : e.sem L β < 2 ^ deg x.s - 1) :
    (lfBaseT e).sem L β = lfBaseN q x (e.sem L β) := by
  simp only [lfBaseT, Ex.sem.eq_5, h10]
  exact lf_tab1 _ _ _ he

end Tables

section Stages

variable {q : Polynomial ℕ} {x : LeafIn} {L : ℕ → List ℕ}

theorem lf_copy' (l A B C : List ℕ) (hl : l = A ++ B ++ C) (a m : ℕ) (ha : a = A.length)
    (hm : m = B.length) : (List.range m).flatMap (fun k => [l.getD (a + k) 0]) = B := by
  subst hl ha hm
  exact lf_copy A B C

theorem lf_in (h0 : L 0 = serLeafIn x) (j : ℕ) (β : List ℕ) :
    (lfIn j).sem L β = (serLeafIn x).getD j 0 := by
  simp only [lfIn, Ex.sem.eq_5, h0, lf_num]

theorem lf_size (h0 : L 0 = serLeafIn x) (β : List ℕ) : lfSizeE.sem L β = lfS x := by
  simp only [lfSizeE, sem_addE, sem_mulE, lf_num, lf_in h0]
  rfl

theorem lf_sem_qfIn (h0 : L 0 = serLeafIn x) (β : List ℕ) :
    lfQfInG.sem L β = serIn (lfX0 x) := by
  have g4 : (serLeafIn x).getD 4 0 = x.s := rfl
  have g6 : (serLeafIn x).getD 6 0 = 2 ^ deg x.s := rfl
  have g7 : (serLeafIn x).getD 7 0 = x.n := rfl
  have g11 : (serLeafIn x).getD 11 0 = x.pins.length := rfl
  simp only [lfQfInG, Gen.sem, lf_pushes_sem, List.map_cons, List.map_nil, lf_in h0, lf_size h0,
    sem_addE, sem_subE, lf_num, lf_bv, List.getD_cons_zero, Ex.sem.eq_5, Ex.sem.eq_7, h0, g4,
    g6, g7, g11, List.flatMap_singleton']
  rw [lf_copy' (serLeafIn x) [x.σ.len, x.σ.vec0, x.σ.vec1, x.σ.pin, x.s, deg x.s, 2 ^ deg x.s,
      x.n, x.i, x.u, x.v, x.pins.length] x.pins (serCNF x.G) rfl 12 x.pins.length rfl rfl,
    lf_copy' (serLeafIn x) ([x.σ.len, x.σ.vec0, x.σ.vec1, x.σ.pin, x.s, deg x.s, 2 ^ deg x.s,
      x.n, x.i, x.u, x.v, x.pins.length] ++ x.pins) (serCNF x.G) [] (by simp [serLeafIn])
      (12 + x.pins.length) _
      (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_comm])
      (by simp [serLeafIn]; omega)]
  simp [serIn, lfX0]

theorem lf_sem_A (h1 : L 1 = serIn (lfX0 x)) (β : List ℕ) :
    (genA.relist (fun _ => 1)).sem L β = outA (lfX0 x) := by
  rw [Gen.sem_relist, Gen.sem_bvd genA (by decide), Gen.sem_inL genA genA_rd]
  simp only [Function.comp_apply, h1]
  exact sem_genA _

set_option maxRecDepth 20000 in
theorem lf_sem_B (h2 : L 2 = outA (lfX0 x)) (β : List ℕ) :
    (genB.relist (fun _ => 2)).sem L β = outB (lfX0 x) := by
  rw [Gen.sem_relist, Gen.sem_bvd genB (by decide), Gen.sem_inL genB genB_rd]
  simp only [Function.comp_apply, h2]
  exact sem_genB _

theorem lf_sem_C (h3 : L 3 = outB (lfX0 x)) (β : List ℕ) :
    (genC.relist (fun _ => 3)).sem L β = lfHead x := by
  rw [Gen.sem_relist, Gen.sem_bvd genC (by decide), Gen.sem_inL genC genC_rd]
  simp only [Function.comp_apply, h3]
  exact qfOracle_eq _

theorem lf_head_B (x : LeafIn) : (lfHead x).getD 2 0 = lfB x := by
  rw [lf_head_eq]
  rfl

theorem lf_head_N (x : LeafIn) : (lfHead x).getD 1 0 = lfN x := by
  rw [lf_head_eq]
  rfl

theorem lf_sem_cnf (h4 : L 4 = lfHead x) (β : List ℕ) : lfCnfG.sem L β = serCNF (lfH x) := by
  simp only [lfCnfG, lfHd, Gen.sem, Ex.sem.eq_5, h4, lf_num, lf_head_B, sem_addE, sem_mulE,
    lf_bv, List.getD_cons_zero, List.getD_cons_succ]
  rw [List.flatMap_congr (fun j hj => lf_head_cl x j (List.mem_range.1 hj)),
    show lfB x = (qfBody x.s x.n x.G x.pins).length from rfl,
    lf_flatMap_range_getD (qfBody x.s x.n x.G x.pins) lfDg (fun e => serClause e.1)]
  simp only [serCNF, lfH, List.length_map, List.flatMap_map, List.singleton_append]

theorem lf_sem_par (h0 : L 0 = serLeafIn x) (h4 : L 4 = lfHead x) (h5 : L 5 = serCNF (lfH x))
    (β : List ℕ) : (lfParG q).sem L β = lfPar q x := by
  have hK : (lfKE q).sem L β = lfK q x := by
    rw [lfKE, sem_polyE, sem_addE]
    simp only [lfHd, Ex.sem.eq_5, h4, lf_num, lf_head_N]
    rw [lfEncE, sumE_sem (.len 5) _ β (fun i => (L 5).getD i 0 + 1) (fun i _ a => by
      simp only [sem_addE, Ex.sem.eq_5, lf_bv, lf_num, List.getD_cons_zero])]
    simp only [Ex.sem.eq_7, h5]
    rw [lf_map_range_getD (serCNF (lfH x)) 0 (· + 1), ← lf_encLen]
    rfl
  simp only [lfParG, lf_pushes_sem, List.map_cons, List.map_nil, lf_in h0, lf_size h0, hK, lfHd,
    Ex.sem.eq_5, h4, lf_num, lf_head_N, lf_head_B]
  rfl

theorem lf_mbE (hP : L 6 = lfPar q x) (T k k' : Ex) (β : List ℕ)
    (hk : k.sem (L ∘ fun _ => 6) β < deg x.s) (hk' : k'.sem (L ∘ fun _ => 6) β < deg x.s) :
    (lfMbE T k k').sem L β = bitNat (lfMbN (deg x.s) (T.sem (L ∘ fun _ => 6) β)
      (k.sem (L ∘ fun _ => 6) β) (k'.sem (L ∘ fun _ => 6) β)) := by
  have hd : DOK (L ∘ fun _ => 6) (deg x.s) := by
    constructor
    · simp only [Function.comp_apply, hP]
      rfl
    · simp only [Function.comp_apply, hP]
      rfl
  rw [lfMbE, Ex.sem_relist, tb_val hd _ _ _ hk.le, xmul_sem hd, modIdx_sem hd, sem_cpowE,
    PE_sem hd, min_eq_left (Nat.pow_le_pow_right (by norm_num) hk'.le)]
  rfl

theorem lf_sem_mb (hP : L 6 = lfPar q x) (β : List ℕ) : lfMbG.sem L β = lfMbL x := by
  simp only [lfMbG, Gen.sem, sem_subE, lf_P0 hP, lf_P1 hP, lf_num, lfMbL]
  apply List.flatMap_congr
  intro e _
  apply List.flatMap_congr
  intro k hk
  apply List.flatMap_congr
  intro k' hk'
  rw [List.mem_range] at hk hk'
  rw [lf_mbE hP (addE (.bv 2) (.num 1)) (.bv 1) (.bv 0) (k' :: k :: e :: β) hk hk']
  rfl

theorem lf_sem_cb (hP : L 6 = lfPar q x) (h7 : L 7 = lfMbL x) (β : List ℕ) :
    lfCbG.sem L β = lfCbL x := by
  simp only [lfCbG, Gen.sem, sem_subE, sem_addE, lf_P0 hP, lf_P1 hP, lf_num, lfCbL]
  apply List.flatMap_congr
  intro e he
  apply List.flatMap_congr
  intro k hk
  apply List.flatMap_congr
  intro k' hk'
  rw [List.mem_range] at he hk hk'
  rw [sumE_sem (.bv 0) _ _ (fun k'' => bitNat (lfMbN (deg x.s) (e + 1) k k''))
    (fun k'' hk'' a => lf_mbT hP h7 (.bv 4) (.bv 3) (.bv 0) (k'' :: a :: k' :: k :: e :: β) he hk
      (by
        simp only [lf_bv, List.getD_cons_zero] at hk'' ⊢
        omega))]
  rfl

theorem lf_sem_P (hP : L 6 = lfPar q x) (h8 : L 8 = lfCbL x) (β : List ℕ) :
    lfPG.sem L β = lfPL x := by
  simp only [lfPG, Gen.sem, sem_subE, sem_addE, lf_P0 hP, lf_P1 hP, lf_num, lfPL]
  apply List.flatMap_congr
  intro e he
  apply List.flatMap_congr
  intro k hk
  rw [List.mem_range] at he hk
  rw [sumE_sem (.bv 0) _ _ (fun k'' => 5 + 4 * lfCbN (deg x.s) e k'' (deg x.s))
    (fun k'' hk'' a => by
      rw [sem_addE, sem_mulE, lf_cbT hP h8 (.bv 3) (.bv 0) (lfP 0) (k'' :: a :: k :: e :: β) he
        (by
          simp only [lf_bv, List.getD_cons_zero] at hk'' ⊢
          omega) (by rw [lf_P0 hP]), lf_P0 hP]
      rfl)]
  rfl

theorem lf_sem_base (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (β : List ℕ) :
    lfBaseG.sem L β = lfBaseL q x := by
  simp only [lfBaseG, Gen.sem, sem_subE, lf_P1 hP, lf_num, lfBaseL]
  apply List.flatMap_congr
  intro e he
  rw [List.mem_range] at he
  rw [sem_addE, lf_P8 hP, sumE_sem (.bv 0) _ _ (lfWdN q x) (fun e' he' a => by
    have hr := lf_RtT hP h9 (.bv 0) (e' :: a :: e :: β) (by
      simp only [lf_bv, List.getD_cons_zero] at he' ⊢
      omega)
    simp only [lfWdE, sem_addE, sem_mulE, lf_P6 hP, lf_P1 hP, lf_P2 hP, lf_P5 hP, lf_P3 hP,
      lf_num, hr]
    rfl)]
  rfl

theorem lf_sem_quad (a i : Ex) (β : List ℕ) :
    (lfQuadG a i).sem L β = lfQuad (a.sem L β) (i.sem L β) := by
  simp only [lfQuadG, lf_pushes_sem, List.map_cons, List.map_nil, sem_addE, lf_num, lfQuad]

end Stages

section Instrs

variable {q : Polynomial ℕ} {x : LeafIn} {L : ℕ → List ℕ}

theorem lf_sem_row (hP : L 6 = lfPar q x) (h7 : L 7 = lfMbL x) (h8 : L 8 = lfCbL x)
    (h9 : L 9 = lfPL x) (e w w₁ l k : ℕ) (β : List ℕ) (he : e < 2 ^ deg x.s - 1)
    (hk : k < deg x.s) :
    lfRowG.sem L (k :: l :: w₁ :: w :: e :: β) =
      lfRowSer (deg x.s) x.σ.vec0 x.σ.vec1 x.i e w l k := by
  have hwr : (addE (addE (.bv 3) (mulE (.bv 1) (lfRtT (.bv 4)))) (lfPT (.bv 4) (.bv 0))).sem L
      (k :: l :: w₁ :: w :: e :: β) = w + l * lfPN (deg x.s) e (deg x.s) + lfPN (deg x.s) e k := by
    rw [sem_addE, sem_addE, sem_mulE, lf_RtT hP h9 (.bv 4) (k :: l :: w₁ :: w :: e :: β) he,
      lf_PT hP h9 (.bv 4) (.bv 0) (k :: l :: w₁ :: w :: e :: β) he hk.le]
    rfl
  have hbit : (mulE (eqE (.bv 2) (lfP 12)) (bitE (addE (.bv 5) (.num 1)) (.bv 1) (lfP 1))).sem L
      ((w + l * lfPN (deg x.s) e (deg x.s) + lfPN (deg x.s) e k) :: k :: l :: w₁ :: w :: e :: β) =
      bitNat (decide (l = x.i) && (e + 1).testBit k) := by
    rw [sem_mulE, sem_eqE, sem_bitE, sem_addE, lf_P12 hP, lf_P1 hP]
    simp only [lf_bv, lf_num, List.getD_cons_zero, List.getD_cons_succ]
    rw [bit_eq _ _ _ (Nat.pow_le_pow_right (by norm_num) hk.le)]
    by_cases h : l = x.i <;> cases (e + 1).testBit k <;> simp [h, bitNat]
  rw [lfRowG, Gen.sem.eq_6, hwr, Gen.sem.eq_3, lf_pushes_sem, Gen.sem.eq_3, lf_sem_quad,
    Gen.sem.eq_4, lf_P0 hP]
  simp only [List.map_cons, List.map_nil, lf_num, hbit]
  rw [lfRowSer]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ (List.flatMap_congr fun k' hk' => ?_))
  · simp only [sem_addE, sem_mulE, lf_P9 hP, lf_P0 hP, lf_bv, List.getD_cons_zero,
      List.getD_cons_succ]
  · rw [List.mem_range] at hk'
    rw [Gen.sem.eq_5, lf_mbT hP h7 (.bv 6) (.bv 2) (.bv 0) (k' ::
      (w + l * lfPN (deg x.s) e (deg x.s) + lfPN (deg x.s) e k) :: k :: l :: w₁ :: w :: e :: β)
      he hk hk']
    simp only [lf_bv, List.getD_cons_zero, List.getD_cons_succ]
    cases hm : lfMbN (deg x.s) (e + 1) k k'
    · simp [bitNat, Gen.sem]
    · simp only [bitNat, ite_true, one_ne_zero, ite_false, lf_sem_quad]
      rw [sem_addE, sem_mulE, sem_addE, lf_cbT hP h8 (.bv 6) (.bv 2) (.bv 0) (k' ::
        (w + l * lfPN (deg x.s) e (deg x.s) + lfPN (deg x.s) e k) :: k :: l :: w₁ :: w :: e :: β)
        he hk hk'.le]
      simp only [sem_addE, sem_mulE, lf_P10 hP, lf_P0 hP, lf_bv, lf_num, List.getD_cons_zero,
        List.getD_cons_succ]

theorem lf_sem_coef (hP : L 6 = lfPar q x) (h8 : L 8 = lfCbL x) (h9 : L 9 = lfPL x)
    (r w e : Ex) (β : List ℕ) (he : e.sem L β < 2 ^ deg x.s - 1)
    (hr : r.sem L β < x.n * deg x.s) :
    (lfCoefE r w e).sem L β = w.sem L β + r.sem L β / deg x.s * lfPN (deg x.s) (e.sem L β)
      (deg x.s) + lfPN (deg x.s) (e.sem L β) (r.sem L β % deg x.s) +
      (4 + 4 * lfCbN (deg x.s) (e.sem L β) (r.sem L β % deg x.s) (deg x.s)) := by
  have hd : 0 < deg x.s := by
    rcases Nat.eq_zero_or_pos (deg x.s) with h | h
    · rw [h, Nat.mul_zero] at hr
      omega
    · exact h
  have hm : (modE r (lfP 0)).sem L β < deg x.s := by
    rw [sem_modE, lf_P0 hP]
    exact Nat.mod_lt _ hd
  rw [lfCoefE, sem_addE, sem_addE, sem_addE, sem_mulE, sem_divE, lf_RtT hP h9 e _ he,
    lf_PT hP h9 e _ _ he hm.le, sem_addE, sem_mulE, lf_cbT hP h8 e _ _ _ he hm (by rw [lf_P0 hP]),
    sem_modE, lf_P0 hP]
  rfl

theorem lf_sem_src (hP : L 6 = lfPar q x) (h8 : L 8 = lfCbL x) (h9 : L 9 = lfPL x)
    (v w₁ w e : Ex) (β : List ℕ) (he : e.sem L β < 2 ^ deg x.s - 1) :
    (lfSrcE v w₁ w e).sem L β = lfSrcN x (e.sem L β) (w.sem L β) (w₁.sem L β) (v.sem L β) := by
  have hnd : lfNdE.sem L β = x.n * deg x.s := by
    rw [lfNdE, sem_mulE, lf_P6 hP, lf_P0 hP]
  rw [lfSrcE, Ex.sem.eq_4, lfSrcN]
  by_cases h0 : v.sem L β = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, Ex.sem.eq_4, sem_leE, hnd]
    by_cases h1 : v.sem L β ≤ x.n * deg x.s
    · rw [ite_eq_left h1, ite_eq_right one_ne_zero, ite_eq_left h1,
        lf_sem_coef hP h8 h9 _ _ _ _ he (by rw [sem_subE, lf_num]; omega), sem_subE, lf_num]
    · rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, Ex.sem.eq_4, sem_leE, sem_addE, hnd,
        lf_P7 hP]
      by_cases h2 : v.sem L β ≤ x.n * deg x.s + x.pins.length
      · rw [ite_eq_left h2, ite_eq_right one_ne_zero, ite_eq_left h2, sem_addE, lf_P11 hP,
          sem_subE, sem_subE, lf_num, hnd]
      · rw [ite_eq_right h2, ite_eq_left rfl, ite_eq_right h2, sem_addE, sem_addE, lf_num,
          sem_subE, sem_subE, sem_subE, lf_num, hnd, lf_P7 hP]

theorem lf_sem_guard (hP : L 6 = lfPar q x) (h8 : L 8 = lfCbL x) (h9 : L 9 = lfPL x)
    (e w w₁ : ℕ) (β : List ℕ) (he : e < 2 ^ deg x.s - 1) :
    lfGuardG.sem L (w₁ :: w :: e :: β) =
      (List.range (lfS x)).flatMap (fun v => [2, lfSrcN x e w w₁ v, lfSrcN x e w w₁ v]) := by
  rw [lfGuardG, Gen.sem.eq_4, lf_P2 hP]
  apply List.flatMap_congr
  intro v _
  rw [Gen.sem.eq_6, lf_sem_src hP h8 h9 (.bv 0) (.bv 1) (.bv 2) (.bv 3)
    (v :: w₁ :: w :: e :: β) he, lf_pushes_sem]
  rfl

theorem lf_sem_oracle (hP : L 6 = lfPar q x) (h4 : L 4 = lfHead x) (h8 : L 8 = lfCbL x)
    (h9 : L 9 = lfPL x) (e w w₁ : ℕ) (β : List ℕ) (he : e < 2 ^ deg x.s - 1) :
    lfOracleG.sem L (w₁ :: w :: e :: β) =
      [3, lfN x, lfB x] ++ ((List.range (lfB x)).flatMap (fun j =>
          (List.range 7).flatMap (fun m => [(lfHead x).getD (3 + 8 * j + m) 0]) ++
            [lfRemapN x e w w₁ ((lfHead x).getD (3 + 8 * j + 7) 0)]) ++
        [w₁ + 1 + 2 ^ deg x.s + lfS x]) := by
  rw [lfOracleG, Gen.sem.eq_3, lf_pushes_sem, Gen.sem.eq_3, Gen.sem.eq_4, Gen.sem.eq_2]
  simp only [List.map_cons, List.map_nil, lf_num, lf_P3 hP, lf_P4 hP, lfWnE, sem_addE,
    lf_P1 hP, lf_P2 hP, lf_bv, List.getD_cons_zero]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (List.flatMap_congr fun j _ => ?_) rfl)
  rw [Gen.sem.eq_3, Gen.sem.eq_4, Gen.sem.eq_6, Gen.sem.eq_2]
  simp only [lfHd, Ex.sem.eq_5, h4, sem_addE, sem_mulE, lf_num, lf_bv, List.getD_cons_zero,
    List.getD_cons_succ, Gen.sem.eq_2]
  refine congrArg₂ (· ++ ·) rfl ?_
  rw [Ex.sem.eq_4, sem_ltE, lf_P2 hP, lf_sem_src hP h8 h9 (.bv 0) (.bv 2) (.bv 3) (.bv 4)
    ((lfHead x).getD (3 + 8 * j + 7) 0 :: j :: w₁ :: w :: e :: β) he]
  simp only [sem_addE, sem_subE, lf_P1 hP, lf_P2 hP, lf_bv, lf_num, List.getD_cons_zero,
    List.getD_cons_succ, lfRemapN]
  by_cases h : (lfHead x).getD (3 + 8 * j + 7) 0 < lfS x
  · rw [ite_eq_left h, ite_eq_right one_ne_zero, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right h]

theorem lf_sem_block (hP : L 6 = lfPar q x) (h4 : L 4 = lfHead x) (h7 : L 7 = lfMbL x)
    (h8 : L 8 = lfCbL x) (h9 : L 9 = lfPL x) (h10 : L 10 = lfBaseL q x) (e : ℕ) (β : List ℕ)
    (he : e < 2 ^ deg x.s - 1) :
    lfBlockG.sem L (e :: β) = lfBlkSer q x e (lfBaseN q x e) := by
  have hw1 : (addE (.bv 0) (mulE (lfP 6) (lfRtT (.bv 1)))).sem L (lfBaseN q x e :: e :: β) =
      lfBaseN q x e + x.n * lfPN (deg x.s) e (deg x.s) := by
    rw [sem_addE, sem_mulE, lf_P6 hP, lf_RtT hP h9 (.bv 1) (lfBaseN q x e :: e :: β) he]
    rfl
  rw [lfBlockG, Gen.sem.eq_6, lf_baseT h10 (.bv 0) (e :: β) he]
  simp only [lf_bv, List.getD_cons_zero]
  rw [Gen.sem.eq_6, hw1]
  simp only [Gen.sem.eq_3, Gen.sem.eq_4, Gen.sem.eq_2, lf_P6 hP, lf_P0 hP, lf_P1 hP, lf_P5 hP,
    lf_pushes_sem, List.map_cons, List.map_nil, lf_num, lf_sem_guard hP h8 h9 _ _ _ _ he,
    lf_sem_oracle hP h4 h8 h9 _ _ _ _ he]
  rw [lfBlkSer]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun l _ => List.flatMap_congr fun k hk => ?_) rfl
  exact lf_sem_row hP h7 h8 h9 _ _ _ _ _ _ he (List.mem_range.1 hk)

theorem lf_sem_instrs (hP : L 6 = lfPar q x) (h4 : L 4 = lfHead x) (h7 : L 7 = lfMbL x)
    (h8 : L 8 = lfCbL x) (h9 : L 9 = lfPL x) (h10 : L 10 = lfBaseL q x) (β : List ℕ) :
    lfInstrsG.sem L β = lfInstrsL q x := by
  rw [lfInstrsG, Gen.sem.eq_3, Gen.sem.eq_4, Gen.sem.eq_4, lf_P8 hP, sem_subE, lf_P1 hP, lf_num,
    lfInstrsL]
  refine congrArg₂ (· ++ ·) rfl (List.flatMap_congr fun e he => ?_)
  exact lf_sem_block hP h4 h7 h8 h9 h10 e β (List.mem_range.1 he)

end Instrs

section Final

variable {q : Polynomial ℕ} {x : LeafIn} {L : ℕ → List ℕ}

theorem lf_dok (hP : L 6 = lfPar q x) : DOK (L ∘ fun _ => 6) (deg x.s) := by
  constructor
  · simp only [Function.comp_apply, hP]
    rfl
  · simp only [Function.comp_apply, hP]
    rfl

theorem lf_sem_tag (hP : L 6 = lfPar q x) (e b : Ex) (β : List ℕ) :
    (lfTagE e b).sem L β =
      lfTagN x (e.sem (L ∘ fun _ => 6) β) (b.sem (L ∘ fun _ => 6) β) := by
  have hd := lf_dok hP
  rw [lfTagE, Ex.sem_relist, xorN_sem hd, xmul_sem hd, modIdx_sem hd, xorN_sem hd]
  simp only [Ex.sem, Function.comp_apply, hP, sem_addE]
  rfl

theorem lf_sem_out (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (h10 : L 10 = lfBaseL q x)
    (e b : ℕ) (β : List ℕ) (he : e < 2 ^ deg x.s - 1) :
    lfOutG.sem L (e :: b :: β) = lfOutSer q x e (lfBaseN q x e) b := by
  have hw1 : (addE (lfBaseT (.bv 0)) (mulE (lfP 6) (lfRtT (.bv 0)))).sem L (e :: b :: β) =
      lfBaseN q x e + x.n * lfPN (deg x.s) e (deg x.s) := by
    rw [sem_addE, sem_mulE, lf_P6 hP, lf_RtT hP h9 (.bv 0) (e :: b :: β) he,
      lf_baseT h10 (.bv 0) (e :: b :: β) he]
    rfl
  rw [lfOutG, Gen.sem.eq_6, hw1, Gen.sem.eq_3, Gen.sem.eq_4, Gen.sem.eq_2, lf_P3 hP, lfOutSer]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun o _ => ?_) ?_
  · rw [Gen.sem.eq_2]
    simp only [lfWnE, sem_addE, lf_P1 hP, lf_P2 hP, lf_P5 hP, lf_bv, lf_num, List.getD_cons_zero,
      List.getD_cons_succ]
  · rw [sem_addE, sem_addE, lf_sem_tag hP]
    rfl

theorem lf_sem_count (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (β : List ℕ) :
    lfCountE.sem L β = lfCountN q x := by
  rw [lfCountE, sem_addE, lf_P8 hP, sumE_sem _ _ β
    (fun e => x.n * lfPN (deg x.s) e (deg x.s) + 2 ^ deg x.s + lfS x + lfK q x + 2)
    (fun i hi a => ?_)]
  · rw [sem_subE, lf_P1 hP, lf_num]
    rfl
  · rw [sem_subE, lf_P1 hP, lf_num] at hi
    have hr := lf_RtT hP h9 (.bv 0) (i :: a :: β) (by
      simp only [lf_bv, List.getD_cons_zero]
      exact hi)
    simp only [sem_addE, sem_mulE, lf_P6 hP, lf_P1 hP, lf_P2 hP, lf_P5 hP, lf_num, hr]
    rfl

theorem lf_sem_final (hP : L 6 = lfPar q x) (h9 : L 9 = lfPL x) (h10 : L 10 = lfBaseL q x)
    (h11 : L 11 = lfInstrsL q x) (β : List ℕ) : lfFinalG.sem L β = lfFinalL q x := by
  rw [lfFinalG, Gen.sem.eq_4, lf_num, lfFinalL]
  refine List.flatMap_congr fun b _ => ?_
  rw [Gen.sem.eq_3, Gen.sem.eq_2, lf_sem_count hP h9, Gen.sem.eq_3, Gen.sem.eq_4]
  simp only [Gen.sem.eq_2, Ex.sem.eq_5, Ex.sem.eq_7, lf_bv, List.getD_cons_zero, h11, range_copy]
  rw [Gen.sem.eq_3, Gen.sem.eq_2, Gen.sem.eq_4, sem_mulE, sem_subE, sem_addE, lf_P1 hP, lf_P3 hP,
    lf_num]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl
    (List.flatMap_congr fun e he => ?_)))
  exact lf_sem_out hP h9 h10 e b β (List.mem_range.1 he)

theorem lf_final_eq (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) :
    lfFinalL q x =
      serSampler (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u)
          (natBits (deg x.s) x.v) false) ++
        serSampler (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u)
          (natBits (deg x.s) x.v) true) := by
  rw [lfFinalL, show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  simp only [serSampler, lf_instrs_len q x hi, lf_outs_len q x hi]
  simp only [lf_instrs_ser q x hi, lf_outs q x hi, lfInstrsL]
  simp [bitNat]

end Final

section Compose

theorem lf_foldStep (c : ℕ) (g : Gen) (gs : List Gen) (Ls : List (List ℕ)) (y : List ℕ)
    (h : g.sem (envOf Ls) [c] = y) :
    (g :: gs).foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) Ls =
      gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) (Ls ++ [y]) := by
  rw [List.foldl_cons, h]

theorem lf_compose (q : Polynomial ℕ) (x : LeafIn) (c : ℕ) :
    composeLists (leafStages q) (serLeafIn x) c =
      [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x),
        lfPar q x, lfMbL x, lfCbL x, lfPL x, lfBaseL q x, lfInstrsL q x, lfFinalL q x] := by
  unfold composeLists leafStages
  refine (lf_foldStep c _ _ [serLeafIn x] _
    (lf_sem_qfIn (L := envOf [serLeafIn x]) rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x)] _
    (lf_sem_A (L := envOf [serLeafIn x, serIn (lfX0 x)]) rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x)] _
    (lf_sem_B (L := envOf [serLeafIn x, serIn (lfX0 x), outA (lfX0 x)]) rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x)] _
    (lf_sem_C (L := envOf [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x)]) rfl
      [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x] _ (lf_sem_cnf (L := envOf [serLeafIn x, serIn (lfX0 x), outA (lfX0 x),
      outB (lfX0 x), lfHead x]) rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x)] _ (lf_sem_par (L := envOf [serLeafIn x, serIn (lfX0 x),
      outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x)]) rfl rfl rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x] _ (lf_sem_mb (L := envOf [serLeafIn x,
      serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x), lfPar q x]) rfl
        [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x, lfMbL x] _ (lf_sem_cb (L := envOf [serLeafIn x,
      serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x), lfPar q x,
        lfMbL x]) rfl rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x] _ (lf_sem_P (L := envOf
      [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x),
        lfPar q x, lfMbL x, lfCbL x]) rfl rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x, lfPL x] _ (lf_sem_base (L := envOf
      [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x), lfHead x, serCNF (lfH x),
        lfPar q x, lfMbL x, lfCbL x, lfPL x]) rfl rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x, lfPL x, lfBaseL q x] _
      (lf_sem_instrs (L := envOf [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
        lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x, lfPL x, lfBaseL q x])
          rfl rfl rfl rfl rfl rfl [c])).trans ?_
  refine (lf_foldStep c _ _ [serLeafIn x, serIn (lfX0 x), outA (lfX0 x), outB (lfX0 x),
    lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x, lfPL x, lfBaseL q x,
      lfInstrsL q x] _ (lf_sem_final (L := envOf [serLeafIn x, serIn (lfX0 x), outA (lfX0 x),
        outB (lfX0 x), lfHead x, serCNF (lfH x), lfPar q x, lfMbL x, lfCbL x, lfPL x,
          lfBaseL q x, lfInstrsL q x]) rfl rfl rfl rfl [c])).trans ?_
  rfl

theorem sem_leafStages (q : Polynomial ℕ) (x : LeafIn) (hi : x.i < x.n) (c : ℕ) :
    (composeLists (leafStages q) (serLeafIn x) c).getLastD [] =
      serSampler (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u)
          (natBits (deg x.s) x.v) false) ++
        serSampler (leafS q x.σ x.s x.n x.G x.pins ⟨x.i, hi⟩ (natBits (deg x.s) x.u)
          (natBits (deg x.s) x.v) true) := by
  rw [lf_compose, ← lf_final_eq q x hi]
  rfl

end Compose

end B0016.Poly
