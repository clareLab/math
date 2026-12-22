module

public import B0016.Poly.QueryFormula.Input
public import B0016.Defs.Leaf

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

def coreList (s n : ℕ) (G : CNF) : List Node :=
  (List.range n).map Node.var ++ [Node.sign] ++
    (coreCells s n G.length (clauseOf G)).map Prod.fst

def pA : Par := parAt (.num 0)

def genA : Gen :=
  genCat [.loop pA.N (.push (pairE (.num 0) (.bv 0))), .push NodeD.sign.code, coreG pA nodeH,
    .loop (.len 0) (.push (.get 0 (.bv 0))), .push (.len 0)]

def outA (x : QfIn) : List ℕ :=
  (coreList x.s x.n x.G).map ncode ++ serIn x ++ [(serIn x).length]

theorem flatMap_single_eq {α : Type} (f : α → ℕ) (l : List α) :
    l.flatMap (fun i => [f i]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem range_copy (l : List ℕ) :
    (List.range l.length).flatMap (fun i => [l.getD i 0]) = l := by
  rw [flatMap_single_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

theorem inL_zero (l : List ℕ) : inL l 0 = l := rfl

theorem pA_ok (x : QfIn) : ParOK pA (inL (serIn x)) x.s x.n x.G.length (clauseOf x.G) :=
  parAt_ok (pre := []) (post := []) (by simp [inL]) (fun _ => rfl)

theorem sem_genA (x : QfIn) : genA.sem (inL (serIn x)) [] = outA x := by
  have hp := pA_ok x
  simp only [genA, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    hp.hN, sem_coreG hp (hok_nodeH _), Ex.sem, inL_zero, NodeD.sem_code, sem_pairE,
    List.getD_cons_zero]
  rw [range_copy, flatMap_single_eq, flatMap_single_eq]
  simp only [outA, coreList, List.map_append, List.map_map, List.append_assoc, List.map_cons,
    List.cons_append, List.nil_append]
  rfl

def TE : Ex := .len 0

def LIE : Ex := .get 0 (subE TE (.num 1))

def N0E : Ex := subE (subE TE (.num 1)) LIE

def pB : Par := parAt N0E

def padE : Ex := .ifz (modE N0E (.num 2)) (.num 1) (.num 0)

def NfE : Ex := addE N0E padE

def ixB (cv : Ex) : Ex :=
  .ifz (ltE (.idx 0 cv) N0E) (.ifz (mulE (eqE cv NodeD.pad.code) padE) NfE N0E) (.idx 0 cv)

def npE : Ex := .get 0 (addE N0E (.num 4))

def nsE : Ex := .get 0 (addE (addE N0E (.num 5)) npE)

def wnE : Ex := .get 0 (addE N0E (.num 3))

def pinE (k : Ex) : Ex := .get 0 (addE (addE N0E (.num 5)) k)

def srcE (i : Ex) : Ex :=
  .ifz (ltE i nsE) (.num 0) (.get 0 (addE (addE (addE N0E (.num 6)) npE) i))

def srcPosE : SrcD → Ex
  | .one => .num 0
  | .coef l k => .ifz (ltE l pB.N) (.num 0)
      (.ifz (ltE k pB.dg) (.num 0) (addE (addE (.num 1) (mulE l pB.dg)) k))
  | .pin q => .ifz (ltE q npE) (.num 0) (addE (addE (.num 1) (mulE pB.N pB.dg)) q)
  | .tab j => .ifz (ltE j pB.P) (.num 0) (addE (addE (addE (.num 1) (mulE pB.N pB.dg)) npE) j)

def gwB (g : GuardD) : Ex := .ifz g.2 (addE wnE (srcPosE g.1)) (srcE (srcPosE g.1))

def gwF (d n np : ℕ) (srcs : List ℕ) (wn : ℕ) (g : Guard) : ℕ :=
  if g.2 then srcs.getD (srcPos d n np g.1) 0 else wn + srcPos d n np g.1

section PhaseB

variable (x : QfIn)

theorem TE_sem (β : List ℕ) : TE.sem (inL (outA x)) β =
    ((coreList x.s x.n x.G).map ncode).length + (serIn x).length + 1 := by
  simp [TE, Ex.sem, inL_zero, outA]
  omega

theorem LIE_sem (β : List ℕ) : LIE.sem (inL (outA x)) β = (serIn x).length := by
  simp only [LIE, Ex.sem, sem_subE, TE_sem, inL_zero]
  rw [outA, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem N0E_sem (β : List ℕ) : N0E.sem (inL (outA x)) β = (coreList x.s x.n x.G).length := by
  simp only [N0E, sem_subE, TE_sem, LIE_sem, Ex.sem, List.length_map]
  omega

theorem pB_ok : ParOK pB (inL (outA x)) x.s x.n x.G.length (clauseOf x.G) :=
  parAt_ok (pre := (coreList x.s x.n x.G).map ncode) (post := [(serIn x).length]) rfl
    (fun β => by rw [N0E_sem]; simp)

end PhaseB

theorem idxOf_map_inj {α : Type} [DecidableEq α] (f : α → ℕ) (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
      simp only [List.map_cons, List.idxOf_cons, idxOf_map_inj f hf a l]
      by_cases h : b = a
      · subst h
        simp
      · have : f b ≠ f a := fun e => h (hf e)
        simp [h, this]

theorem coreCells_length (s n m : ℕ) (cl cl' : ℕ → Clause) :
    (coreCells s n m cl).length = (coreCells s n m cl').length := by
  simp [coreCells, clauseCells]

theorem coreList_length (s n : ℕ) (G : CNF) :
    (coreList s n G).length = n + 1 + (coreCells s n G.length (fun _ => [])).length := by
  simp [coreList, coreCells_length s n G.length (clauseOf G) (fun _ => [])]
  omega

theorem nodeList_split (s n : ℕ) (G : CNF) :
    nodeList s n G = coreList s n G ++ (padCells s n G.length).map Prod.fst := by
  simp [nodeList, coreList, allCells]

def padD : CellD := instr1D .pad (.copy zeroLD (.var (.num 0)))

theorem padCells_eq (x : QfIn) : padCells x.s x.n x.G.length =
    if (coreList x.s x.n x.G).length % 2 = 0 then [padD.val (inL (outA x)) []] else [] := by
  simp only [padCells, coreList_length, padD, val_instr1D, DefD.val, LitD.val,
    NodeD.val, Ex.sem]
  rfl

section PhaseB2

variable (x : QfIn)

theorem padE_sem (β : List ℕ) :
    padE.sem (inL (outA x)) β = if (coreList x.s x.n x.G).length % 2 = 0 then 1 else 0 := by
  simp only [padE, Ex.sem, sem_modE, N0E_sem]

theorem NfE_sem (β : List ℕ) : NfE.sem (inL (outA x)) β = qfVars x.s x.n x.G.length := by
  simp only [NfE, sem_addE, N0E_sem, padE_sem, qfVars]
  rw [padCells_eq, coreList_length]
  split_ifs <;> simp

theorem ixB_ok : IxOK ixB (nodeIdx (nodeList x.s x.n x.G)) (inL (outA x)) := by
  intro nd β
  set v := nd.val (inL (outA x)) β
  have hL0 : inL (outA x) 0 =
      (coreList x.s x.n x.G).map ncode ++ (serIn x ++ [(serIn x).length]) := by
    simp [inL, outA]
  have hidx : (inL (outA x) 0).idxOf (ncode v) =
      if v ∈ coreList x.s x.n x.G then (coreList x.s x.n x.G).idxOf v
      else ((serIn x) ++ [(serIn x).length]).idxOf (ncode v) + (coreList x.s x.n x.G).length := by
    rw [hL0, List.idxOf_append]
    simp only [List.mem_map, ncode_inj.eq_iff, exists_eq_right, idxOf_map_inj ncode ncode_inj,
      List.length_map]
  have hcl := List.idxOf_lt_length_iff (l := coreList x.s x.n x.G) (a := v)
  have hpv : NodeD.pad.val (inL (outA x)) β = Node.pad := rfl
  have key : (ixB nd.code).sem (inL (outA x)) β =
      if v ∈ coreList x.s x.n x.G then (coreList x.s x.n x.G).idxOf v
      else if v = Node.pad ∧ (coreList x.s x.n x.G).length % 2 = 0 then
        (coreList x.s x.n x.G).length
      else (coreList x.s x.n x.G).length +
        (if (coreList x.s x.n x.G).length % 2 = 0 then 1 else 0) := by
    simp only [ixB, Ex.sem, sem_ltE, sem_mulE, sem_eqE, NodeD.sem_code, N0E_sem, padE_sem,
      NfE, sem_addE, ncode_inj.eq_iff, hpv]
    rw [hidx]
    by_cases hv : v ∈ coreList x.s x.n x.G
    · have := hcl.2 hv
      simp only [hv, ite_true, this]
      rfl
    · simp only [hv, ite_false]
      generalize (coreList x.s x.n x.G).length = N0
      generalize ((serIn x) ++ [(serIn x).length]).idxOf (ncode v) = A
      by_cases hvp : v = Node.pad <;> by_cases hp : N0 % 2 = 0 <;> simp [hvp, hp] <;>
        exact hvp
  have key2 : nodeIdx (nodeList x.s x.n x.G) v =
      if v ∈ coreList x.s x.n x.G then (coreList x.s x.n x.G).idxOf v
      else if v = Node.pad ∧ (coreList x.s x.n x.G).length % 2 = 0 then
        (coreList x.s x.n x.G).length
      else (coreList x.s x.n x.G).length +
        (if (coreList x.s x.n x.G).length % 2 = 0 then 1 else 0) := by
    rw [nodeIdx, nodeList_split, List.idxOf_append, padCells_eq]
    by_cases hv : v ∈ coreList x.s x.n x.G
    · simp [hv]
    · simp only [hv, ite_false]
      by_cases hp : (coreList x.s x.n x.G).length % 2 = 0
      · have hpd : (padD.val (inL (outA x)) []).1 = Node.pad := rfl
        simp only [hp, ite_true, List.map_cons, List.map_nil, hpd, List.idxOf_cons]
        by_cases hvp : v = Node.pad
        · simp [hvp]
        · have : (Node.pad == v) = false := by simp [Ne.symm hvp]
          simp [hvp, this]
          omega
      · simp [hp]
  rw [key, key2]

theorem L0_outA : inL (outA x) 0 =
    (coreList x.s x.n x.G).map ncode ++ serIn x ++ [(serIn x).length] := rfl

theorem npE_sem (β : List ℕ) : npE.sem (inL (outA x)) β = x.pins.length := by
  have := lay_head ((coreList x.s x.n x.G).map ncode) [(serIn x).length] x 4 (by omega)
  simp only [npE, Ex.sem, sem_addE, N0E_sem]
  rw [L0_outA]
  simpa using this

theorem wnE_sem (β : List ℕ) : wnE.sem (inL (outA x)) β = x.wn := by
  have := lay_head ((coreList x.s x.n x.G).map ncode) [(serIn x).length] x 3 (by omega)
  simp only [wnE, Ex.sem, sem_addE, N0E_sem]
  rw [L0_outA]
  simpa using this

theorem nsE_sem (β : List ℕ) : nsE.sem (inL (outA x)) β = x.srcs.length := by
  have := lay_ns ((coreList x.s x.n x.G).map ncode) [(serIn x).length] x
  simp only [nsE, Ex.sem, sem_addE, N0E_sem, npE_sem]
  rw [L0_outA]
  simpa using this

theorem srcE_sem (i : Ex) (β : List ℕ) :
    (srcE i).sem (inL (outA x)) β = x.srcs.getD (i.sem (inL (outA x)) β) 0 := by
  simp only [srcE, Ex.sem, sem_ltE, sem_addE, nsE_sem, npE_sem, N0E_sem]
  by_cases h : i.sem (inL (outA x)) β < x.srcs.length
  · rw [ite_eq_left h, ite_eq_right one_ne_zero, L0_outA]
    have := lay_src ((coreList x.s x.n x.G).map ncode) [(serIn x).length] x _ h
    simpa using this
  · rw [ite_eq_right h, ite_eq_left rfl, List.getD_eq_default _ _ (by omega)]

theorem pinE_sem (k : Ex) (β : List ℕ) (hk : k.sem (inL (outA x)) β < x.pins.length) :
    (pinE k).sem (inL (outA x)) β = x.pins.getD (k.sem (inL (outA x)) β) 0 := by
  have := lay_pin ((coreList x.s x.n x.G).map ncode) [(serIn x).length] x _ hk
  simp only [pinE, Ex.sem, sem_addE, N0E_sem]
  rw [L0_outA]
  simpa using this

theorem srcPosE_sem (src : SrcD) (β : List ℕ) :
    (srcPosE src).sem (inL (outA x)) β =
      srcPos (deg x.s) x.n x.pins.length (src.val (inL (outA x)) β) := by
  have hp := pB_ok x
  cases src with
  | one => rfl
  | coef l k =>
      simp only [srcPosE, Ex.sem, sem_ltE, sem_addE, sem_mulE, hp.hN, hp.dg, SrcD.val, srcPos]
      by_cases h1 : l.sem (inL (outA x)) β < x.n <;>
        by_cases h2 : k.sem (inL (outA x)) β < deg x.s <;> simp [h1, h2]
  | pin q =>
      simp only [srcPosE, Ex.sem, sem_ltE, sem_addE, sem_mulE, hp.hN, hp.dg, npE_sem, SrcD.val,
        srcPos]
      by_cases h1 : q.sem (inL (outA x)) β < x.pins.length <;> simp [h1]
  | tab j =>
      simp only [srcPosE, Ex.sem, sem_ltE, sem_addE, sem_mulE, hp.hN, hp.dg, npE_sem, hp.hP,
        SrcD.val, srcPos]
      by_cases h1 : j.sem (inL (outA x)) β < 2 ^ deg x.s <;> simp [h1]

theorem gwB_ok : GwOK gwB (gwF (deg x.s) x.n x.pins.length x.srcs x.wn) (inL (outA x)) := by
  intro g β
  simp only [gwB, Ex.sem, sem_addE, wnE_sem, srcE_sem, srcPosE_sem, gwF, GuardD.val]
  by_cases h : g.2.sem (inL (outA x)) β = 0 <;> simp [h]

end PhaseB2

def checkG : Gen :=
  .loop pB.M (genCat
    [entryG ixB gwB [(.chk (.bv 0), .num 1), (.var (pB.cv (.bv 0) 2), pB.cs (.bv 0) 2),
        (.sign, .num 1)] alwaysD,
      entryG ixB gwB [(.chk (.bv 0), .num 0), (.var (pB.cv (.bv 0) 2), notE (pB.cs (.bv 0) 2)),
        (.sign, .num 0)] alwaysD])

def pinG : Gen :=
  .loop npE (genCat
    (((defClausesD (.var (pinE (.bv 0))) (.copy zeroLD (.acc (.num 0) (.num 0)))).map
        fun cl => entryG ixB gwB cl (.pin (.bv 0), .num 0)) ++
      ((defClausesD (.var (pinE (.bv 0))) (.copy oneLD (.acc (.num 0) (.num 0)))).map
        fun cl => entryG ixB gwB cl (.pin (.bv 0), .num 1))))

def pairBE (g : Ex) : Ex := modE (addE (addE (modE g pB.cc) (.num 1)) (divE g pB.cc)) pB.cc

def divPow (k : ℕ) : Ex :=
  modE (divE (.bv 0) (pB.two (subE (mulE (.num k) pB.S) (.num 1)))) pB.sd

def endAD : NodeD := .vtx (modE (modE (.bv 0) pB.m2) pB.cc) (divPow 2) (divPow 3)

def endBD : NodeD := .vtx (pairBE (modE (.bv 0) pB.m2)) (divPow 4) (divPow 5)

def tableG : Gen :=
  .loop pB.P (genCat
    [entryG ixB gwB [(.sign, .num 1), (endAD, .num 0), (endBD, .num 0)] (.tab (.bv 0), .num 1),
      entryG ixB gwB [(.sign, .num 0), (endAD, .num 1), (endBD, .num 1)] (.tab (.bv 0), .num 0)])

def padG : Gen := .ifz padE .nil (bodyH ixB gwB padD)

def genB : Gen := genCat [coreG pB (bodyH ixB gwB), padG, checkG, pinG, tableG, .push NfE]

def gwX (x : QfIn) : Guard → ℕ := gwF (deg x.s) x.n x.pins.length x.srcs x.wn

def outB (x : QfIn) : List ℕ :=
  (symBody x.s x.n x.G x.pins).flatMap (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x)) ++
    [qfVars x.s x.n x.G.length]

section PhaseB3

variable (x : QfIn)

theorem sem_checkG : checkG.sem (inL (outA x)) [] =
    (checkBody x.G.length (clauseOf x.G)).flatMap
      (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x)) := by
  have hp := pB_ok x
  simp only [checkG, Gen.sem, hp.hM, sem_genCat, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, sem_entryG (ixB_ok x) (gwB_ok x), checkBody, List.flatMap_assoc]
  apply List.flatMap_congr
  intro c hc
  rw [List.mem_range] at hc
  have hc' : (Ex.bv 0).sem (inL (outA x)) [c] < x.G.length := hc
  have hv := hp.hv (.bv 0) 2 [c] hc'
  have hs := hp.hs (.bv 0) 2 [c] hc'
  have e0 : (Ex.bv 0).sem (inL (outA x)) [c] = c := rfl
  rw [e0] at hv hs
  simp only [List.map_cons, List.map_nil, LitD.val, NodeD.val, Ex.sem, val_alwaysD, sem_notE,
    hv, List.getD_cons_zero, gwX]
  by_cases h : (pB.cs (.bv 0) 2).sem (inL (outA x)) [c] = 0
  · have hb : ((clauseOf x.G c).getD 2 (0, true)).2 = false := by rw [← hs]; simp [h]
    simp at hb
    simp [h, hb]
  · have hb : ((clauseOf x.G c).getD 2 (0, true)).2 = true := by rw [← hs]; simp [h]
    simp at hb
    simp [h, hb]

theorem sem_pinG : pinG.sem (inL (outA x)) [] =
    (pinBody x.pins).flatMap (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x)) := by
  simp only [pinG, Gen.sem, npE_sem, sem_genCat, List.flatMap_append,
    pinBody, List.flatMap_assoc, List.flatMap_map, sem_entryG (ixB_ok x) (gwB_ok x)]
  apply List.flatMap_congr
  intro k hk
  rw [List.mem_range] at hk
  have hpin := pinE_sem x (.bv 0) [k] hk
  have e0 : (Ex.bv 0).sem (inL (outA x)) [k] = k := rfl
  rw [e0] at hpin
  have h1 := val_defClausesD (inL (outA x)) [k] (.var (pinE (.bv 0)))
    (.copy zeroLD (.acc (.num 0) (.num 0)))
  have h2 := val_defClausesD (inL (outA x)) [k] (.var (pinE (.bv 0)))
    (.copy oneLD (.acc (.num 0) (.num 0)))
  simp only [NodeD.val, DefD.val, val_zeroLD, val_oneLD, hpin, Ex.sem] at h1 h2
  rw [← h1, ← h2]
  simp only [List.flatMap_map, GuardD.val, SrcD.val, Ex.sem, List.getD_cons_zero]
  simp
  rfl

theorem val_endAD (j : ℕ) : endAD.val (inL (outA x)) [j] = endA x.s j := by
  have hp := pB_ok x
  have t2 := hp.two (subE (mulE (.num 2) pB.S) (.num 1)) [j] (by simp [Ex.sem, hp.hS, deg]; omega)
  have t3 := hp.two (subE (mulE (.num 3) pB.S) (.num 1)) [j] (by simp [Ex.sem, hp.hS, deg]; omega)
  simp only [Ex.sem, sem_subE, sem_mulE, hp.hS] at t2 t3
  simp only [endAD, divPow, NodeD.val, sem_modE, sem_divE, hp.m2, hp.cc, hp.sd, t2, t3, Ex.sem,
    List.getD_cons_zero, endA, pairA]

theorem val_endBD (j : ℕ) : endBD.val (inL (outA x)) [j] = endB x.s j := by
  have hp := pB_ok x
  have t4 := hp.two (subE (mulE (.num 4) pB.S) (.num 1)) [j] (by simp [Ex.sem, hp.hS, deg]; omega)
  have t5 := hp.two (subE (mulE (.num 5) pB.S) (.num 1)) [j] (by simp [Ex.sem, hp.hS, deg]; omega)
  simp only [Ex.sem, sem_subE, sem_mulE, hp.hS] at t4 t5
  simp only [endBD, divPow, pairBE, NodeD.val, sem_modE, sem_divE, sem_addE, hp.m2, hp.cc, hp.sd,
    t4, t5, Ex.sem, List.getD_cons_zero, endB, pairB]

theorem sem_tableG : tableG.sem (inL (outA x)) [] =
    (tableBody x.s).flatMap (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x)) := by
  have hp := pB_ok x
  simp only [tableG, Gen.sem, hp.hP, sem_genCat, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, sem_entryG (ixB_ok x) (gwB_ok x), tableBody, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  simp only [List.map_cons, List.map_nil, LitD.val, NodeD.val, val_endAD, val_endBD, Ex.sem,
    GuardD.val, SrcD.val, List.getD_cons_zero, gwX]
  simp

theorem sem_padG : padG.sem (inL (outA x)) [] =
    ((padCells x.s x.n x.G.length).flatMap cellBody).flatMap
      (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x)) := by
  simp only [padG, Gen.sem, padE_sem, padCells_eq]
  by_cases h : (coreList x.s x.n x.G).length % 2 = 0
  · simp only [h, ite_true, one_ne_zero, ite_false, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, sem_bodyH (ixB_ok x) (gwB_ok x)]
    rfl
  · simp [h]

theorem sem_genB : genB.sem (inL (outA x)) [] = outB x := by
  simp only [genB, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    sem_coreG (pB_ok x) (hok_bodyH (ixB_ok x) (gwB_ok x)), sem_padG, sem_checkG, sem_pinG,
    sem_tableG, Gen.sem, NfE_sem, outB, symBody, allCells, List.flatMap_append,
    List.flatMap_assoc, List.append_assoc]
  rfl

end PhaseB3

def genC : Gen :=
  genCat [.push (.num 3), .push (.get 0 (subE (.len 0) (.num 1))),
    .push (divE (subE (.len 0) (.num 1)) (.num 8)),
    .loop (subE (.len 0) (.num 1)) (.push (.get 0 (.bv 0)))]

theorem range_copy_pre (E : List ℕ) (N : ℕ) :
    (List.range E.length).flatMap (fun i => [(E ++ [N]).getD i 0]) = E := by
  rw [flatMap_single_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_append _ _ _ _ h2]
    exact List.getD_eq_getElem _ _ h2

theorem sem_genC (E : List ℕ) (N : ℕ) :
    genC.sem (inL (E ++ [N])) [] = [3, N, E.length / 8] ++ E := by
  simp only [genC, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, sem_subE, sem_divE, inL_zero, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.getD_cons_zero]
  rw [range_copy_pre, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem defClauses_len (o : Node) (d : Def) : ∀ cl ∈ defClauses o d, cl.length = 3 := by
  cases d <;> simp [defClauses, majPair]

theorem symBody_len3 (s n : ℕ) (G : CNF) (pins : List ℕ) :
    ∀ e ∈ symBody s n G pins, e.1.length = 3 := by
  intro e he
  simp only [symBody, List.mem_append, List.mem_flatMap, cellBody, List.mem_map, checkBody,
    pinBody, tableBody, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with ((⟨c, -, a, -, cl, hcl, rfl⟩ | ⟨c, -, rfl | rfl⟩) | ⟨k, -, ⟨cl, hcl, rfl⟩ |
    ⟨cl, hcl, rfl⟩⟩) | ⟨j, -, rfl | rfl⟩
  all_goals first | rfl | exact defClauses_len _ _ cl hcl

theorem serE_len (I : Node → ℕ) (W : Guard → ℕ) (e : List NLit × Guard) (h : e.1.length = 3) :
    (serE I W e).length = 8 := by
  simp [serE, serClause_length, h]

theorem flatMap_len8 {α : Type} (f : α → List ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = 8) → (l.flatMap f).length = 8 * l.length
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        h a (by simp), flatMap_len8 f l (fun b hb => h b (by simp [hb]))]
      ring

def qfOracle (x : QfIn) : Instr :=
  .oracle (qfVars x.s x.n x.G.length) ((qfBody x.s x.n x.G x.pins).map fun e => (e.1, gwX x e.2))
    (x.wn + x.srcs.length)

def qfHead (x : QfIn) : List ℕ :=
  [3, qfVars x.s x.n x.G.length,
    ((symBody x.s x.n x.G x.pins).flatMap
      (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x))).length / 8] ++
    (symBody x.s x.n x.G x.pins).flatMap (serE (nodeIdx (nodeList x.s x.n x.G)) (gwX x))

theorem serInstr_qfOracle (x : QfIn) :
    serInstr (qfOracle x) = qfHead x ++ [x.wn + x.srcs.length] := by
  rw [qfHead, flatMap_len8 _ _ (fun e he => serE_len _ _ e (symBody_len3 _ _ _ _ e he))]
  simp [qfOracle, serInstr, qfBody, List.flatMap_map, List.map_map]
  rfl

theorem qfOracle_eq (x : QfIn) : genC.sem (inL (outB x)) [] = qfHead x := by
  rw [outB, sem_genC, qfHead]

end B0016.Poly
