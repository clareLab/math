module

public import B0016.Poly.QueryFormula.Arith

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

def ncode : Node → ℕ
  | .var i => Nat.pair 0 i
  | .sign => Nat.pair 1 0
  | .chk c => Nat.pair 2 c
  | .acc k i => Nat.pair 3 (Nat.pair k i)
  | .lor k i => Nat.pair 4 (Nat.pair k i)
  | .land k i => Nat.pair 5 (Nat.pair k i)
  | .ind g r => Nat.pair 6 (Nat.pair g r)
  | .fst G r => Nat.pair 7 (Nat.pair G r)
  | .snd G r => Nat.pair 8 (Nat.pair G r)
  | .hot e l r => Nat.pair 9 (Nat.pair e (Nat.pair l r))
  | .sel e G l t => Nat.pair 10 (Nat.pair e (Nat.pair G (Nat.pair l t)))
  | .vtx G l m => Nat.pair 11 (Nat.pair G (Nat.pair l m))
  | .pad => Nat.pair 12 0

theorem ncode_inj : Function.Injective ncode := by
  intro a b h
  cases a <;> cases b <;> simp_all [ncode, Nat.pair_eq_pair]

inductive NodeD : Type
  | var (i : Ex)
  | sign
  | chk (c : Ex)
  | acc (k i : Ex)
  | lor (k i : Ex)
  | land (k i : Ex)
  | ind (g r : Ex)
  | fst (G r : Ex)
  | snd (G r : Ex)
  | hot (e l r : Ex)
  | sel (e G l t : Ex)
  | vtx (G l m : Ex)
  | pad
  | ite (c : Ex) (a b : NodeD)

def NodeD.val (L : ℕ → List ℕ) (β : List ℕ) : NodeD → Node
  | .var i => .var (i.sem L β)
  | .sign => .sign
  | .chk c => .chk (c.sem L β)
  | .acc k i => .acc (k.sem L β) (i.sem L β)
  | .lor k i => .lor (k.sem L β) (i.sem L β)
  | .land k i => .land (k.sem L β) (i.sem L β)
  | .ind g r => .ind (g.sem L β) (r.sem L β)
  | .fst G r => .fst (G.sem L β) (r.sem L β)
  | .snd G r => .snd (G.sem L β) (r.sem L β)
  | .hot e l r => .hot (e.sem L β) (l.sem L β) (r.sem L β)
  | .sel e G l t => .sel (e.sem L β) (G.sem L β) (l.sem L β) (t.sem L β)
  | .vtx G l m => .vtx (G.sem L β) (l.sem L β) (m.sem L β)
  | .pad => .pad
  | .ite c a b => if c.sem L β = 0 then a.val L β else b.val L β

def NodeD.code : NodeD → Ex
  | .var i => pairE (.num 0) i
  | .sign => pairE (.num 1) (.num 0)
  | .chk c => pairE (.num 2) c
  | .acc k i => pairE (.num 3) (pairE k i)
  | .lor k i => pairE (.num 4) (pairE k i)
  | .land k i => pairE (.num 5) (pairE k i)
  | .ind g r => pairE (.num 6) (pairE g r)
  | .fst G r => pairE (.num 7) (pairE G r)
  | .snd G r => pairE (.num 8) (pairE G r)
  | .hot e l r => pairE (.num 9) (pairE e (pairE l r))
  | .sel e G l t => pairE (.num 10) (pairE e (pairE G (pairE l t)))
  | .vtx G l m => pairE (.num 11) (pairE G (pairE l m))
  | .pad => pairE (.num 12) (.num 0)
  | .ite c a b => .ifz c a.code b.code

def NodeD.Ok : NodeD → Prop
  | .var i | .chk i => i.Gd
  | .sign | .pad => True
  | .acc k i | .lor k i | .land k i | .ind k i | .fst k i | .snd k i => k.Gd ∧ i.Gd
  | .hot e l r | .vtx e l r => e.Gd ∧ l.Gd ∧ r.Gd
  | .sel e G l t => e.Gd ∧ G.Gd ∧ l.Gd ∧ t.Gd
  | .ite c a b => c.Gd ∧ a.Ok ∧ b.Ok

theorem NodeD.sem_code (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ nd : NodeD, nd.code.sem L β = ncode (nd.val L β)
  | .ite c a b => by
      simp only [NodeD.code, Ex.sem, NodeD.val, NodeD.sem_code L β a, NodeD.sem_code L β b]
      split_ifs <;> rfl
  | .var _ | .sign | .chk _ | .acc _ _ | .lor _ _ | .land _ _ | .ind _ _ | .fst _ _ | .snd _ _
  | .hot _ _ _ | .sel _ _ _ _ | .vtx _ _ _ | .pad => by
      simp [NodeD.code, NodeD.val, ncode, Ex.sem]

theorem NodeD.gd_code : ∀ nd : NodeD, nd.Ok → nd.code.Gd
  | .var _, h | .chk _, h => gd_pairE (gd_num _) h
  | .sign, _ | .pad, _ => gd_pairE (gd_num _) (gd_num _)
  | .acc _ _, h | .lor _ _, h | .land _ _, h | .ind _ _, h | .fst _ _, h | .snd _ _, h =>
      gd_pairE (gd_num _) (gd_pairE h.1 h.2)
  | .hot _ _ _, h | .vtx _ _ _, h =>
      gd_pairE (gd_num _) (gd_pairE h.1 (gd_pairE h.2.1 h.2.2))
  | .sel _ _ _ _, h =>
      gd_pairE (gd_num _) (gd_pairE h.1 (gd_pairE h.2.1 (gd_pairE h.2.2.1 h.2.2.2)))
  | .ite _ a b, h => gd_ifz h.1 (NodeD.gd_code a h.2.1) (NodeD.gd_code b h.2.2)

abbrev LitD : Type := NodeD × Ex

def LitD.val (L : ℕ → List ℕ) (β : List ℕ) (l : LitD) : NLit :=
  (l.1.val L β, decide (l.2.sem L β ≠ 0))

def LitD.Ok (l : LitD) : Prop := l.1.Ok ∧ l.2.Gd

def negD (l : LitD) : LitD := (l.1, notE l.2)

def zeroLD : LitD := (.sign, .num 1)

def oneLD : LitD := (.sign, .num 0)

theorem val_negD (L : ℕ → List ℕ) (β : List ℕ) (l : LitD) :
    (negD l).val L β = nneg (l.val L β) := by
  simp only [negD, LitD.val, nneg, sem_notE]
  split_ifs <;> simp_all

theorem val_zeroLD (L : ℕ → List ℕ) (β : List ℕ) : zeroLD.val L β = zeroL := by
  simp [zeroLD, LitD.val, zeroL, NodeD.val, Ex.sem]

theorem val_oneLD (L : ℕ → List ℕ) (β : List ℕ) : oneLD.val L β = oneL := by
  simp [oneLD, LitD.val, oneL, NodeD.val, Ex.sem]

inductive SrcD : Type
  | one
  | coef (i k : Ex)
  | pin (i : Ex)
  | tab (j : Ex)

def SrcD.val (L : ℕ → List ℕ) (β : List ℕ) : SrcD → Src
  | .one => .one
  | .coef i k => .coef (i.sem L β) (k.sem L β)
  | .pin i => .pin (i.sem L β)
  | .tab j => .tab (j.sem L β)

def SrcD.Ok : SrcD → Prop
  | .one => True
  | .coef i k => i.Gd ∧ k.Gd
  | .pin i | .tab i => i.Gd

abbrev GuardD : Type := SrcD × Ex

def GuardD.val (L : ℕ → List ℕ) (β : List ℕ) (g : GuardD) : Guard :=
  (g.1.val L β, decide (g.2.sem L β ≠ 0))

def GuardD.Ok (g : GuardD) : Prop := g.1.Ok ∧ g.2.Gd

def alwaysD : GuardD := (.one, .num 1)

theorem val_alwaysD (L : ℕ → List ℕ) (β : List ℕ) : alwaysD.val L β = always := by
  simp [alwaysD, GuardD.val, always, SrcD.val, Ex.sem]

inductive DefD : Type
  | maj (u v w : LitD)
  | copy (u : LitD) (sp : NodeD)

def DefD.val (L : ℕ → List ℕ) (β : List ℕ) : DefD → Def
  | .maj u v w => .maj (u.val L β) (v.val L β) (w.val L β)
  | .copy u sp => .copy (u.val L β) (sp.val L β)

def DefD.Ok : DefD → Prop
  | .maj u v w => u.Ok ∧ v.Ok ∧ w.Ok
  | .copy u sp => u.Ok ∧ sp.Ok

abbrev CellD : Type := NodeD × List (GuardD × DefD)

def CellD.val (L : ℕ → List ℕ) (β : List ℕ) (c : CellD) : Cell :=
  (c.1.val L β, c.2.map fun a => (a.1.val L β, a.2.val L β))

def CellD.Ok (c : CellD) : Prop := c.1.Ok ∧ ∀ a ∈ c.2, a.1.Ok ∧ a.2.Ok

def instr1D (o : NodeD) (df : DefD) : CellD := (o, [(alwaysD, df)])

def andDD (u v : LitD) : DefD := .maj u v zeroLD

def orDD (u v : LitD) : DefD := .maj u v oneLD

theorem val_instr1D (L : ℕ → List ℕ) (β : List ℕ) (o : NodeD) (df : DefD) :
    (instr1D o df).val L β = instr1 (o.val L β) (df.val L β) := by
  simp [instr1D, CellD.val, instr1, val_alwaysD]

theorem val_andDD (L : ℕ → List ℕ) (β : List ℕ) (u v : LitD) :
    (andDD u v).val L β = andD (u.val L β) (v.val L β) := by
  simp [andDD, DefD.val, andD, val_zeroLD]

theorem val_orDD (L : ℕ → List ℕ) (β : List ℕ) (u v : LitD) :
    (orDD u v).val L β = orD (u.val L β) (v.val L β) := by
  simp [orDD, DefD.val, orD, val_oneLD]

def majPairD (o : NodeD) (p q : LitD) : List (List LitD) :=
  [[negD p, negD q, (o, .num 1)], [p, q, (o, .num 0)]]

def defClausesD (o : NodeD) : DefD → List (List LitD)
  | .maj u v w => majPairD o u v ++ majPairD o u w ++ majPairD o v w
  | .copy u sp =>
    [[(o, .num 1), negD u, (sp, .num 1)], [(o, .num 1), negD u, (sp, .num 0)],
      [(o, .num 0), u, (sp, .num 1)], [(o, .num 0), u, (sp, .num 0)]]

theorem val_lit1 (L : ℕ → List ℕ) (β : List ℕ) (o : NodeD) :
    LitD.val L β (o, .num 1) = (o.val L β, true) := by
  simp [LitD.val, Ex.sem]

theorem val_lit0 (L : ℕ → List ℕ) (β : List ℕ) (o : NodeD) :
    LitD.val L β (o, .num 0) = (o.val L β, false) := by
  simp [LitD.val, Ex.sem]

theorem val_defClausesD (L : ℕ → List ℕ) (β : List ℕ) (o : NodeD) (df : DefD) :
    (defClausesD o df).map (List.map (LitD.val L β)) = defClauses (o.val L β) (df.val L β) := by
  cases df <;> simp [defClausesD, majPairD, defClauses, majPair, DefD.val, val_negD, val_lit1,
    val_lit0]

def genCat : List Gen → Gen
  | [] => .nil
  | g :: gs => .app g (genCat gs)

theorem sem_genCat (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ gs : List Gen, (genCat gs).sem L β = gs.flatMap fun g => g.sem L β
  | [] => rfl
  | g :: gs => by simp [genCat, Gen.sem, sem_genCat L β gs]

theorem gd_genCat : ∀ gs : List Gen, (∀ g ∈ gs, g.Gd) → (genCat gs).Gd
  | [], _ => ggd_nil
  | g :: gs, h => ggd_app (h g (by simp)) (gd_genCat gs (fun g' hg => h g' (by simp [hg])))

def bitOf (b : Ex) : Ex := .ifz b (.num 0) (.num 1)

theorem sem_bitOf (L : ℕ → List ℕ) (β : List ℕ) (b : Ex) :
    (bitOf b).sem L β = bitNat (decide (b.sem L β ≠ 0)) := by
  simp only [bitOf, Ex.sem, bitNat]
  split_ifs <;> simp_all

def nodeH (c : CellD) : Gen := .push c.1.code

theorem sem_nodeH (L : ℕ → List ℕ) (β : List ℕ) (c : CellD) :
    (nodeH c).sem L β = [ncode (c.val L β).1] := by
  simp [nodeH, Gen.sem, NodeD.sem_code, CellD.val]

def entryG (ix : Ex → Ex) (gw : GuardD → Ex) (cl : List LitD) (g : GuardD) : Gen :=
  .app (.push (.num cl.length))
    (.app (genCat (cl.map fun l => .app (.push (ix l.1.code)) (.push (bitOf l.2))))
      (.push (gw g)))

def serE (I : Node → ℕ) (W : Guard → ℕ) (e : List NLit × Guard) : List ℕ :=
  serClause (e.1.map fun l => (I l.1, l.2)) ++ [W e.2]

def IxOK (ix : Ex → Ex) (I : Node → ℕ) (L : ℕ → List ℕ) : Prop :=
  ∀ (nd : NodeD) β, (ix nd.code).sem L β = I (nd.val L β)

def GwOK (gw : GuardD → Ex) (W : Guard → ℕ) (L : ℕ → List ℕ) : Prop :=
  ∀ (g : GuardD) β, (gw g).sem L β = W (g.val L β)

theorem sem_entryG {ix : Ex → Ex} {gw : GuardD → Ex} {I : Node → ℕ} {W : Guard → ℕ}
    {L : ℕ → List ℕ} (hix : IxOK ix I L) (hgw : GwOK gw W L) (β : List ℕ) (cl : List LitD)
    (g : GuardD) :
    (entryG ix gw cl g).sem L β = serE I W (cl.map (LitD.val L β), g.val L β) := by
  have key : (cl.flatMap fun a => [(ix a.1.code).sem L β] ++ [(bitOf a.2).sem L β]) =
      (cl.map fun l => (I (l.val L β).1, (l.val L β).2)).flatMap
        (fun l => [l.1, bitNat l.2]) := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro l _
    simp [hix l.1 β, sem_bitOf, LitD.val]
  simp only [entryG, Gen.sem, sem_genCat, List.flatMap_map, Ex.sem, hgw g β]
  rw [key]
  simp only [serE, serClause, List.map_map, List.length_map,
    List.cons_append]
  rfl

def bodyH (ix : Ex → Ex) (gw : GuardD → Ex) (c : CellD) : Gen :=
  genCat (c.2.map fun a => genCat ((defClausesD c.1 a.2).map fun cl => entryG ix gw cl a.1))

theorem sem_bodyH {ix : Ex → Ex} {gw : GuardD → Ex} {I : Node → ℕ} {W : Guard → ℕ}
    {L : ℕ → List ℕ} (hix : IxOK ix I L) (hgw : GwOK gw W L) (β : List ℕ) (c : CellD) :
    (bodyH ix gw c).sem L β = (cellBody (c.val L β)).flatMap (serE I W) := by
  simp only [bodyH, sem_genCat, List.flatMap_map, cellBody, CellD.val, List.flatMap_assoc]
  apply List.flatMap_congr
  intro a _
  rw [← val_defClausesD L β c.1 a.2]
  simp [List.flatMap_map, sem_entryG hix hgw]

def HOK (h : CellD → Gen) (Φ : (ℕ → List ℕ) → Cell → List ℕ) (L : ℕ → List ℕ) : Prop :=
  ∀ (c : CellD) β, (h c).sem L β = Φ L (c.val L β)

theorem hok_nodeH (L : ℕ → List ℕ) : HOK nodeH (fun _ c => [ncode c.1]) L :=
  fun c β => sem_nodeH L β c

theorem hok_bodyH {ix : Ex → Ex} {gw : GuardD → Ex} {I : Node → ℕ} {W : Guard → ℕ}
    {L : ℕ → List ℕ} (hix : IxOK ix I L) (hgw : GwOK gw W L) :
    HOK (bodyH ix gw) (fun _ c => (cellBody c).flatMap (serE I W)) L :=
  fun c β => sem_bodyH hix hgw β c

end B0016.Poly
