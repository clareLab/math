module

public import B0016.Defs.Field

@[expose] public section

namespace B0016

open B0016.Statements

def deg (s : ℕ) : ℕ := 6 * s - 1

def side (s : ℕ) : ℕ := 2 ^ s

inductive Src : Type where
  | one : Src
  | coef (i k : ℕ) : Src
  | pin (i : ℕ) : Src
  | tab (j : ℕ) : Src

abbrev Guard : Type := Src × Bool

def always : Guard := (Src.one, true)

def srcVal {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool) : Src → Bool
  | .one => true
  | .coef i k => if h : i < n ∧ k < d then z ⟨i, h.1⟩ ⟨k, h.2⟩ else false
  | .pin i => π i
  | .tab j => P (natBits d j)

def evalGuard {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool) (g : Guard) :
    Bool :=
  srcVal z π P g.1 == g.2

inductive Node : Type where
  | var (i : ℕ) : Node
  | sign : Node
  | chk (c : ℕ) : Node
  | acc (k i : ℕ) : Node
  | lor (k i : ℕ) : Node
  | land (k i : ℕ) : Node
  | ind (g r : ℕ) : Node
  | fst (G r : ℕ) : Node
  | snd (G r : ℕ) : Node
  | hot (e l r : ℕ) : Node
  | sel (e G l t : ℕ) : Node
  | vtx (G l m : ℕ) : Node
  | pad : Node
  deriving DecidableEq

abbrev NLit : Type := Node × Bool

def nneg (l : NLit) : NLit := (l.1, !l.2)

def zeroL : NLit := (Node.sign, true)

def oneL : NLit := (Node.sign, false)

inductive Def : Type where
  | maj (u v w : NLit) : Def
  | copy (u : NLit) (sp : Node) : Def

abbrev Cell : Type := Node × List (Guard × Def)

def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def nval (env : Node → Bool) (l : NLit) : Bool := env l.1 == l.2

def defVal (env : Node → Bool) : Def → Bool
  | .maj u v w => maj3 (nval env u) (nval env v) (nval env w)
  | .copy u _ => nval env u

def majPair (o : Node) (p q : NLit) : List (List NLit) :=
  [[nneg p, nneg q, (o, true)], [p, q, (o, false)]]

def defClauses (o : Node) : Def → List (List NLit)
  | .maj u v w => majPair o u v ++ majPair o u w ++ majPair o v w
  | .copy u sp =>
    [[(o, true), nneg u, (sp, true)], [(o, true), nneg u, (sp, false)],
      [(o, false), u, (sp, true)], [(o, false), u, (sp, false)]]

def instr1 (o : Node) (df : Def) : Cell := (o, [(always, df)])

def andD (u v : NLit) : Def := .maj u v zeroL

def orD (u v : NLit) : Def := .maj u v oneL

def chainCells (name : ℕ → Node) (op : NLit → NLit → Def) (l : List NLit) : List Cell :=
  (List.range (l.length - 1)).map fun r =>
    instr1 (name r)
      (op (if r = 0 then l.getD 0 zeroL else (name (r - 1), true)) (l.getD (r + 1) zeroL))

def chainOut (name : ℕ → Node) (unit : NLit) (l : List NLit) : NLit :=
  match l with
  | [] => unit
  | [a] => a
  | _ => (name (l.length - 2), true)

def pairA (h g : ℕ) : ℕ := g % (h + 1)

def pairB (h g : ℕ) : ℕ := (g % (h + 1) + 1 + g / (h + 1)) % (h + 1)

def labelL (n k : ℕ) (b : Bool) : NLit := (Node.acc k (n - 1), b)

def indLits (s n g : ℕ) : List NLit :=
  (List.range (2 * s - 1)).map fun k => labelL n k (g.testBit k)

def indOut (s n g : ℕ) : NLit := chainOut (Node.ind g) oneL (indLits s n g)

def fstLits (s n G : ℕ) : List NLit :=
  ((List.range (2 ^ (2 * s - 1))).filter (fun g => pairA (side s) g = G)).map (indOut s n)

def sndLits (s n G : ℕ) : List NLit :=
  ((List.range (2 ^ (2 * s - 1))).filter (fun g => pairB (side s) g = G)).map (indOut s n)

def fstOut (s n G : ℕ) : NLit := chainOut (Node.fst G) zeroL (fstLits s n G)

def sndOut (s n G : ℕ) : NLit := chainOut (Node.snd G) zeroL (sndLits s n G)

def hotLits (s n e l : ℕ) : List NLit :=
  (List.range s).map fun r => labelL n (2 * s - 1 + e * s + r) (l.testBit r)

def hotOut (s n e l : ℕ) : NLit := chainOut (Node.hot e l) oneL (hotLits s n e l)

def clauseCells (m : ℕ) (cl : ℕ → Clause) : List Cell :=
  (List.range m).map fun c =>
    instr1 (Node.chk c)
      (orD ((Node.var ((cl c).getD 0 (0, true)).1), ((cl c).getD 0 (0, true)).2)
        ((Node.var ((cl c).getD 1 (0, true)).1), ((cl c).getD 1 (0, true)).2))

def accCells (n k : ℕ) : List Cell :=
  (Node.acc k 0,
    [((Src.coef 0 k, true), Def.copy (Node.var 0, true) Node.sign),
      ((Src.coef 0 k, false), Def.copy zeroL (Node.var 0))]) ::
  (List.range (n - 1)).flatMap fun i' =>
    [instr1 (Node.lor k (i' + 1)) (orD (Node.acc k i', true) (Node.var (i' + 1), true)),
      instr1 (Node.land k (i' + 1)) (andD (Node.acc k i', true) (Node.var (i' + 1), true)),
      (Node.acc k (i' + 1),
        [((Src.coef (i' + 1) k, true),
            Def.maj (Node.lor k (i' + 1), true) (Node.land k (i' + 1), false) zeroL),
          ((Src.coef (i' + 1) k, false), Def.copy (Node.acc k i', true) Node.sign)])]

def chainBlock (s n : ℕ) : List Cell := (List.range (deg s)).flatMap (accCells n)

def indBlock (s n : ℕ) : List Cell :=
  (List.range (2 ^ (2 * s - 1))).flatMap fun g => chainCells (Node.ind g) andD (indLits s n g)

def groupBlock (s n : ℕ) : List Cell :=
  (List.range (side s + 1)).flatMap fun G =>
    chainCells (Node.fst G) orD (fstLits s n G) ++ chainCells (Node.snd G) orD (sndLits s n G)

def hotBlock (s n : ℕ) : List Cell :=
  (List.range 4).flatMap fun e =>
    (List.range (side s)).flatMap fun l => chainCells (Node.hot e l) andD (hotLits s n e l)

def selBlock (s n : ℕ) : List Cell :=
  (List.range 2).flatMap fun e =>
    (List.range (side s + 1)).flatMap fun G =>
      (List.range (side s)).flatMap fun l =>
        [instr1 (Node.sel e G l 0) (andD (fstOut s n G) (hotOut s n e l)),
          instr1 (Node.sel e G l 1) (andD (sndOut s n G) (hotOut s n (e + 2) l)),
          instr1 (Node.sel e G l 2) (orD (Node.sel e G l 0, true) (Node.sel e G l 1, true))]

def vtxBlock (s : ℕ) : List Cell :=
  (List.range (side s + 1)).flatMap fun G =>
    (List.range (side s)).flatMap fun l =>
      (List.range (side s)).map fun m =>
        instr1 (Node.vtx G l m) (andD (Node.sel 0 G l 2, true) (Node.sel 1 G m 2, true))

def coreCells (s n m : ℕ) (cl : ℕ → Clause) : List Cell :=
  clauseCells m cl ++ chainBlock s n ++ indBlock s n ++ groupBlock s n ++ hotBlock s n ++
    selBlock s n ++ vtxBlock s

def padCells (s n m : ℕ) : List Cell :=
  if (n + 1 + (coreCells s n m (fun _ => [])).length) % 2 = 0 then
    [instr1 Node.pad (Def.copy zeroL (Node.var 0))]
  else []

def allCells (s n m : ℕ) (cl : ℕ → Clause) : List Cell := coreCells s n m cl ++ padCells s n m

def qfVars (s n m : ℕ) : ℕ :=
  n + 1 + (coreCells s n m (fun _ => [])).length + (padCells s n m).length

def clauseOf (G : CNF) (c : ℕ) : Clause := G.getD c []

def nodeList (s n : ℕ) (G : CNF) : List Node :=
  (List.range n).map Node.var ++ [Node.sign] ++ (allCells s n G.length (clauseOf G)).map Prod.fst

def nodeIdx (L : List Node) (v : Node) : ℕ := L.idxOf v

def toLit (L : List Node) (l : NLit) : Lit := (nodeIdx L l.1, l.2)

def endA (s j : ℕ) : Node :=
  Node.vtx (pairA (side s) (j % 2 ^ (2 * s - 1))) (j / 2 ^ (2 * s - 1) % side s)
    (j / 2 ^ (3 * s - 1) % side s)

def endB (s j : ℕ) : Node :=
  Node.vtx (pairB (side s) (j % 2 ^ (2 * s - 1))) (j / 2 ^ (4 * s - 1) % side s)
    (j / 2 ^ (5 * s - 1) % side s)

def cellBody (c : Cell) : List (List NLit × Guard) :=
  c.2.flatMap fun a => (defClauses c.1 a.2).map fun cl => (cl, a.1)

def checkBody (m : ℕ) (cl : ℕ → Clause) : List (List NLit × Guard) :=
  (List.range m).flatMap fun c =>
    [([(Node.chk c, true), (Node.var ((cl c).getD 2 (0, true)).1, ((cl c).getD 2 (0, true)).2),
        (Node.sign, true)], always),
      ([(Node.chk c, false),
        (Node.var ((cl c).getD 2 (0, true)).1, !((cl c).getD 2 (0, true)).2),
        (Node.sign, false)], always)]

def pinBody (pins : List ℕ) : List (List NLit × Guard) :=
  (List.range pins.length).flatMap fun k =>
    ((defClauses (Node.var (pins.getD k 0)) (Def.copy zeroL (Node.acc 0 0))).map fun cl =>
      (cl, (Src.pin k, false))) ++
    ((defClauses (Node.var (pins.getD k 0)) (Def.copy oneL (Node.acc 0 0))).map fun cl =>
      (cl, (Src.pin k, true)))

def tableBody (s : ℕ) : List (List NLit × Guard) :=
  (List.range (2 ^ deg s)).flatMap fun j =>
    [([(Node.sign, true), (endA s j, false), (endB s j, false)], (Src.tab j, true)),
      ([(Node.sign, false), (endA s j, true), (endB s j, true)], (Src.tab j, false))]

def symBody (s n : ℕ) (G : CNF) (pins : List ℕ) : List (List NLit × Guard) :=
  (allCells s n G.length (clauseOf G)).flatMap cellBody ++ checkBody G.length (clauseOf G) ++
    pinBody pins ++ tableBody s

def qfBody (s n : ℕ) (G : CNF) (pins : List ℕ) : List (Clause × Guard) :=
  let L := nodeList s n G
  (symBody s n G pins).map fun e => (e.1.map (toLit L), e.2)

def qf (s n : ℕ) (G : CNF) (pins : List ℕ) (z : Fin n → Bits (deg s)) (π : ℕ → Bool)
    (P : Bits (deg s) → Bool) : CNF :=
  ((qfBody s n G pins).filter (fun e => evalGuard z π P e.2)).map Prod.fst

def cellVal {n d : ℕ} (z : Fin n → Bits d) (env : Node → Bool) (alts : List (Guard × Def)) :
    Bool :=
  match alts.find? (fun a => evalGuard z (fun _ => false) (fun _ => false) a.1) with
  | some a => defVal env a.2
  | none => false

def envOf (env : Node → Bool) (vals : List (Node × Bool)) (v : Node) : Bool :=
  match vals.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => env v

def runVals {n d : ℕ} (z : Fin n → Bits d) (env : Node → Bool) (cells : List Cell) :
    List (Node × Bool) :=
  cells.foldl (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc) []

def startEnv {n : ℕ} (x : Fin n → Bool) : Node → Bool
  | .var i => ext x i
  | _ => false

def qfVals (s n : ℕ) (G : CNF) (z : Fin n → Bits (deg s)) (x : Fin n → Bool) :
    List (Node × Bool) :=
  runVals z (startEnv x) (allCells s n G.length (clauseOf G))

def qfEnv (s n : ℕ) (G : CNF) (z : Fin n → Bits (deg s)) (x : Fin n → Bool) : Node → Bool :=
  envOf (startEnv x) (qfVals s n G z x)

def qfWord (s n : ℕ) (G : CNF) (_pins : List ℕ) (z : Fin n → Bits (deg s))
    (x : Fin n → Bool) : Fin (qfVars s n G.length) → Bool :=
  fun k => qfEnv s n G z x ((nodeList s n G).getD k.val Node.sign)

def Pinned (n : ℕ) (pins : List ℕ) (π : ℕ → Bool) (x : Fin n → Bool) : Prop :=
  ∀ k < pins.length, ext x (pins.getD k 0) = π k

def UniquePinned (n : ℕ) (G : CNF) (pins : List ℕ) (π : ℕ → Bool) (x : Fin n → Bool) : Prop :=
  Solution n G x ∧ Pinned n pins π x ∧
    ∀ y : Fin n → Bool, Solution n G y → Pinned n pins π y → y = x

def LiftSpec (s n : ℕ) (G : CNF) (pins : List ℕ) : Prop :=
  ∀ (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (P : Bits (deg s) → Bool)
    (w : Fin (qfVars s n G.length) → Bool),
    Solution _ (qf s n G pins z π P) w ↔
      ∃ x : Fin n → Bool, Solution n G x ∧ Pinned n pins π x ∧
        w = fun k => qfWord s n G pins z x k ^^ P (tag z x)

noncomputable def answerJoint (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) :
    Bool × (Fin (qfVars s n G.length) → Bool) → ℝ :=
  fun p => (∑ P : Bits (deg s) → Bool,
    if P j = p.1 then outProb A (qfVars s n G.length) (qf s n G pins z π P) p.2 else 0) /
    2 ^ (2 ^ deg s)

noncomputable def info (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) : ℝ :=
  mi (answerJoint A s n G pins z π j)

end B0016
