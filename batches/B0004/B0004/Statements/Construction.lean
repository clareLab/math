import B0004.Statements.Basic

namespace B0004.Statements

open Finset

section Parity

variable {V : Type} [DecidableEq V]

def xorCNF (a b c : V) (r : Bool) : CNF V :=
  ((univ : Finset (Bool × Bool × Bool)).filter fun t => (t.1 ^^ t.2.1 ^^ t.2.2) ≠ r).image
    fun t => {(a, !t.1), (b, !t.2.1), (c, !t.2.2)}

end Parity

abbrev XorCycle (B : Type) : Type := List (Fin 3 → B) × Bool

section Cycles

variable {B : Type}

def XorCycle.len (ρ : XorCycle B) : ℕ := 3 * ρ.1.length

def XorCycle.pos (ρ : XorCycle B) (j : Fin ρ.len) : B :=
  have h : (j : ℕ) < 3 * ρ.1.length := j.isLt
  ρ.1.get ⟨j % ρ.1.length, Nat.mod_lt _ (by omega)⟩
    ⟨j / ρ.1.length, Nat.div_lt_of_lt_mul (by omega)⟩

def XorCycle.next (ρ : XorCycle B) (j : Fin ρ.len) : Fin ρ.len :=
  ⟨((j : ℕ) + 1) % ρ.len, Nat.mod_lt _ (by have := j.isLt; omega)⟩

def XorCycle.rhsAt (ρ : XorCycle B) (j : Fin ρ.len) : Bool := ρ.2 && ((j : ℕ) + 1 == ρ.len)

abbrev CyclePos (rs : List (XorCycle B)) : Type := Σ r : Fin rs.length, Fin (rs.get r).len

def cycleCNF [DecidableEq B] (rs : List (XorCycle B)) : CNF (B ⊕ CyclePos rs) :=
  univ.biUnion fun p : CyclePos rs =>
    xorCNF (Sum.inr p) (Sum.inl ((rs.get p.1).pos p.2)) (Sum.inr ⟨p.1, (rs.get p.1).next p.2⟩)
      ((rs.get p.1).rhsAt p.2)

end Cycles

structure CondXor (S : Type) where
  cond : S
  rhs : List S

structure System (S : Type) where
  eqs : List (List S × Bool)
  conds : List (CondXor S)

abbrev Base (S : Type) (G : ℕ) : Type := (S × Fin 3) ⊕ (Fin G × Fin 9)

section Compile

variable {S : Type} {G : ℕ}

def symBit (s : S) : Fin 3 → Base S G := fun k => Sum.inl (s, k)

def condBit (g : Fin G) (j m : Fin 3) : Base S G :=
  Sum.inr (g, ⟨3 * j + m, by have := j.isLt; have := m.isLt; omega⟩)

def System.cycles (sys : System S) : List (XorCycle (Base S sys.conds.length)) :=
  sys.eqs.map (fun e => (e.1.map symBit, e.2)) ++
    (List.finRange sys.conds.length).flatMap fun g =>
      (List.finRange 3).map (fun j => ([condBit g j, symBit (sys.conds.get g).cond], false)) ++
        [((fun j => condBit g j 2) :: symBit (sys.conds.get g).cond ::
            (sys.conds.get g).rhs.map symBit, false)]

abbrev System.Var (sys : System S) : Type := Base S sys.conds.length ⊕ CyclePos sys.cycles

instance System.decEqVar [DecidableEq S] (sys : System S) : DecidableEq sys.Var :=
  inferInstanceAs (DecidableEq (Base S sys.conds.length ⊕ CyclePos sys.cycles))

def System.condCNF [DecidableEq S] (sys : System S) : CNF sys.Var :=
  univ.biUnion fun q : Fin sys.conds.length × Fin 3 =>
    {{(Sum.inl (condBit q.1 q.2 0), true), (Sum.inl (condBit q.1 q.2 1), false),
        (Sum.inl (condBit q.1 q.2 2), true)},
      {(Sum.inl (condBit q.1 q.2 0), false), (Sum.inl (condBit q.1 q.2 1), true),
        (Sum.inl (condBit q.1 q.2 2), true)}}

def System.compile [DecidableEq S] (sys : System S) : CNF sys.Var :=
  cycleCNF sys.cycles ∪ sys.condCNF

end Compile

structure CSP where
  n : ℕ
  w : ℕ
  cons : List ((Fin w → Fin n) × Finset ℕ)

def CSP.Sat (P : CSP) : Prop :=
  ∃ x : Fin P.n → Bool, ∀ c ∈ P.cons, ∃ u ∈ c.2,
    u < 2 ^ P.w ∧ ∀ t : Fin P.w, u.testBit t = x (c.1 t)

inductive Sym (n B Q L : ℕ) : Type
  | one : Sym n B Q L
  | src : Fin n → Sym n B Q L
  | sel : Fin B → Bool → Fin Q → Sym n B Q L
  | pre : Fin B → Bool → Fin Q → Sym n B Q L
  | bkt : Fin B → Bool → Fin L → Sym n B Q L
  | look : Fin B → Fin L → Sym n B Q L
  deriving DecidableEq, Fintype

section Address

variable {n B Q L : ℕ}

def label {Q : ℕ} (w : ℕ) (p : Fin Q) : Fin (2 ^ w) := ⟨p % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

def bxor {w : ℕ} (u a : Fin (2 ^ w)) : Fin (2 ^ w) := ⟨u ^^^ a, Nat.xor_lt_two_pow u.isLt a.isLt⟩

def predPos {Q : ℕ} (p : Fin Q) : Fin Q := ⟨p - 1, by have := p.isLt; omega⟩

def lastPos (e : ℕ) : Fin (2 ^ e) := ⟨2 ^ e - 1, by have := Nat.two_pow_pos e; omega⟩

def prefixEq (j : Fin B) (b : Bool) (p : Fin Q) : List (Sym n B Q L) :=
  if (p : ℕ) = 0 then [.pre j b p, .sel j b p] else [.pre j b p, .pre j b (predPos p), .sel j b p]

def prefixCond (j : Fin B) (b : Bool) (p : Fin Q) : CondXor (Sym n B Q L) :=
  ⟨.sel j b p, if (p : ℕ) = 0 then [] else [.pre j b (predPos p)]⟩

def addrSystem (P : CSP) (e : ℕ) : System (Sym P.n P.cons.length (2 ^ e) (2 ^ P.w)) where
  eqs := ([.one], true) :: (List.finRange P.cons.length).flatMap fun j =>
    ([false, true].flatMap fun b =>
        (List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
        ([.pre j b (lastPos e), .one], false) ::
        (List.finRange (2 ^ P.w)).map fun u =>
          (.bkt j b u :: ((List.finRange (2 ^ e)).filter
            fun p : Fin (2 ^ e) => label P.w p = u).map (.sel j b),
            false)) ++
    (List.finRange P.w).map (fun t : Fin P.w =>
        (.src ((P.cons.get j).1 t) :: [false, true].flatMap fun b =>
          ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val).map
            (.bkt j b), false)) ++
    (List.finRange (2 ^ P.w)).map fun u : Fin (2 ^ P.w) =>
        (.look j u :: ((List.finRange (2 ^ P.w)).filter
          fun a : Fin (2 ^ P.w) => a.val ∈ (P.cons.get j).2).map
          (fun a : Fin (2 ^ P.w) => .bkt j true (bxor u a)), false)
  conds := (List.finRange P.cons.length).flatMap fun j =>
    ([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixCond j b)) ++
      (List.finRange (2 ^ e)).map fun p => ⟨.sel j false p, [.look j (label P.w p), .one]⟩

def reduceCSP (P : CSP) (e : ℕ) : CNF (addrSystem P e).Var := (addrSystem P e).compile

end Address

def satCSP (H : SAT3) : CSP where
  n := H.n
  w := 3
  cons := H.clauses.map fun c =>
    (fun t => (c t).1, (range 8).filter fun u => ∃ t : Fin 3, u.testBit t = (c t).2)

def satLevel (a m : ℕ) : ℕ := 6 + a * (Nat.log 2 (1024 * (m + 1)) + 1)

def reduceSAT (a : ℕ) (H : SAT3) : CNF (addrSystem (satCSP H) (satLevel a H.clauses.length)).Var :=
  reduceCSP (satCSP H) (satLevel a H.clauses.length)

def bitsFor (N : ℕ) : ℕ := Nat.log 2 N + 1

def pairScope {k l : ℕ} (s s' : Fin k) (t : Fin (2 * l)) : Fin (k * l) :=
  if h : (t : ℕ) < l then finProdFinEquiv (s, ⟨t, h⟩)
  else finProdFinEquiv (s', ⟨t - l, by have := t.isLt; omega⟩)

def unaryWords (N l : ℕ) : Finset ℕ :=
  (univ : Finset (Fin N)).image fun u => u.val + 2 ^ l * u.val

def edgeWords {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (l : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin N × Fin N)).filter fun p => G.Adj p.1 p.2).image
    fun p => p.1.val + 2 ^ l * p.2.val

def cliqueCSP {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ) : CSP where
  n := k * bitsFor N
  w := 2 * bitsFor N
  cons := (List.finRange k).flatMap fun s => (List.finRange k).map fun s' =>
    (pairScope s s', if s = s' then unaryWords N (bitsFor N) else edgeWords G (bitsFor N))

def cliqueLevel (a N k : ℕ) : ℕ := 4 * bitsFor N + a * (k * k)

def reduceClique (a : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (addrSystem (cliqueCSP G k) (cliqueLevel a N k)).Var :=
  reduceCSP (cliqueCSP G k) (cliqueLevel a N k)

def slowLevel (f : ℕ → ℕ) (hf : ∀ c, ∃ M, c ≤ f M) (N k : ℕ) : ℕ :=
  4 * bitsFor N + (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1)

def reduceSlow (f : ℕ → ℕ) (hf : ∀ c, ∃ M, c ≤ f M) {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (k : ℕ) : CNF (addrSystem (cliqueCSP G k) (slowLevel f hf N k)).Var :=
  reduceCSP (cliqueCSP G k) (slowLevel f hf N k)

end B0004.Statements
