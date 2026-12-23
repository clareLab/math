module

public import B0040.Statements.CubeSystem

@[expose] public section

namespace B0040

namespace FinPres

variable (P : FinPres)

abbrev Letter := Fin P.n × Bool

def relWords : List (Word P.n) :=
  P.rels ++ (List.finRange P.n).flatMap fun i =>
    [[(i, true), (i, false)], [(i, false), (i, true)]]

def prefixes (w : Word P.n) : Finset (Word P.n) :=
  ((P.relWords ++ [w]).flatMap List.inits).toFinset

theorem mem_prefixes {w u : Word P.n} :
    u ∈ P.prefixes w ↔ ∃ v ∈ P.relWords ++ [w], u <+: v := by
  simp only [prefixes, List.mem_toFinset, List.mem_flatMap, List.mem_inits]

theorem nil_mem_prefixes (w : Word P.n) : [] ∈ P.prefixes w :=
  P.mem_prefixes.2 ⟨w, by simp, List.nil_prefix⟩

theorem w_mem_prefixes (w : Word P.n) : w ∈ P.prefixes w :=
  P.mem_prefixes.2 ⟨w, by simp, List.prefix_refl w⟩

theorem single_mem_prefixes (w : Word P.n) (l : P.Letter) : [l] ∈ P.prefixes w := by
  refine P.mem_prefixes.2 ⟨[l, (l.1, !l.2)], ?_, ⟨[(l.1, !l.2)], rfl⟩⟩
  obtain ⟨i, b⟩ := l
  cases b <;> simp [relWords]

theorem dropLast_mem_prefixes {w d : Word P.n} (h : d ∈ P.prefixes w) :
    d.dropLast ∈ P.prefixes w := by
  obtain ⟨v, hv, hdv⟩ := P.mem_prefixes.1 h
  exact P.mem_prefixes.2 ⟨v, hv, (List.dropLast_prefix d).trans hdv⟩

abbrev Pref (w : Word P.n) := {u : Word P.n // u ∈ P.prefixes w}

abbrev NPref (w : Word P.n) := {d : P.Pref w // d.1 ≠ []}

abbrev RelIdx (w : Word P.n) := {r : P.Pref w // r.1 ∈ P.relWords ∧ r.1 ≠ []}

def nilPref (w : Word P.n) : P.Pref w := ⟨[], P.nil_mem_prefixes w⟩

def endPref (w : Word P.n) : Bool → P.Pref w
  | true => ⟨w, P.w_mem_prefixes w⟩
  | false => P.nilPref w

end FinPres

structure PrefVar (P : FinPres) (w : Word P.n) where
  i : Fin 2
  j : Fin 2
  b : P.Pref w
  deriving DecidableEq, Fintype

abbrev PrefVarPair (P : FinPres) (w : Word P.n) := {xx : PrefVar P w × PrefVar P w // xx.1 ≠ xx.2}

structure ChainIdx (P : FinPres) (p : ℕ) where
  l : P.Letter
  k : Fin 4
  i : Fin (p - 1)
  deriving DecidableEq, Fintype

inductive Side where
  | L
  | R
  deriving DecidableEq

instance : Fintype Side := ⟨{.L, .R}, fun x => by cases x <;> simp⟩

inductive CInst (P : FinPres) (w : Word P.n) where
  | left (l : P.Letter) (k : Fin 4)
  | right (d : P.NPref w) (k : Fin 4)
  deriving DecidableEq, Fintype

inductive Inst (P : FinPres) (w : Word P.n) where
  | chain (ι : CInst P w)
  | endpt (β : Bool)
  deriving DecidableEq, Fintype

inductive GVar (p : ℕ) (P : FinPres) (w : Word P.n) where
  | pref (x : PrefVar P w)
  | lc (xx : PrefVarPair P w)
  | chain (σ : Side) (c : ChainIdx P p)
  | fx (ι : CInst P w) (i : Fin (p - 1))
  | lr (c c' : ChainIdx P p)
  | endv (i : Fin p)
  | endpt (β : Bool)
  | copy (ι : Inst P w) (v : CubeVar p)
  deriving DecidableEq, Fintype

inductive GRow (p : ℕ) (P : FinPres) (w : Word P.n) where
  | lc (xx : PrefVarPair P w)
  | rel (r : P.RelIdx w)
  | fx (ι : CInst P w) (i : Fin (p - 1))
  | lr (c c' : ChainIdx P p)
  | cube (ι : Inst P w) (t : CubeRow p)
  | link (ι : Inst P w)
  | final
  deriving DecidableEq, Fintype

namespace CInst

variable {P : FinPres} {w : Word P.n}

def side : CInst P w → Side
  | left _ _ => .L
  | right _ _ => .R

def letter : CInst P w → P.Letter
  | left l _ => l
  | right d _ => d.1.1.getLast d.2

def idx : CInst P w → Fin 4
  | left _ k => k
  | right _ k => k

def src : CInst P w → P.Pref w
  | left _ _ => P.nilPref w
  | right d _ => ⟨d.1.1.dropLast, P.dropLast_mem_prefixes d.1.2⟩

def tgt : CInst P w → P.Pref w
  | left l _ => ⟨[l], P.single_mem_prefixes w l⟩
  | right d _ => d.1

def vPrefVar (σ : Side) (x : P.Pref w) : PrefVar P w :=
  match σ with
  | .L => ⟨1, 0, x⟩
  | .R => ⟨0, 1, x⟩

def fixed (ι : CInst P w) : PrefVar P w :=
  match ι.idx.val with
  | 0 => ⟨0, 0, ι.src⟩
  | 1 => vPrefVar ι.side ι.src
  | 2 => ⟨0, 0, ι.tgt⟩
  | _ => vPrefVar ι.side ι.src

def incoming (ι : CInst P w) : PrefVar P w :=
  match ι.idx.val with
  | 0 => vPrefVar ι.side ι.src
  | 1 => ⟨0, 0, ι.src⟩
  | 2 => vPrefVar ι.side ι.src
  | _ => ⟨0, 0, ι.tgt⟩

def sign (ι : CInst P w) : ℤ :=
  match ι.idx.val with
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | _ => -1

def sgn (ι : CInst P w) : ℤ :=
  match ι.side with
  | .L => ι.sign
  | .R => -ι.sign

def letters (p : ℕ) (ι : CInst P w) : Fin p → GVar p P w :=
  match ι.side with
  | .L => fun t =>
      if h : t.val < p - 1 then GVar.chain .L ⟨ι.letter, ι.idx, ⟨t.val, h⟩⟩
      else GVar.pref ι.incoming
  | .R => fun t =>
      if h : t.val = 0 then GVar.pref ι.incoming
      else GVar.chain .R ⟨ι.letter, ι.idx, ⟨t.val - 1, by have := t.isLt; omega⟩⟩

end CInst

namespace Inst

variable {P : FinPres} {w : Word P.n}

def letters (p : ℕ) : Inst P w → Fin p → GVar p P w
  | chain ι => ι.letters p
  | endpt β => fun t =>
      if t.val = 1 then GVar.pref ⟨0, 0, P.endPref w β⟩
      else GVar.endv ⟨if t.val = 0 then 0 else t.val - 1, by have := t.isLt; split <;> omega⟩

def θ (p : ℕ) (ι : Inst P w) : CubeVar p → GVar p P w
  | .arr e =>
      if e.1.1 = o p e.1.1.card ∧ e.1.2 = o p e.1.2.card then
        ι.letters p ⟨e.1.1.card, by have := card_le_p e.1.2; have := e.2; omega⟩
      else GVar.copy ι (.arr e)
  | v => GVar.copy ι v

end Inst

namespace GRow

variable {p : ℕ} {P : FinPres} {w : Word P.n}

def row : GRow p P w → List (GVar p P w × ZMod p)
  | lc xx => [(GVar.pref xx.1.1, 1), (GVar.pref xx.1.2, 1), (GVar.lc xx, -1)]
  | rel r => [(GVar.pref ⟨0, 0, r.1⟩, 1), (GVar.pref ⟨0, 0, P.nilPref w⟩, -1)]
  | fx ι i =>
      [(GVar.chain ι.side ⟨ι.letter, ι.idx, i⟩, 1), (GVar.pref ι.fixed, 1), (GVar.fx ι i, -1)]
  | lr c c' => [(GVar.chain .L c, 1), (GVar.chain .R c', 1), (GVar.lr c c', -1)]
  | cube ι t => t.row.map fun x => (ι.θ p x.1, x.2)
  | link (.chain ι) => [(GVar.copy (.chain ι) .z, 1), (GVar.pref ι.fixed, ((-ι.sgn : ℤ) : ZMod p))]
  | link (.endpt β) => [(GVar.copy (.endpt β) .z, 1), (GVar.endpt β, -1)]
  | final => [(GVar.endpt true, 1), (GVar.endpt false, -1)]

def rhs : GRow p P w → ZMod p
  | final => 1
  | _ => 0

end GRow

def reduce (p : ℕ) (P : FinPres) (w : Word P.n) : LinSys p :=
  LinSys.ofRaw (GVar p P w) (GRow p P w) GRow.row GRow.rhs

end B0040
