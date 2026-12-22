module

public import B0040.Statements.Basic

@[expose] public section

namespace B0040

abbrev Co (p : ℕ) := Finset (Fin p)

def o (p k : ℕ) : Co p := Finset.univ.filter fun i : Fin p => i.val < k

theorem card_o {p k : ℕ} (h : k ≤ p) : (o p k).card = k := by
  simp only [o, Fin.card_filter_val_lt]
  omega

theorem card_le_p {p : ℕ} (a : Co p) : a.card ≤ p := by
  simpa using Finset.card_le_univ a

abbrev Arr (p : ℕ) := {e : Co p × Co p // e.2.card = e.1.card + 1}

def Adjacent {p : ℕ} (e e' : Co p × Co p) : Prop := e.2 = e'.1 ∨ e.1 = e'.2

instance {p : ℕ} (e e' : Co p × Co p) : Decidable (Adjacent e e') :=
  inferInstanceAs (Decidable (e.2 = e'.1 ∨ e.1 = e'.2))

abbrev CmIdx (p : ℕ) := {ee : Arr p × Arr p // ee.1 ≠ ee.2 ∧ ¬ Adjacent ee.1.1 ee.2.1}

abbrev Tri (p : ℕ) := {t : Co p × Co p × Co p //
  t.2.1.card = t.1.card + 1 ∧ t.2.2.card = t.2.1.card + 1 ∧ t.2.1 ≠ o p (t.1.card + 1)}

namespace Tri

variable {p : ℕ} (t : Tri p)

theorem card_mid : (o p (t.1.1.card + 1)).card = t.1.1.card + 1 := by
  have h1 := card_le_p t.1.2.1
  have h2 := t.2.1
  exact card_o (by omega)

def ao : Arr p := ⟨(t.1.1, o p (t.1.1.card + 1)), t.card_mid⟩

def ab : Arr p := ⟨(t.1.1, t.1.2.1), t.2.1⟩

def od : Arr p := ⟨(o p (t.1.1.card + 1), t.1.2.2), by
  show t.1.2.2.card = (o p (t.1.1.card + 1)).card + 1
  have h1 := t.card_mid
  have h2 := t.2.1
  have h3 := t.2.2.1
  omega⟩

def bd : Arr p := ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩

end Tri

def xMat (p : ℕ) (i : Fin p) : Matrix (Co p) (Co p) (ZMod p) :=
  Matrix.of fun R S => if i ∈ S ∧ R = S.erase i then 1 else 0

def pMat (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) :=
  Matrix.of fun R S =>
    if R.card = S.card ∧ 1 ≤ S.card ∧ ∃ i ∈ S, i.val = 0 then (-1) ^ (S.card - 1) else 0

def cMat (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) := 1 - 2 • pMat p

def cubeM (p : ℕ) : Bool → Fin p → Matrix (Co p) (Co p) (ZMod p)
  | false, i => xMat p i
  | true, i => cMat p * xMat p i * cMat p

def coList (p : ℕ) : List (Co p) := (List.finRange p).sublists.map List.toFinset

def arrList (p : ℕ) : List (Arr p) :=
  ((coList p).flatMap fun a => (coList p).filterMap fun b =>
    if h : b.card = a.card + 1 then some ⟨(a, b), h⟩ else none).dedup

def eta (p : ℕ) : ZMod p := (((p + 1) / 2 : ℕ) : ZMod p)

inductive CubeVar (p : ℕ) where
  | arr (e : Arr p)
  | cm (e : CmIdx p)
  | rr (t : Tri p)
  | ss (t : Tri p)
  | tt (t : Tri p)
  | bk (f : Bool) (i k : Fin p)
  | cb (f : Bool) (i : Fin p)
  | fm (f : Bool)
  | z
  deriving DecidableEq, Fintype

inductive CubeRow (p : ℕ) where
  | cm (e : CmIdx p)
  | rr (t : Tri p)
  | ss (t : Tri p)
  | tt (t : Tri p)
  | bk (f : Bool) (i k : Fin p)
  | cb (f : Bool) (i : Fin p)
  | fm (f : Bool)
  | z
  deriving DecidableEq, Fintype

def CubeRow.row {p : ℕ} : CubeRow p → List (CubeVar p × ZMod p)
  | .cm e => [(CubeVar.arr e.1.1, 1), (CubeVar.arr e.1.2, 1), (CubeVar.cm e, -1)]
  | .rr t => [(CubeVar.arr t.ao, 1), (CubeVar.arr t.ab, 1), (CubeVar.rr t, -1)]
  | .ss t => [(CubeVar.arr t.od, 1), (CubeVar.arr t.bd, -1), (CubeVar.ss t, -1)]
  | .tt t => [(CubeVar.rr t, 1), (CubeVar.ss t, 1), (CubeVar.tt t, -1)]
  | .bk f i k =>
      (((arrList p).filter fun e => e.1.1.card = k.val ∧ cubeM p f i e.1.1 e.1.2 ≠ 0).map
        fun e => (CubeVar.arr e, cubeM p f i e.1.1 e.1.2)) ++ [(CubeVar.bk f i k, -1)]
  | .cb f i =>
      ((List.finRange p).map fun k => (CubeVar.bk f i k, (1 : ZMod p))) ++ [(CubeVar.cb f i, -1)]
  | .fm f => ((List.finRange p).map fun i => (CubeVar.cb f i, (1 : ZMod p))) ++ [(CubeVar.fm f, -1)]
  | .z => [(CubeVar.fm false, eta p), (CubeVar.fm true, -eta p), (CubeVar.z, -1)]

end B0040
