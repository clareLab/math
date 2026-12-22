import B0001.CookLevin.Gen

noncomputable section

namespace B0001.Search

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic B0001.CL B0001.TM2Block.Cmd

def unitCode (v : ℕ) (b : Bool) : List Bool := clauseBits [(v, b)]

def onesR : List Bool → ℕ × List Bool
  | true :: l => ((onesR l).1 + 1, (onesR l).2)
  | false :: l => (0, l)
  | [] => (0, [])

def parse (z : List Bool) : List Bool × ℕ × ℕ :=
  ((onesR (onesR z.reverse).2).2.reverse, (onesR (onesR z.reverse).2).1, (onesR z.reverse).1)

inductive SPh
  | len
  | emp
  | bit

structure SSt where
  us : List Bool
  cc : ℕ
  ph : SPh
  an : List Bool

def sStep (d : List Bool → Bool) (e : List Bool) (c₀ o₀ o₁ w : ℕ) (s : SSt) : Option SSt :=
  match s.ph with
  | .len =>
      if d (e ++ unitCode (s.cc + o₀) true) then some ⟨unitCode (s.cc + o₀) true, c₀, .emp, []⟩
      else some ⟨s.us, s.cc + w, .len, s.an⟩
  | .emp =>
      if d (e ++ s.us ++ unitCode (s.cc + o₀) true) then none
      else some ⟨s.us ++ unitCode (s.cc + o₀) false, s.cc, .bit, s.an⟩
  | .bit =>
      some ⟨s.us ++ unitCode (s.cc + o₁) (d (e ++ s.us ++ unitCode (s.cc + o₁) true)), s.cc + w,
        .emp, s.an ++ [d (e ++ s.us ++ unitCode (s.cc + o₁) true)]⟩

def sSteps (d : List Bool → Bool) (e : List Bool) (c₀ o₀ o₁ w : ℕ) : ℕ → SSt → SSt
  | 0, s => s
  | N + 1, s =>
      match sStep d e c₀ o₀ o₁ w s with
      | none => s
      | some s' => sSteps d e c₀ o₀ o₁ w N s'

def srchF (d : List Bool → Bool) (o₀ o₁ w : ℕ) (z : List Bool) : List Bool :=
  (sSteps d (parse z).1 ((parse z).2.1 * w) o₀ o₁ w (3 * (parse z).2.2 + 2)
    ⟨[], (parse z).2.1 * w, .len, []⟩).an

def preF {V : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodingBoolBool.encode V) (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  encCNF (rename (ν M.tm (HH M p x)) (theTab M p x)) ++
    false :: List.replicate x.length true ++ false :: List.replicate (p.eval x.length) true

end B0001.Search
