module

public import B0016.Defs.Polar

@[expose] public section

namespace B0016

open B0016.Statements

inductive Fml : Type where
  | lit (i : ℕ) (b : Bool) : Fml
  | or (a b : Fml) : Fml
  | and (a b : Fml) : Fml

def Fml.eval (v : ℕ → Bool) : Fml → Bool
  | .lit i b => v i == b
  | .or a b => a.eval v || b.eval v
  | .and a b => a.eval v && b.eval v

def Fml.sd (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler) (L : ℕ → Sampler × Sampler) :
    Fml → Sampler × Sampler
  | .lit i true => T (L i)
  | .lit i false => T (swapS (L i))
  | .or a b => orS k (a.sd k T L) (b.sd k T L)
  | .and a b => andS k (a.sd k T L) (b.sd k T L)

def Fml.leaves : Fml → List ℕ
  | .lit i _ => [i]
  | .or a b => a.leaves ++ b.leaves
  | .and a b => a.leaves ++ b.leaves

def Fml.bal (op : Fml → Fml → Fml) : ℕ → List Fml → Fml
  | 0, _ => .lit 0 true
  | f + 1, l =>
    match l with
    | [] => .lit 0 true
    | [a] => a
    | _ => op (Fml.bal op f (l.take (l.length / 2))) (Fml.bal op f (l.drop (l.length / 2)))

def Fml.ors (l : List Fml) : Fml := Fml.bal .or l.length l

def Fml.ands (l : List Fml) : Fml := Fml.bal .and l.length l

def leafIdx (n q τ u v i : ℕ) : ℕ := ((τ * q + u) * q + v) * n + i

def decodeFml (G : CNF) (n q rounds : ℕ) : Fml :=
  Fml.ors ((List.range rounds).flatMap fun τ =>
    (List.range q).flatMap fun u =>
      (List.range q).map fun v =>
        Fml.ands (G.map fun c => Fml.ors (c.map fun l => .lit (leafIdx n q τ u v l.1) l.2)))

end B0016
