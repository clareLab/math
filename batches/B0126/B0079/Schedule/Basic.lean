module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

namespace B0079

universe u

structure GraphNetwork : Type 1 where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  graph : SimpleGraph V
  S : Type
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  source : S → V
  terminal : S → V

attribute [instance] GraphNetwork.fintypeV GraphNetwork.decEqV GraphNetwork.fintypeS
  GraphNetwork.decEqS

namespace GraphNetwork

variable (N : GraphNetwork)

def demandGraph : SimpleGraph N.V :=
  SimpleGraph.fromRel fun u v => ∃ i, N.source i = u ∧ N.terminal i = v

def AugmentedGirthAtLeast (g : ℕ) : Prop :=
  (∀ i, N.source i ≠ N.terminal i ∧ ¬ N.graph.Adj (N.source i) (N.terminal i)) ∧
    (∀ i j, s(N.source i, N.terminal i) = s(N.source j, N.terminal j) → i = j) ∧
    (g : ℕ∞) ≤ (N.graph ⊔ N.demandGraph).egirth

end GraphNetwork

def knowledge (F : Type u) [Field F] (N : GraphNetwork) {h : ℕ} {ι : Type}
    (receiver : ι → N.V) (time : ι → ℕ) (coeff : ι → N.S × Fin h → F) (v : N.V) (n : ℕ) :
    Submodule F (N.S × Fin h → F) :=
  Submodule.span F ({f | ∃ p : N.S × Fin h, N.source p.1 = v ∧ f = Pi.single p (1 : F)} ∪
    {f | ∃ t, receiver t = v ∧ time t < n ∧ f = coeff t})

structure ScheduledCode (F : Type u) [Field F] (N : GraphNetwork) (b h : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  sender : ι → N.V
  receiver : ι → N.V
  time : ι → ℕ
  coeff : ι → N.S × Fin h → F
  adj : ∀ t, N.graph.Adj (sender t) (receiver t)
  causal : ∀ t, coeff t ∈ knowledge F N receiver time coeff (sender t) (time t)
  decodes : ∀ i j, ∃ n,
    (Pi.single (i, j) 1 : N.S × Fin h → F) ∈ knowledge F N receiver time coeff (N.terminal i) n
  usage : ∀ u v, Fintype.card {t // s(sender t, receiver t) = s(u, v)} ≤ b

end B0079
