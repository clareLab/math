module

public import B0206.Defs.Couple
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace B0206

noncomputable section

structure ForestShape where
  Node : Type
  [fintype : Fintype Node]
  [decEq : DecidableEq Node]
  parent : Node → Option Node
  rank : Node → ℕ
  rank_lt : ∀ v u, parent v = some u → rank u < rank v
attribute [instance] ForestShape.fintype ForestShape.decEq

def ForestShape.ancestorAt (S : ForestShape) (v : S.Node) : ℕ → Option S.Node
  | 0 => some v
  | n + 1 => (S.ancestorAt v n).bind S.parent
def ForestShape.IsAncestor (S : ForestShape) (u v : S.Node) : Prop :=
  ∃ n, S.ancestorAt v n = some u
noncomputable def ForestShape.segment (S : ForestShape) (u v : S.Node) : Finset S.Node := by
  classical exact Finset.univ.filter fun w => S.IsAncestor u w ∧ S.IsAncestor w v

structure NormedForest extends ForestShape where
  X : Node → Type
  [normed : ∀ v, NormedAddCommGroup (X v)]
  [space : ∀ v, NormedSpace ℝ (X v)]
  [findim : ∀ v, FiniteDimensional ℝ (X v)]
  edge : ∀ v u, parent v = some u → X u →L[ℝ] X v
attribute [instance] NormedForest.normed NormedForest.space NormedForest.findim

structure HilbertForest extends ForestShape where
  dim : Node → ℕ
  edge : ∀ v u, parent v = some u →
    EuclideanSpace ℝ (Fin (dim u)) →L[ℝ] EuclideanSpace ℝ (Fin (dim v))
def HilbertForest.toNormed (T : HilbertForest) : NormedForest :=
  { T.toForestShape with X := fun v => EuclideanSpace ℝ (Fin (T.dim v)), edge := T.edge }

namespace NormedForest
variable (T : NormedForest)
abbrev Family : Type := ∀ v : T.Node, T.X v
abbrev DualFamily : Type := ∀ v : T.Node, StrongDual ℝ (T.X v)
def transfer (v u : T.Node) : T.X u →L[ℝ] T.X v :=
  if h : u = v then by subst h; exact ContinuousLinearMap.id ℝ _
  else match hp : T.parent v with
    | none => 0
    | some w => (T.edge v w hp).comp (transfer w u)
termination_by T.rank v
decreasing_by exact T.rank_lt v w hp
def TransferLE (c : ℝ) : Prop := ∀ v u, ‖T.transfer v u‖ ≤ c
def increment (f : T.Family) (v : T.Node) : T.X v :=
  match h : T.parent v with
  | none => f v
  | some u => f v - T.edge v u h (f u)
def normA (f : T.Family) : ℝ := ∑ v, ‖T.increment f v‖
def normB (f : T.Family) : ℝ := ⨆ v, ‖f v‖
def wNorm (p : ℝ) : T.Family → ℝ := kNorm T.normA T.normB p
def tensorA (r : ℝ) (n : ℕ) (F : Fin n → T.Family) : ℝ :=
  ∑ v, (∑ i, ‖T.increment (F i) v‖ ^ r) ^ (1 / r)
def tensorB (r : ℝ) (n : ℕ) (F : Fin n → T.Family) : ℝ :=
  ⨆ v, (∑ i, ‖F i v‖ ^ r) ^ (1 / r)
def tensorW (p r : ℝ) (n : ℕ) : (Fin n → T.Family) → ℝ :=
  kNorm (T.tensorA r n) (T.tensorB r n) p
def pair (μ : T.DualFamily) (f : T.Family) : ℝ := ∑ v, μ v (f v)
def phi (μ : T.DualFamily) (u : T.Node) : StrongDual ℝ (T.X u) :=
  ∑ v, (μ v).comp (T.transfer v u)
def dualA (μ : T.DualFamily) : ℝ := ∑ v, ‖μ v‖
def dualB (μ : T.DualFamily) : ℝ := ⨆ u, ‖T.phi μ u‖
def circNorm (p : ℝ) : T.DualFamily → ℝ := kNorm T.dualA T.dualB p
def dualTensorA (r : ℝ) (n : ℕ) (M : Fin n → T.DualFamily) : ℝ :=
  ∑ v, (∑ i, ‖M i v‖ ^ r) ^ (1 / r)
def dualTensorB (r : ℝ) (n : ℕ) (M : Fin n → T.DualFamily) : ℝ :=
  ⨆ u, (∑ i, ‖T.phi (M i) u‖ ^ r) ^ (1 / r)
def circTensor (p r : ℝ) (n : ℕ) : (Fin n → T.DualFamily) → ℝ :=
  kNorm (T.dualTensorA r n) (T.dualTensorB r n) p
def wDual (p : ℝ) (μ : T.DualFamily) : ℝ :=
  sSup ((fun f => T.pair μ f) '' {f | T.wNorm p f ≤ 1})
def circDual (p : ℝ) (f : T.Family) : ℝ :=
  sSup ((fun μ => T.pair μ f) '' {μ | T.circNorm p μ ≤ 1})
def tensorWDual (p s : ℝ) (n : ℕ) (M : Fin n → T.DualFamily) : ℝ :=
  sSup ((fun F => ∑ i, T.pair (M i) (F i)) '' {F | T.tensorW p s n F ≤ 1})
def tensorCircDual (p s : ℝ) (n : ℕ) (F : Fin n → T.Family) : ℝ :=
  sSup ((fun M => ∑ i, T.pair (M i) (F i)) '' {M | T.circTensor p s n M ≤ 1})
end NormedForest

end

end B0206
