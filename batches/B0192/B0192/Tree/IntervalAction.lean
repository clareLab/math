module

public import B0192.Tree.ComponentTree
public import B0192.Propositions

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P]

structure IntervalCover (T : TreeAction P) where
  graph : ℤ → SimpleGraph T.V
  le : ∀ i, graph i ≤ T.graph
  cover : ∀ x y, T.graph.Adj x y → ∃ j, (graph j).Adj x y
  interval : HasIntervalSupport graph
  invariant : ∀ i (a : P) {x y}, (graph i).Adj x y → (graph i).Adj (a • x) (a • y)

namespace IntervalCover

variable {T : TreeAction P} (Y : T.IntervalCover)

def translate (g : P) (a : LevelComponent Y.graph) : LevelComponent Y.graph :=
  ⟨a.1, a.2.map (⟨fun x => g • x, Y.invariant a.1 g⟩ : Y.graph a.1 →g Y.graph a.1)⟩

theorem translate_levelComponent (g : P) (i : ℤ) (x : T.V) :
    Y.translate g (levelComponent Y.graph i x) = levelComponent Y.graph i (g • x) := rfl

@[instance_reducible]
def action : MulAction P (LevelComponent Y.graph) where
  smul := Y.translate
  one_smul := by
    rintro ⟨i, c⟩
    induction c using ConnectedComponent.ind with
    | h x =>
      change levelComponent Y.graph i ((1 : P) • x) = levelComponent Y.graph i x
      rw [one_smul]
  mul_smul := by
    rintro a b ⟨i, c⟩
    induction c using ConnectedComponent.ind with
    | h x =>
      change levelComponent Y.graph i ((a * b) • x) = levelComponent Y.graph i (a • b • x)
      rw [mul_smul]

def tree : TreeAction P where
  V := LevelComponent Y.graph
  graph := componentGraph Y.graph
  isTree := componentGraph_isTree Y.graph T.isTree Y.le Y.cover Y.interval
  action := Y.action
  map_adj := by
    rintro g a b ⟨i, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact levelComponent_adj Y.graph i (g • x)
    exact (levelComponent_adj Y.graph i (g • x)).symm
  no_inversion := by
    rintro g a b ⟨i, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h h'
    · have he : i = i + 1 := congrArg Sigma.fst h
      omega
    have he : i = i + 1 := congrArg Sigma.fst h'
    omega

def vertex (i : ℤ) (x : T.V) : Y.tree.V := levelComponent Y.graph i x

theorem smul_vertex (g : P) (i : ℤ) (x : T.V) :
    g • Y.vertex i x = Y.vertex i (g • x) := rfl

theorem vertex_orbit (i j : ℤ) (x y : T.V) (a : P)
    (h : a • Y.vertex i x = Y.vertex j y) : i = j :=
  congrArg Sigma.fst h

theorem vertex_eq_iff (i : ℤ) (x y : T.V) :
    Y.vertex i x = Y.vertex i y ↔ (Y.graph i).Reachable x y := by
  constructor
  · intro h
    change Sigma.mk i _ = Sigma.mk i _ at h
    rw [Sigma.mk.inj_iff] at h
    exact ConnectedComponent.exact (eq_of_heq h.2)
  exact fun h => congrArg (Sigma.mk i) (ConnectedComponent.sound h)

theorem mem_stabilizer_vertex_iff (i : ℤ) (x : T.V) (a : P) :
    a ∈ MulAction.stabilizer P (Y.vertex i x) ↔ (Y.graph i).Reachable (a • x) x := by
  rw [MulAction.mem_stabilizer_iff, smul_vertex, vertex_eq_iff]

end IntervalCover

end B0192.TreeAction
