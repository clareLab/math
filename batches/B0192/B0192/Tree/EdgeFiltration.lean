module

public import B0192.Tree.EdgeComplement

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

structure EdgeEmbedding (T : TreeAction P) where
  l : P → T.V
  r : P → T.V
  adj : ∀ a, T.graph.Adj (l a) (r a)
  injective : Function.Injective (fun a => s(l a, r a))
  left : ∀ g a, l (g * a) = g • l a
  right : ∀ g a, r (g * a) = g • r a

namespace EdgeEmbedding

variable (e : T.EdgeEmbedding)

def edge (p : P) := s(e.l p, e.r p)

def complement : SimpleGraph T.V := T.graph.deleteEdges (Set.range e.edge)

def filtration (f : P → ℕ) (i : ℕ) : SimpleGraph T.V where
  Adj x y := T.graph.Adj x y ∧ ∀ a : P, s(x, y) = e.edge a → i ≤ f a
  symm := by
    constructor
    rintro a b ⟨h, hp⟩
    exact ⟨h.symm, fun p he => hp p (Sym2.eq_swap.trans he)⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem filtration_le (f : P → ℕ) (i : ℕ) : e.filtration f i ≤ T.graph := fun _ _ h => h.1

theorem filtration_antitone (f : P → ℕ) (i : ℕ) : e.filtration f (i + 1) ≤ e.filtration f i := by
  rintro _ _ ⟨h, hp⟩
  exact ⟨h, fun a he => (Nat.le_succ i).trans (hp a he)⟩

theorem complement_le_filtration (f : P → ℕ) (i : ℕ) : e.complement ≤ e.filtration f i := by
  intro x y h
  obtain ⟨ha, hn⟩ := deleteEdges_adj.mp h
  exact ⟨ha, fun a he => (hn ⟨a, he.symm⟩).elim⟩

theorem filtration_adj (f : P → ℕ) (i : ℕ) (a : P) :
    (e.filtration f i).Adj (e.l a) (e.r a) ↔ i ≤ f a := by
  exact ⟨fun h => h.2 a rfl, fun h => ⟨e.adj _, fun b he => e.injective he ▸ h⟩⟩

theorem smul_eq {a : P} {x y : T.V} (he : s(x, y) = s(e.l a, e.r a)) (g : P) :
    s(g • x, g • y) = s(e.l (g * a), e.r (g * a)) := by
  rw [e.left, e.right]
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  exact Sym2.eq_swap

theorem filtration_invariant {f : P → ℕ} (i : ℕ) (g : P) (hg : ∀ z, f (g * z) = f z)
    {x y : T.V} (h : (e.filtration f i).Adj x y) :
    (e.filtration f i).Adj (g • x) (g • y) := by
  refine ⟨T.map_adj g h.1, fun a he => ?_⟩
  have hm := e.smul_eq (a := a) he g⁻¹
  rw [inv_smul_smul, inv_smul_smul] at hm
  have hv := h.2 _ hm
  rwa [← hg, mul_inv_cancel_left] at hv

theorem free {a : P} {x y : T.V} (he : s(x, y) = s(e.l a, e.r a))
    (g : P) (hx : g • x = x) (hy : g • y = y) : g = 1 := by
  have hh := e.smul_eq he g
  rw [hx, hy, he] at hh
  exact mul_eq_right.mp (e.injective hh.symm)

end EdgeEmbedding

end B0192.TreeAction
