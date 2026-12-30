module

public import B0194.Groups.RootedTree
public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

universe u

structure FourPointDistance (G : Type u) [Group G] where
  d : G → G → ℤ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  invariant : ∀ g x y, d (g * x) (g * y) = d x y
  four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

namespace FourPointDistance

variable {G : Type u} [Group G] (D : FourPointDistance G)

structure Vertex where
  f : G → ℤ
  le : ∀ x y, 2 * D.d x y ≤ f x + f y
  tight : ∀ x, ∃ y, 2 * D.d x y = f x + f y
  parity : ∀ x y, f x % 2 = f y % 2

variable {D}

theorem Vertex.ext {a b : D.Vertex} (h : ∀ x, a.f x = b.f x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem Vertex.nonneg (a : D.Vertex) (x : G) : 0 ≤ a.f x := by
  have h := a.le x x
  rw [D.self] at h
  omega

variable (D)

def root : D.Vertex where
  f x := 2 * D.d x 1
  le x y := by
    have h := D.four x y 1 1
    rw [D.self, add_zero, max_self] at h
    omega
  tight x := ⟨1, by rw [D.self]; omega⟩
  parity x y := by omega

def graph : SimpleGraph D.Vertex where
  Adj a b := ∀ x, a.f x + 1 = b.f x ∨ b.f x + 1 = a.f x
  symm := ⟨fun _ _ h x => (h x).symm⟩
  loopless := ⟨fun a h => by have := h 1; omega⟩

variable {D}

theorem Vertex.eq_root (a : D.Vertex) (ha : a.f 1 = 0) : a = D.root := by
  apply Vertex.ext
  intro x
  obtain ⟨y, hy⟩ := a.tight x
  have h := D.root.le x y
  change 2 * D.d x y ≤ 2 * D.d x 1 + 2 * D.d y 1 at h
  change a.f x = 2 * D.d x 1
  have := a.le x 1
  have := a.le y 1
  omega

def Vertex.opposite (a : D.Vertex) (x : G) : Prop :=
  2 * D.d x 1 = a.f x + a.f 1

theorem Vertex.lt_of_not_opposite (a : D.Vertex) {x y : G}
    (hx : ¬ a.opposite x) (hy : ¬ a.opposite y) :
    2 * D.d x y + 2 ≤ a.f x + a.f y := by
  obtain ⟨z, hz⟩ := a.tight 1
  have h := D.four x y 1 z
  have := a.le x z
  have := a.le y z
  have := a.le x 1
  have := a.le y 1
  have := a.parity x y
  unfold opposite at hx hy
  omega

open scoped Classical

def Vertex.parent (a : D.Vertex) (ha : 0 < a.f 1) : D.Vertex where
  f x := if a.opposite x then a.f x + 1 else a.f x - 1
  le x y := by
    have := a.le x y
    by_cases hx : a.opposite x
    · rw [ite_eq_left hx]
      split <;> omega
    by_cases hy : a.opposite y
    · rw [ite_eq_right hx, ite_eq_left hy]
      omega
    rw [ite_eq_right hx, ite_eq_right hy]
    have := a.lt_of_not_opposite hx hy
    omega
  tight x := by
    have hn : ¬ a.opposite 1 := by unfold opposite; rw [D.self]; omega
    by_cases hx : a.opposite x
    · refine ⟨1, ?_⟩
      rw [ite_eq_left hx, ite_eq_right hn]
      unfold opposite at hx
      omega
    obtain ⟨y, hy⟩ := a.tight x
    have he : a.opposite y := by
      by_contra hn'
      have := a.lt_of_not_opposite hx hn'
      omega
    refine ⟨y, ?_⟩
    rw [ite_eq_right hx, ite_eq_left he]
    omega
  parity x y := by
    have := a.parity x y
    split_ifs <;> omega

theorem Vertex.parent_descends (a : D.Vertex) (ha : 0 < a.f 1) :
    Descends D.graph (fun v => v.f 1) a (a.parent ha) := by
  constructor
  · intro x
    simp only [parent]
    split <;> omega
  change (a.parent ha).f 1 < a.f 1
  have hn : ¬ a.opposite 1 := by unfold opposite; rw [D.self]; omega
  simp [parent, hn]

theorem Vertex.descend_value {a b : D.Vertex}
    (h : Descends D.graph (fun v => v.f 1) a b) (x : G) :
    b.f x = if a.opposite x then a.f x + 1 else a.f x - 1 := by
  have h1 : b.f 1 < a.f 1 := h.2
  have hx := h.1 x
  have inc (z : G) (hz : a.opposite z) : b.f z = a.f z + 1 := by
    have := b.le z 1
    have := h.1 z
    unfold opposite at hz
    omega
  split_ifs with he
  · exact inc x he
  obtain ⟨y, hy⟩ := b.tight x
  by_cases ho : a.opposite y
  · have := inc y ho
    have := a.le x y
    omega
  have := a.lt_of_not_opposite he ho
  have := h.1 y
  omega

variable (D)

theorem isTree : D.graph.IsTree := by
  refine isTree_of_unique_descent D.graph (fun v => v.f 1) D.root
    (fun v => v.nonneg 1) ?_ ?_ ?_
  · intro a b h
    have := h 1
    omega
  · intro a ha
    have hp : 0 < a.f 1 := lt_of_le_of_ne (a.nonneg 1) fun h => ha (a.eq_root h.symm)
    exact ⟨_, a.parent_descends hp⟩
  intro a b c hb hc
  exact Vertex.ext fun x => (Vertex.descend_value hb x).trans (Vertex.descend_value hc x).symm

instance : MulAction G D.Vertex where
  smul g a := {
    f x := a.f (g⁻¹ * x)
    le x y := by simpa only [D.invariant] using a.le (g⁻¹ * x) (g⁻¹ * y)
    tight x := by
      obtain ⟨y, hy⟩ := a.tight (g⁻¹ * x)
      refine ⟨g * y, ?_⟩
      rw [inv_mul_cancel_left, ← hy, ← D.invariant g (g⁻¹ * x) y, mul_inv_cancel_left]
    parity x y := a.parity _ _ }
  one_smul a := Vertex.ext fun x => by change a.f (1⁻¹ * x) = _; simp
  mul_smul g k a := Vertex.ext fun x => by
    change a.f ((g * k)⁻¹ * x) = a.f (k⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

def tree : TreeAction G where
  V := D.Vertex
  graph := D.graph
  isTree := D.isTree
  act := inferInstance
  adj_smul g _ _ h x := h (g⁻¹ * x)
  not_inversion g a b h he := by
    have hp : b.f 1 % 2 = a.f 1 % 2 := by rw [← he]; exact a.parity _ _
    have := h 1
    omega

theorem stabilizer_bound (a : D.tree.V) :
    ∃ b : ℤ, ∀ g ∈ D.tree.stab a, D.d g 1 ≤ b := by
  change D.Vertex at a
  refine ⟨a.f 1, fun g hg => ?_⟩
  have he : a.f (g⁻¹ * g) = a.f g :=
    congrArg (fun v : D.Vertex => v.f g) (show g • a = a from hg)
  rw [inv_mul_cancel] at he
  have := a.le g 1
  omega

end FourPointDistance

end B0194
