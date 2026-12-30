module

public import B0192.Coproduct.HNN

@[expose] public section

namespace B0192

universe u

structure InvolutiveGraph where
  V : Type u
  A : Type u
  src : A → V
  rev : A → A
  rev_rev : Function.Involutive rev

namespace InvolutiveGraph

variable (Γ : InvolutiveGraph.{u}) (B : Γ.A → Type u)

abbrev Letter := Σ a : Γ.A, Option (B a)

def IsReduced (o : Γ.V) : Γ.V → List (Γ.Letter B) → Prop
  | x, [] => x = o
  | x, ⟨a, k⟩ :: l => x = Γ.src (Γ.rev a) ∧ IsReduced o (Γ.src a) l ∧
      (k = none → ∀ t : Option (B (Γ.rev a)), ∀ m, l ≠ ⟨Γ.rev a, t⟩ :: m)

abbrev ReducedPath (o x : Γ.V) := {l : List (Γ.Letter B) // Γ.IsReduced B o x l}

def emptyPath (o : Γ.V) : Γ.ReducedPath B o o := ⟨[], rfl⟩

abbrev Coordinate (o : Γ.V) (a : Γ.A) := Γ.ReducedPath B o (Γ.src a) × Option (B a)

variable {Γ B} {o : Γ.V} {a b : Γ.A}

def Appends (x : Γ.Coordinate B o a) (y : Γ.Coordinate B o b) : Prop :=
  y.2 = none ∧ y.1.val = ⟨a, x.2⟩ :: x.1.val

theorem Appends.unique {x : Γ.Coordinate B o a} {y z : Γ.Coordinate B o b}
    (hy : Appends x y) (hz : Appends x z) : y = z :=
  Prod.ext (Subtype.ext (hy.2.trans hz.2.symm)) (hy.1.trans hz.1.symm)

theorem Appends.left_unique {x : Γ.Coordinate B o a} {y z : Γ.Coordinate B o b}
    (hy : Appends y x) (hz : Appends z x) : y = z := by
  obtain ⟨h, h'⟩ := List.cons.inj (hy.2.symm.trans hz.2)
  exact Prod.ext (Subtype.ext h') (eq_of_heq (Sigma.mk.inj h).2)

theorem Appends.not_reverse {x : Γ.Coordinate B o a} {y z : Γ.Coordinate B o b}
    (hab : Γ.rev a = b) (hy : Appends x y) (hz : Appends z x) : False := by
  subst b
  have h := y.1.property
  rw [hy.2] at h
  exact h.2.2 hz.1 z.2 z.1.val hz.2

theorem exists_appends_or_reverse (hab : Γ.rev a = b) (x : Γ.Coordinate B o a) :
    ∃! y : Γ.Coordinate B o b, Appends x y ∨ Appends y x := by
  classical
  subst b
  have he : ∃ y : Γ.Coordinate B o (Γ.rev a), Appends x y ∨ Appends y x := by
    by_cases h : x.2 = none ∧ ∃ t : Option (B (Γ.rev a)), ∃ m, x.1.val = ⟨Γ.rev a, t⟩ :: m
    · obtain ⟨h₁, t, m, hm⟩ := h
      have hh := x.1.property
      rw [hm] at hh
      exact ⟨(⟨m, hh.2.1⟩, t), Or.inr ⟨h₁, hm⟩⟩
    · have hh : Γ.IsReduced B o (Γ.src (Γ.rev a)) (⟨a, x.2⟩ :: x.1.val) :=
        ⟨rfl, x.1.property, fun hx t m hm => h ⟨hx, t, m, hm⟩⟩
      exact ⟨(⟨_, hh⟩, none), Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨y, hy⟩ := he
  refine ⟨y, hy, fun z hz => ?_⟩
  rcases hz with hz | hz <;> rcases hy with hy | hy
  · exact hz.unique hy
  · exact (hz.not_reverse rfl hy).elim
  · exact (hy.not_reverse rfl hz).elim
  · exact hz.left_unique hy

noncomputable def crossing (B : Γ.A → Type u) (o : Γ.V) (hab : Γ.rev a = b) :
    Γ.Coordinate B o a ≃ Γ.Coordinate B o b := by
  have hba : Γ.rev b = a := by rw [← hab, Γ.rev_rev a]
  exact
    { toFun := fun x => (exists_appends_or_reverse hab x).choose
      invFun := fun y => (exists_appends_or_reverse hba y).choose
      left_inv := fun x => ((exists_appends_or_reverse hba _).choose_spec.2 x
        (exists_appends_or_reverse hab x).choose_spec.1.symm).symm
      right_inv := fun y => ((exists_appends_or_reverse hab _).choose_spec.2 y
        (exists_appends_or_reverse hba y).choose_spec.1.symm).symm }

theorem crossing_spec (hab : Γ.rev a = b) (x : Γ.Coordinate B o a) :
    Appends x (crossing B o hab x) ∨ Appends (crossing B o hab x) x :=
  (exists_appends_or_reverse hab x).choose_spec.1

theorem crossing_of_appends {x : Γ.Coordinate B o a} {y : Γ.Coordinate B o b}
    (hab : Γ.rev a = b) (h : Appends x y) : crossing B o hab x = y :=
  ((exists_appends_or_reverse hab x).choose_spec.2 y (.inl h)).symm

theorem crossing_of_reverse {x : Γ.Coordinate B o a} {y : Γ.Coordinate B o b}
    (hab : Γ.rev a = b) (h : Appends y x) : crossing B o hab x = y :=
  ((exists_appends_or_reverse hab x).choose_spec.2 y (.inr h)).symm

theorem crossing_symm (hab : Γ.rev a = b) (hba : Γ.rev b = a) :
    (crossing B o hab).symm = crossing B o hba := by
  apply Equiv.ext
  intro x
  apply (crossing B o hab).injective
  rw [Equiv.apply_symm_apply]
  rcases crossing_spec (o := o) hba x with h | h
  · exact (crossing_of_reverse hab h).symm
  · exact (crossing_of_appends hab h).symm

theorem crossing_length (hab : Γ.rev a = b) (x : Γ.Coordinate B o a)
    (h : x.2 = none → ∀ t : Option (B b), ∀ m, x.1.val ≠ ⟨b, t⟩ :: m) :
    x.1.val.length < (crossing B o hab x).1.val.length := by
  rcases crossing_spec hab x with ha | ha
  · rw [ha.2, List.length_cons]
    exact Nat.lt_succ_self _
  · exact (h ha.1 _ _ ha.2).elim

end InvolutiveGraph

end B0192
