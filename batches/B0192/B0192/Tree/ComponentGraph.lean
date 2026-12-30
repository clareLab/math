module

public import B0192.Tree.Potential

@[expose] public section

namespace B0192

open SimpleGraph

universe u

variable {V : Type u} (Y : ℤ → SimpleGraph V)

abbrev LevelComponent := Σ j : ℤ, (Y j).ConnectedComponent

def levelComponent (j : ℤ) (x : V) : LevelComponent Y := ⟨j, (Y j).connectedComponentMk x⟩

def componentGraph : SimpleGraph (LevelComponent Y) where
  Adj a b := ∃ j x, (a = levelComponent Y j x ∧ b = levelComponent Y (j + 1) x) ∨
    (b = levelComponent Y j x ∧ a = levelComponent Y (j + 1) x)
  symm := by
    constructor
    rintro a b ⟨j, x, h⟩
    exact ⟨j, x, h.symm⟩
  loopless := by
    constructor
    rintro a ⟨j, x, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
      have he : j = j + 1 := congrArg Sigma.fst h <;> omega

theorem levelComponent_adj (j : ℤ) (x : V) :
    (componentGraph Y).Adj (levelComponent Y j x) (levelComponent Y (j + 1) x) :=
  ⟨j, x, Or.inl ⟨rfl, rfl⟩⟩

theorem levelComponent_reachable (j : ℤ) (x : V) :
    (componentGraph Y).Reachable (levelComponent Y 0 x) (levelComponent Y j x) := by
  induction j using Int.induction_on with
  | zero => exact .refl _
  | succ k ih => exact ih.trans (levelComponent_adj Y k x).reachable
  | pred k ih =>
    have h := levelComponent_adj Y (-(k : ℤ) - 1) x
    rw [sub_add_cancel] at h
    exact ih.trans h.symm.reachable

theorem componentGraph_connected {Γ : SimpleGraph V} (hΓ : Γ.Connected)
    (hc : ∀ x y, Γ.Adj x y → ∃ j, (Y j).Adj x y) : (componentGraph Y).Connected := by
  obtain ⟨o⟩ := hΓ.nonempty
  have he (x y : V) (w : Γ.Walk x y) :
      (componentGraph Y).Reachable (levelComponent Y 0 x) (levelComponent Y 0 y) := by
    induction w with
    | nil => exact .refl _
    | @cons a b c h w ih =>
      obtain ⟨j, hj⟩ := hc a b h
      have hh := levelComponent_reachable Y j a
      have ht : levelComponent Y j a = levelComponent Y j b :=
        congrArg (Sigma.mk j) (ConnectedComponent.sound hj.reachable)
      rw [ht] at hh
      exact (hh.trans (levelComponent_reachable Y j b).symm).trans ih
  have hall (z : LevelComponent Y) :
      (componentGraph Y).Reachable (levelComponent Y 0 o) z := by
    obtain ⟨j, d⟩ := z
    induction d using ConnectedComponent.ind with
    | h x =>
      obtain ⟨w⟩ := hΓ.preconnected o x
      exact (he o x w).trans (levelComponent_reachable Y j x)
  exact { preconnected := fun x y => (hall x).symm.trans (hall y)
          nonempty := ⟨levelComponent Y 0 o⟩ }

def HasIntervalSupport : Prop :=
  ∀ x y (i j k : ℤ), i ≤ j → j ≤ k → (Y i).Adj x y → (Y k).Adj x y → (Y j).Adj x y

end B0192
