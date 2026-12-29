module

public import B0178.Valuation.Transversal

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {R : Type} [AddCommGroup R] [LinearOrder R]
  {ν : Finset (PrismPoint N l) → R} {x y z : PrismPoint N l}

def prismOffset (ν : Finset (PrismPoint N l) → R) : R :=
  ν {P, B, Z0} - ν {P, A, Z0} + prismDifference ν X1

open scoped Classical in
def prismBound (ν : Finset (PrismPoint N l) → R) (x : PrismPoint N l) : R :=
  if PrismLine.Mem .Y x then ν {P, A, x} + prismOffset ν
  else ν {P, B, x} + prismDifference ν X1

omit [LinearOrder R] in
theorem prismBound_X (hx : OnPencil .X x) :
    prismBound ν x = ν {P, B, x} + prismDifference ν X1 := by
  exact ite_eq_right (hx.notMem (D := .Y) trivial trivial (by simp))

omit [LinearOrder R] in
theorem prismBound_Y (hy : OnPencil .Y y) : prismBound ν y = ν {P, A, y} + prismOffset ν :=
  ite_eq_left hy.1

omit [LinearOrder R] in
theorem prismBound_Z (hz : OnPencil .Z z) :
    prismBound ν z = ν {P, B, z} + prismDifference ν X1 :=
  ite_eq_right (hz.notMem (D := .Y) trivial trivial (by simp))

theorem prismBound_Z_eq (hν : IsMatroidValuation (prismMatroid N l) ν)
    (hz : OnPencil .Z z) : prismBound ν z = ν {P, A, z} + prismOffset ν := by
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hb : OnPencil .Y (B : PrismPoint N l) := ⟨trivial, by simp⟩
  have h₀ : OnPencil .Z (Z0 : PrismPoint N l) := ⟨trivial, by simp⟩
  have h := prism_exchange_pencil hν (by trivial) (by trivial) (by trivial)
    (by simp) (by simp) hz h₀ ha hb
  rw [triple_swap₂₃ P z B, triple_swap₂₃ P z A, triple_swap₂₃ P Z0 B, triple_swap₂₃ P Z0 A] at h
  rw [prismBound_Z hz, prismOffset, ← h]
  abel

theorem prismBound_balanced (hν : IsMatroidValuation (prismMatroid N l) ν)
    (hx : OnPencil .X x) (hy : OnPencil .Y y) (hz : OnPencil .Z z) :
    prismBound ν x + ν {P, y, z} = prismBound ν z + ν {P, x, y} ∧
    prismBound ν y + ν {P, x, z} = prismBound ν z + ν {P, x, y} := by
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hb : OnPencil .Y (B : PrismPoint N l) := ⟨trivial, by simp⟩
  have h₁ := prism_exchange_pencil hν (by trivial) (by trivial) (by trivial)
    (by simp) (by simp) hy hb hx hz
  have h₂ := prism_exchange_pencil hν (by trivial) (by trivial) (by trivial)
    (by simp) (by simp) hx ha hy hz
  rw [triple_swap₂₃ P y x] at h₁
  constructor
  · rw [prismBound_X hx, prismBound_Z hz, eq_add_of_sub_eq h₁]
    abel
  · rw [prismBound_Y hy, prismBound_Z_eq hν hz, eq_add_of_sub_eq h₂]
    abel

def HasPrismBound (ν : Finset (PrismPoint N l) → R) (x : PrismPoint N l) : Prop :=
  IsLowerBound ν x (prismBound ν x)

variable [IsOrderedAddMonoid R]

theorem prismBound_transversal (hν : IsMatroidValuation (prismMatroid N l) ν)
    (hx : OnPencil .X x) (hy : OnPencil .Y y) (hz : OnPencil .Z z)
    (D : PrismLine N l) (hdx : D.Mem x) (hdy : D.Mem y) (hdz : D.Mem z) :
    (HasPrismBound ν y → HasPrismBound ν z → HasPrismBound ν x) ∧
    (HasPrismBound ν x → HasPrismBound ν z → HasPrismBound ν y) ∧
    (HasPrismBound ν x → HasPrismBound ν y → HasPrismBound ν z) := by
  have hxy := hx.ne hy trivial trivial (by simp)
  have hxz := hx.ne hz trivial trivial (by simp)
  have hyz := hy.ne hz trivial trivial (by simp)
  obtain ⟨h₁, h₂⟩ := prismBound_balanced hν hx hy hz
  refine ⟨prism_le_of_circuit hν hxy hxz hyz hx.2 hy.2 hz.2
    (prismMatroid_not_isBase D hdx hdy hdz) (hy.isBase hz trivial trivial (by simp))
    (h₁.trans h₂.symm) h₁, ?_, ?_⟩
  · apply prism_le_of_circuit hν hxy.symm hyz hxz hy.2 hx.2 hz.2
      (prismMatroid_not_isBase D hdy hdx hdz) (hx.isBase hz trivial trivial (by simp))
      (h₂.trans h₁.symm)
    rwa [triple_swap₂₃ P y x]
  · apply prism_le_of_circuit hν hxz.symm hyz.symm hxy hz.2 hx.2 hy.2
      (prismMatroid_not_isBase D hdz hdx hdy) (hx.isBase hy trivial trivial (by simp))
    · rw [triple_swap₂₃ P z y]
      exact h₁.symm
    · rw [triple_swap₂₃ P z x]
      exact h₂.symm

end B0178
