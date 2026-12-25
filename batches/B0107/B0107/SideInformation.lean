module

public import B0107.Basic.Values

@[expose] public section

namespace B0107

open Finset

theorem sideInformation_add {k : ℕ} {M : Type*} [AddCommGroup M] (y : Point k)
    (z g : Message k M) (c : Point k → M)
    (hg : ∀ x i, g x i = if agreementProduct x y i = 1 then c x else 0) :
    sideInformation y (z + g) = sideInformation y z := by
  funext x i j
  simp only [sideInformation, Pi.add_apply, hg]
  rcases agreementProduct_eq_zero_or_one x y i with h | h <;>
    rcases agreementProduct_eq_zero_or_one x y j with h' | h' <;> simp [h, h']

noncomputable def pivot {k : ℕ} (y x : Point k) : Coordinate k :=
  if agreementProduct x y 0 = 1 then 0
  else if h : ∃ p, agreementProduct x y p = 1 then h.choose else 0

theorem agreementProduct_pivot {k : ℕ} (y x : Point k) (h : ∃ p, agreementProduct x y p = 1) :
    agreementProduct x y (pivot y x) = 1 := by
  unfold pivot
  split_ifs with h0
  · exact h0
  · exact h.choose_spec

theorem pivot_self {k : ℕ} (y : Point k) : pivot y y = 0 := by
  simp [pivot, agreementProduct_self]

noncomputable def representative {k : ℕ} (y : Point k) :
    (Point k → Coordinate k → Coordinate k → ZMod 2) →ₗ[ZMod 2] Message k (ZMod 2) where
  toFun s x i := s x i (pivot y x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eq_representative_add {k : ℕ} (y : Point k) (z : Message k (ZMod 2)) (x : Point k)
    (i : Coordinate k) :
    z x i = representative y (sideInformation y z) x i +
      z x (pivot y x) * agreementProduct x y i := by
  change z x i = sideInformation y z x i (pivot y x) + _
  rcases agreementProduct_eq_zero_or_one x y i with h | h
  · simp [sideInformation, h]
  · have hp := agreementProduct_pivot y x ⟨i, h⟩
    simp [sideInformation, h, hp]

end B0107
