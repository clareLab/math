module

public import B0178.Representation.Frame
public import B0178.Valuation.PrismBases
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K]

def detThree (x y z : Fin 3 → K) : K := Matrix.det (Matrix.of ![x, y, z])

theorem detThree_eq (x y z : Fin 3 → K) :
    detThree x y z = x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
      x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := by
  simp [detThree, Matrix.det_fin_three]

theorem affine_eq_of_detThree_eq_zero (x y z w : Fin 3 → K)
    (hx : x 1 ≠ 0) (hy : y 2 ≠ 0) (hz : z 1 ≠ 0) (hw : w 1 ≠ 0)
    (hx' : x 2 = 0) (hy' : y 1 = 0) (hzw : w 1 * z 2 = w 2 * z 1)
    (h : detThree x y z = 0) :
    x 0 / x 1 + y 0 / y 2 * (w 2 / w 1) = z 0 / z 1 := by
  rw [detThree_eq, hx', hy'] at h
  field_simp
  linear_combination -(w 1) * h - x 1 * y 0 * hzw

structure IsPrismRepresentation (S : Set (Finset (PrismPoint N l)))
    (v : PrismPoint N l → Fin 3 → K) : Prop where
  point : v P = ![1, 0, 0]
  left : v A = ![0, 1, 0]
  right : v B = ![0, 0, 1]
  bases : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    (({a, b, c} : Finset _) ∈ S ↔ detThree (v a) (v b) (v c) ≠ 0)

variable {S : Set (Finset (PrismPoint N l))} {v : PrismPoint N l → Fin 3 → K}

theorem HasPrismBases.exists_representation (hs : HasPrismBases S) {p : ℕ}
    (hp : p ∈ linearCharacteristicSetOfBases S) :
    ∃ (L : Type) (_ : Field L) (v : PrismPoint N l → Fin 3 → L),
      ringChar L = p ∧ IsPrismRepresentation S v := by
  obtain ⟨L, _, m, u, rfl, hu⟩ := hp
  have hr (s : Finset (PrismPoint N l)) :
      s ∈ S ↔ Function.Bijective (restrictTo (rowSpace u) ↑s) :=
    (hu s).trans (bijective_restrictTo_rowSpace_iff u ↑s).symm
  have h := (hr _).mp hs.frame
  rw [triple_swap₂₃ P B A, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at h
  obtain ⟨v, hv, hP, hA, hB⟩ := exists_rowSpace_of_frame _ (by simp) (by simp) (by simp) h
  refine ⟨L, inferInstance, v, rfl, hP, hA, hB, fun a b c hab hac hbc => ?_⟩
  rw [hr, ← hv, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  exact bijective_restrictTo_triple_iff v hab hac hbc

theorem IsPrismRepresentation.detThree_eq_zero (hv : IsPrismRepresentation S v)
    (hs : HasPrismBases S) {a b c : PrismPoint N l} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (D : PrismLine N l) (ha : D.Mem a) (hb : D.Mem b) (hc : D.Mem c) :
    detThree (v a) (v b) (v c) = 0 := by
  by_contra h
  exact prismMatroid_not_isBase D ha hb hc
    (hs.subset _ ((hv.bases _ _ _ hab hac hbc).mpr h))

theorem IsPrismRepresentation.left_ne_zero (hv : IsPrismRepresentation S v)
    {x : PrismPoint N l} (hx : x ≠ P) (hb : x ≠ B) (h : ({P, B, x} : Finset _) ∈ S) :
    v x 1 ≠ 0 := by
  have h₁ := (hv.bases P B x (by simp) hx.symm hb.symm).mp h
  simpa [detThree_eq, hv.point, hv.right] using h₁

theorem IsPrismRepresentation.right_ne_zero (hv : IsPrismRepresentation S v)
    {x : PrismPoint N l} (hx : x ≠ P) (ha : x ≠ A) (h : ({P, A, x} : Finset _) ∈ S) :
    v x 2 ≠ 0 := by
  have h₁ := (hv.bases P A x (by simp) hx.symm ha.symm).mp h
  simpa [detThree_eq, hv.point, hv.left] using h₁

end B0178
