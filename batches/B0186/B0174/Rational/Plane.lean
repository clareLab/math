module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import B0174.Gap.Generation

@[expose] public section

namespace B0174

open scoped LinearAlgebra.Projectivization

open Finset

noncomputable section

variable (p : ℕ) [Fact p.Prime]

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev ProjPlane : Type := ℙ (ZMod p) (Fin 3 → ZMod p)

instance : Fintype (ProjPlane p) := Fintype.ofFinite _

instance : DecidableEq (ProjPlane p) := Classical.decEq _

theorem card_projPlane : Fintype.card (ProjPlane p) = p ^ 2 + p + 1 := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank (k := ZMod p)
    (V := Fin 3 → ZMod p) (n := 3) (by simp)]
  simp [Finset.sum_range_succ]
  ring

variable {p}

theorem exists_smul_pair {x y x' y' : ProjPlane p} (h : x ≠ y) (h' : x' ≠ y') :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p), g • x = x' ∧ g • y = y' :=
  MulAction.is_two_pretransitive_iff.mp inferInstance h h'

theorem mulVec_ne_zero (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) {v : Fin 3 → ZMod p}
    (hv : v ≠ 0) : Matrix.mulVec g.1 v ≠ 0 := by
  intro h
  apply hv
  have h2 : Matrix.mulVec (g⁻¹).1 (Matrix.mulVec g.1 v) = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [← h2, h, Matrix.mulVec_zero]

theorem smul_mk_eq (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) (v : Fin 3 → ZMod p)
    (hv : v ≠ 0) :
    g • Projectivization.mk (ZMod p) v hv =
      Projectivization.mk (ZMod p) (Matrix.mulVec g.1 v) (mulVec_ne_zero g hv) :=
  rfl

def affinePoint (x : ZMod p × ZMod p) : ProjPlane p :=
  Projectivization.mk (ZMod p) ![x.1, 1, x.2] (fun h => by
    have := congrFun h 1
    simp at this)

theorem affinePoint_injective : Function.Injective (affinePoint (p := p)) := by
  intro x y h
  unfold affinePoint at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have h1 := congrFun ha 1
  simp [Units.smul_def] at h1
  have h0 := congrFun ha 0
  have h2 := congrFun ha 2
  simp [h1] at h0 h2
  exact Prod.ext h0.symm h2.symm

theorem transvection_mulVec_affine (k : ZMod p) (x : ZMod p × ZMod p) :
    Matrix.mulVec
      (elementarySL 0 1 k : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)).1 ![x.1, 1, x.2] =
      ![x.1 + k, 1, x.2] := by
  rw [coe_elementarySL (by decide)]
  ext i
  fin_cases i <;>
    simp [Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.single_apply]

theorem smul_affinePoint_ne (k : ZMod p) (hk : k ≠ 0) (x : ZMod p × ZMod p) :
    elementarySL 0 1 k • affinePoint x ≠ affinePoint x := by
  intro h
  unfold affinePoint at h
  rw [smul_mk_eq, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [transvection_mulVec_affine] at ha
  have h1 := congrFun ha 1
  simp [Units.smul_def] at h1
  have h0 := congrFun ha 0
  simp [h1] at h0
  exact hk (by simpa using h0)

theorem card_fixed_le (k : ZMod p) (hk : k ≠ 0) :
    (univ.filter fun x : ProjPlane p => elementarySL 0 1 k • x = x).card ≤ p + 1 := by
  set F := univ.filter fun x : ProjPlane p => elementarySL 0 1 k • x = x
  set I := (univ : Finset (ZMod p × ZMod p)).image affinePoint
  have hI : I.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ affinePoint_injective, Finset.card_univ,
      Fintype.card_prod, ZMod.card, sq]
  have hdisj : Disjoint F I := by
    rw [Finset.disjoint_left]
    intro x hx hxI
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hxI
    exact smul_affinePoint_ne k hk y (Finset.mem_filter.mp hx).2
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle : (F ∪ I).card ≤ p ^ 2 + p + 1 := by
    rw [← card_projPlane p]
    exact Finset.card_le_univ _
  linarith

end

end B0174
