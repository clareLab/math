module

public import B0136.Space
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

namespace B0136

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def graphMatrix {R : Type*} [Zero R] [One R] (A : Matrix (Plane × ι) (Plane × ι) R) :
    Matrix (Space × ι) (Plane × ι) R :=
  Matrix.of fun r c => if r.1.1 = 0 then (if (r.1.2, r.2) = c then 1 else 0) else A (r.1.2, r.2) c

def hyperplaneMatrix {R : Type*} [Zero R] [One R] (t : Space) (ε : ZMod 2)
    (A : Matrix (Plane × ι) (Plane × ι) R) : Matrix (Plane × ι) (Plane × ι) R :=
  Matrix.of fun r c => graphMatrix A (coordinateMap t (ε, r.1), r.2) c

def HyperplaneMatricesInvertible (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) : Prop :=
  ∀ t : Space, t ≠ 0 → ∀ ε : ZMod 2, IsUnit (hyperplaneMatrix t ε A)

def reduce (X : Space × ι → ℤ) : Space × ι → ZMod 2 := fun k => (X k : ZMod 2)

def liftVector (Y : Space × ι → ZMod 2) : Space × ι → ℤ := fun k => ((Y k).val : ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_liftVector (Y : Space × ι → ZMod 2) : reduce (liftVector Y) = Y := by
  funext k
  simp [reduce, liftVector]

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_add (X Y : Space × ι → ℤ) : reduce (X + Y) = reduce X + reduce Y := by
  funext k
  simp [reduce]

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_smul (c : ℤ) (X : Space × ι → ℤ) : reduce (c • X) = (c : ZMod 2) • reduce X := by
  funext k
  simp [reduce]

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_zero : reduce (0 : Space × ι → ℤ) = 0 := by
  funext k
  simp [reduce]

def latticeOfMatrix (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) :
    Submodule ℤ (Space × ι → ℤ) where
  carrier := {X | ∃ x, reduce X = graphMatrix A *ᵥ x}
  add_mem' := by
    rintro X Y ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [reduce_add, hx, hy, mulVec_add]⟩
  zero_mem' := ⟨0, by rw [reduce_zero, mulVec_zero]⟩
  smul_mem' := by
    rintro c X ⟨x, hx⟩
    exact ⟨(c : ZMod 2) • x, by rw [reduce_smul, hx, mulVec_smul]⟩

theorem mem_latticeOfMatrix (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (X : Space × ι → ℤ) :
    X ∈ latticeOfMatrix A ↔ ∃ x, reduce X = graphMatrix A *ᵥ x := Iff.rfl

theorem liftVector_mem (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (x : Plane × ι → ZMod 2) :
    liftVector (graphMatrix A *ᵥ x) ∈ latticeOfMatrix A :=
  ⟨x, reduce_liftVector _⟩

theorem two_smul_mem (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (X : Space × ι → ℤ) :
    (2 : ℤ) • X ∈ latticeOfMatrix A := by
  refine ⟨0, ?_⟩
  rw [reduce_smul, mulVec_zero]
  have : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [this, zero_smul]

def signRepresentation :
    Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (Space × ι → ℤ) where
  toFun g :=
    { toFun := fun X k => sign (dot k.1 (toSpace g)) * X k
      map_add' := fun X Y => by
        funext k
        simp [mul_add]
      map_smul' := fun c X => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := by
    refine LinearMap.ext fun X => funext fun k => ?_
    simp [toSpace_one, dot_zero_right, sign_zero]
  map_mul' g h := by
    refine LinearMap.ext fun X => funext fun k => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, toSpace_mul,
      dot_add_right, sign_add]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem signRepresentation_apply (g : Multiplicative (Fin 3 → ZMod 2)) (X : Space × ι → ℤ)
    (k : Space × ι) : signRepresentation g X k = sign (dot k.1 (toSpace g)) * X k := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_signRepresentation (g : Multiplicative (Fin 3 → ZMod 2)) (X : Space × ι → ℤ) :
    reduce (signRepresentation g X) = reduce X := by
  funext k
  simp [reduce, signRepresentation_apply, intCast_sign]

theorem latticeOfMatrix_le_comap (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2))
    (g : Multiplicative (Fin 3 → ZMod 2)) :
    latticeOfMatrix A ≤ (latticeOfMatrix A).comap (signRepresentation g) := by
  intro X hX
  rw [Submodule.mem_comap, mem_latticeOfMatrix, reduce_signRepresentation]
  exact hX

def latticeRepresentation (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) :
    Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (latticeOfMatrix A) :=
  signRepresentation.subrepresentation (latticeOfMatrix A) (latticeOfMatrix_le_comap A)

theorem latticeRepresentation_apply_coe (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2))
    (g : Multiplicative (Fin 3 → ZMod 2)) (X : latticeOfMatrix A) :
    ((latticeRepresentation A g X : latticeOfMatrix A) : Space × ι → ℤ) =
      signRepresentation g (X : Space × ι → ℤ) := rfl

end B0136
