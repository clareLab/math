module

public import B0194.Lemmas
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

@[expose] public noncomputable section

namespace B0194

universe u v

variable {R : Type u} {S : Type v} [Ring R] [Ring S] (φ : R →+* S)

namespace MatrixLocalization

inductive Generator : Type u
  | scalar (r : R)
  | entry (n : ℕ) (A : Mat R n n) (h : IsUnit (A.map φ)) (i j : Fin n)

abbrev Polynomial := FreeAlgebra ℤ (Generator φ)

def scalar (r : R) : Polynomial φ := FreeAlgebra.ι ℤ (.scalar r)

def inverse {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) : Mat (Polynomial φ) n n :=
  fun i j => FreeAlgebra.ι ℤ (.entry n A h i j)

inductive Relation : Polynomial φ → Polynomial φ → Prop
  | zero : Relation (scalar φ 0) 0
  | one : Relation (scalar φ 1) 1
  | add (x y : R) : Relation (scalar φ (x + y)) (scalar φ x + scalar φ y)
  | mul (x y : R) : Relation (scalar φ (x * y)) (scalar φ x * scalar φ y)
  | right {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) (i j : Fin n) :
      Relation ((A.map (scalar φ) * inverse φ A h) i j)
        ((1 : Mat (Polynomial φ) n n) i j)
  | left {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) (i j : Fin n) :
      Relation ((inverse φ A h * A.map (scalar φ)) i j) ((1 : Mat (Polynomial φ) n n) i j)

abbrev Localization := RingQuot (Relation φ)

def inclusion : R →+* Localization φ where
  toFun x := RingQuot.mkRingHom (Relation φ) (scalar φ x)
  map_zero' := (RingQuot.mkRingHom_rel (.zero : Relation φ _ _)).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel (.one : Relation φ _ _)).trans (map_one _)
  map_add' x y := (RingQuot.mkRingHom_rel (.add x y : Relation φ _ _)).trans (map_add _ _ _)
  map_mul' x y := (RingQuot.mkRingHom_rel (.mul x y : Relation φ _ _)).trans (map_mul _ _ _)

def inverseMatrix {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) :
    Mat (Localization φ) n n :=
  (inverse φ A h).map (RingQuot.mkRingHom (Relation φ))

theorem mul_inverseMatrix {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) :
    A.map (inclusion φ) * inverseMatrix φ A h = 1 := by
  let f := RingQuot.mkRingHom (Relation φ)
  have he : (A.map (scalar φ) * inverse φ A h).map f = (1 : Mat (Polynomial φ) n n).map f :=
    Matrix.ext fun i j => RingQuot.mkRingHom_rel (.right A h i j : Relation φ _ _)
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)] at he
  exact he

theorem inverseMatrix_mul {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) :
    inverseMatrix φ A h * A.map (inclusion φ) = 1 := by
  let f := RingQuot.mkRingHom (Relation φ)
  have he : (inverse φ A h * A.map (scalar φ)).map f = (1 : Mat (Polynomial φ) n n).map f :=
    Matrix.ext fun i j => RingQuot.mkRingHom_rel (.left A h i j : Relation φ _ _)
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)] at he
  exact he

theorem inverts (n : ℕ) (A : Mat R n n) (h : IsUnit (A.map φ)) :
    IsUnit (A.map (inclusion φ)) :=
  isUnit_iff_exists.mpr ⟨_, mul_inverseMatrix φ A h, inverseMatrix_mul φ A h⟩

end MatrixLocalization

end B0194
