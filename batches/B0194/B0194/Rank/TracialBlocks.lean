module

public import B0194.Rank.TracialDimension

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

def select (X : TracialRepresentation F) (e : Fin m → Fin n) : X.Space n →L[ℂ] X.Space m where
  toFun x := WithLp.toLp 2 fun i => x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp _ _).comp (continuous_pi fun i =>
    PiLp.continuous_apply _ _ (e i))

theorem select_equivariant (e : Fin m → Fin n) : Equivariant (X.select e) :=
  fun _ _ _ => rfl

def join (x : X.Space m) (y : X.Space s) : X.Space (m + s) :=
  WithLp.toLp 2 (Fin.addCases (m := m) (n := s) x.ofLp y.ofLp)

theorem join_left (x : X.Space m) (y : X.Space s) (i : Fin m) :
    join x y (Fin.castAdd s i) = x i := by simp [join]

theorem join_right (x : X.Space m) (y : X.Space s) (i : Fin s) :
    join x y (Fin.natAdd m i) = y i := by simp [join]

theorem join_select (x : X.Space (m + s)) :
    join (X.select (Fin.castAdd s) x) (X.select (Fin.natAdd m) x) = x := by
  apply PiLp.ext
  intro i
  induction i using Fin.addCases with
  | left i => rw [join_left]; rfl
  | right i => rw [join_right]; rfl

theorem join_zero_left (x : X.Space s) :
    ((X.select (Fin.natAdd m))†) x = join 0 x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp only [join_left, join_right, PiLp.zero_apply, inner_zero_left, Finset.sum_const_zero,
    zero_add]
  rfl

theorem join_zero_right (x : X.Space m) :
    ((X.select (Fin.castAdd s))†) x = join x 0 := by
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp only [join_left, join_right, PiLp.zero_apply, inner_zero_left, Finset.sum_const_zero,
    add_zero]
  rfl

theorem join_add (x : X.Space m) (y : X.Space s) : join x 0 + join 0 y = join x y := by
  apply PiLp.ext
  intro i
  induction i using Fin.addCases with
  | left i => simp [join_left]
  | right i => simp [join_right]

theorem operator_join (A : Mat (MonoidAlgebra ℂ F) m n) (C : Mat (MonoidAlgebra ℂ F) m t)
    (B : Mat (MonoidAlgebra ℂ F) s t) (x : X.Space n) (y : X.Space t) :
    X.operator (upperTriangular A C B) (join x y) =
      join (X.operator A x + X.operator C y) (X.operator B y) := by
  apply PiLp.ext
  intro i
  rw [operator_apply, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left i =>
    simp only [upperTriangular_apply_castAdd_castAdd, upperTriangular_apply_castAdd_natAdd,
      join_left, join_right, PiLp.add_apply, operator_apply]
  | right i =>
    simp only [upperTriangular_apply_natAdd_castAdd, upperTriangular_apply_natAdd_natAdd,
      join_left, join_right, map_zero, zero_apply, Finset.sum_const_zero, zero_add,
      operator_apply]

def leftBlock (s : ℕ) (T : X.Space n →L[ℂ] X.Space m) : X.Space n →L[ℂ] X.Space (m + s) :=
  (X.select (Fin.castAdd s))† ∘L T

def rightBlock (m : ℕ) (T : X.Space t →L[ℂ] X.Space s) : X.Space t →L[ℂ] X.Space (m + s) :=
  (X.select (Fin.natAdd m))† ∘L T

theorem dim_leftBlock (s : ℕ) {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T) :
    dim (leftBlock s T).range = dim T.range := by
  refine ((select_equivariant _).adjoint.comp h).dim_range_eq h ?_
  ext x
  change ((X.select (Fin.castAdd s))†) (T x) = 0 ↔ T x = 0
  rw [join_zero_right]
  exact ⟨fun he => PiLp.ext fun i => (join_left _ _ i).symm.trans
    (congrArg (fun z : X.Space (m + s) => z (Fin.castAdd s i)) he),
    fun he => by rw [← join_zero_right, he, map_zero]⟩

theorem dim_rightBlock (m : ℕ) {T : X.Space t →L[ℂ] X.Space s} (h : Equivariant T) :
    dim (rightBlock m T).range = dim T.range := by
  refine ((select_equivariant _).adjoint.comp h).dim_range_eq h ?_
  ext x
  change ((X.select (Fin.natAdd m))†) (T x) = 0 ↔ T x = 0
  rw [join_zero_left]
  exact ⟨fun he => PiLp.ext fun i => (join_right _ _ i).symm.trans
    (congrArg (fun z : X.Space (m + s) => z (Fin.natAdd m i)) he),
    fun he => by rw [← join_zero_left, he, map_zero]⟩

end B0194.TracialRepresentation
