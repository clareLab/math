module

public import B0194.Rank.MatrixLocalization

@[expose] public noncomputable section

namespace B0194.MatrixLocalization

variable {R S U : Type*} [Ring R] [Ring S] [Ring U] (φ : R →+* S)
  (ψ : R →+* U) (hψ : ∀ n (A : Mat R n n), IsUnit (A.map φ) → IsUnit (A.map ψ))

def evaluate : Generator φ → U
  | .scalar r => ψ r
  | .entry n A h i j => (hψ n A h).unit.inv i j

def evaluation : Polynomial φ →+* U :=
  (FreeAlgebra.lift ℤ (evaluate φ ψ hψ)).toRingHom

theorem evaluation_scalar (r : R) : evaluation φ ψ hψ (scalar φ r) = ψ r :=
  FreeAlgebra.lift_ι_apply _ _

theorem evaluation_inverse {n : ℕ} (A : Mat R n n) (h : IsUnit (A.map φ)) :
    (inverse φ A h).map (evaluation φ ψ hψ) = (hψ n A h).unit.inv :=
  Matrix.ext fun i j => FreeAlgebra.lift_ι_apply (evaluate φ ψ hψ) (.entry n A h i j)

theorem respects_relation : ∀ ⦃x y⦄, Relation φ x y →
    evaluation φ ψ hψ x = evaluation φ ψ hψ y := by
  intro x y he
  cases he with
  | zero => rw [evaluation_scalar, map_zero, map_zero]
  | one => rw [evaluation_scalar, map_one, map_one]
  | add => rw [map_add, evaluation_scalar, evaluation_scalar, evaluation_scalar, map_add]
  | mul => rw [map_mul, evaluation_scalar, evaluation_scalar, evaluation_scalar, map_mul]
  | @right n A h i j =>
    have he : (A.map (scalar φ) * inverse φ A h).map (evaluation φ ψ hψ) =
        (1 : Mat (Polynomial φ) n n).map (evaluation φ ψ hψ) := by
      rw [Matrix.map_mul, evaluation_inverse, Matrix.map_one _ (map_zero _) (map_one _),
        show (A.map (scalar φ)).map (evaluation φ ψ hψ) = A.map ψ from
          Matrix.ext fun _ _ => evaluation_scalar φ ψ hψ _]
      exact (hψ n A h).unit.val_inv
    exact congrArg (fun M => M i j) he
  | @left n A h i j =>
    have he : (inverse φ A h * A.map (scalar φ)).map (evaluation φ ψ hψ) =
        (1 : Mat (Polynomial φ) n n).map (evaluation φ ψ hψ) := by
      rw [Matrix.map_mul, evaluation_inverse, Matrix.map_one _ (map_zero _) (map_one _),
        show (A.map (scalar φ)).map (evaluation φ ψ hψ) = A.map ψ from
          Matrix.ext fun _ _ => evaluation_scalar φ ψ hψ _]
      exact (hψ n A h).unit.inv_val
    exact congrArg (fun M => M i j) he

def lift : Localization φ →+* U :=
  RingQuot.lift ⟨evaluation φ ψ hψ, respects_relation φ ψ hψ⟩

theorem lift_comp : (lift φ ψ hψ).comp (inclusion φ) = ψ := by
  refine RingHom.ext fun x => ?_
  change lift φ ψ hψ (RingQuot.mkRingHom (Relation φ) (scalar φ x)) = _
  rw [lift, RingQuot.lift_mkRingHom_apply, evaluation_scalar]

theorem hom_ext (f g : Localization φ →+* U) (he : f.comp (inclusion φ) = g.comp (inclusion φ)) :
    f = g := by
  apply RingQuot.ringQuot_ext
  apply RingHom.toIntAlgHom_injective
  apply FreeAlgebra.hom_ext
  funext t
  cases t with
  | scalar x => exact DFunLike.congr_fun he x
  | entry n A h i j =>
    let B := inverseMatrix φ A h
    let C := A.map (inclusion φ)
    have hl : B.map f * C.map f = 1 := by
      rw [← Matrix.map_mul, inverseMatrix_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hr : C.map g * B.map g = 1 := by
      rw [← Matrix.map_mul, mul_inverseMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
    have hc : C.map f = C.map g := Matrix.ext fun _ _ => DFunLike.congr_fun he _
    have hb : B.map f = B.map g := by
      rw [← Matrix.mul_one (B.map f), ← hr, ← Matrix.mul_assoc, ← hc, hl, Matrix.one_mul]
    exact congrArg (fun M => M i j) hb

include hψ in
theorem existsUnique_lift :
    ∃! f : Localization φ →+* U, f.comp (inclusion φ) = ψ :=
  ⟨lift φ ψ hψ, lift_comp φ ψ hψ, fun g hg =>
    hom_ext φ g _ (hg.trans (lift_comp φ ψ hψ).symm)⟩

end B0194.MatrixLocalization
