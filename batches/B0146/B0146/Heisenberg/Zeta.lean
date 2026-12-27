module

public import B0146.Heisenberg.Group
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace B0146

def zeta {X : Type*} [Fintype X] (f g : X → ZMod 2) : ZMod 2 :=
  ∏ c, (1 + f c * (1 + g c))

theorem sum_zeta_mul_zeta_single (s t : ZMod 2) :
    ∑ a : ZMod 2, (1 + s * (1 + a)) * (1 + a * (1 + t)) = if s = t then 1 else 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  revert s t
  decide

theorem sum_zeta_mul_zeta {X : Type*} [Fintype X] [DecidableEq X] (f g : X → ZMod 2) :
    ∑ h, zeta f h * zeta h g = if f = g then 1 else 0 := by
  calc ∑ h, zeta f h * zeta h g
      = ∑ h ∈ Fintype.piFinset fun _ : X => (Finset.univ : Finset (ZMod 2)),
          ∏ c, (1 + f c * (1 + h c)) * (1 + h c * (1 + g c)) := by
        rw [Fintype.piFinset_univ]
        simp only [zeta, Finset.prod_mul_distrib]
    _ = ∏ c, ∑ a : ZMod 2, (1 + f c * (1 + a)) * (1 + a * (1 + g c)) :=
        (Finset.prod_univ_sum _ (fun c a => (1 + f c * (1 + a)) * (1 + a * (1 + g c)))).symm
    _ = ∏ c, if f c = g c then (1 : ZMod 2) else 0 := by
        simp only [sum_zeta_mul_zeta_single]
    _ = if f = g then 1 else 0 := by
        rw [Fintype.prod_boole]
        simp only [funext_iff]

namespace TensorHeisenbergGroup

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def zetaMatrix :
    Matrix (TensorHeisenbergGroup I J) (TensorHeisenbergGroup I J) (ZMod 2) :=
  Matrix.of fun a b => zeta a.coordinates b.coordinates

theorem zetaMatrix_mul_self :
    (zetaMatrix : Matrix (TensorHeisenbergGroup I J) _ (ZMod 2)) * zetaMatrix = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [zetaMatrix, Matrix.of_apply]
  refine (Fintype.sum_equiv coordinateEquiv _
    (fun f => zeta a.coordinates f * zeta f b.coordinates) (fun _ => rfl)).trans ?_
  rw [sum_zeta_mul_zeta]
  exact if_congr coordinates_injective.eq_iff rfl rfl

theorem prod_single_factor {X : Type*} [Fintype X] [DecidableEq X] (i : X) (v : X → ZMod 2) :
    ∏ i', (1 + (Pi.single i 1 : X → ZMod 2) i' * (1 + v i')) = v i := by
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
    linear_combination two_eq_zero_zmod_two
  · intro i' _ hi'
    rw [Pi.single_eq_of_ne hi', zero_mul, add_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem prod_single_single_factor (i : I) (j : J) (w : I → J → ZMod 2) :
    ∏ p : I × J, (1 + (Pi.single i (Pi.single j 1 : J → ZMod 2) : I → J → ZMod 2) p.1 p.2 *
      (1 + w p.1 p.2)) =
      w i j := by
  rw [Finset.prod_eq_single (i, j)]
  · rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
    linear_combination two_eq_zero_zmod_two
  · rintro ⟨i', j'⟩ _ hp
    by_cases hi : i' = i
    · subst hi
      have hj : j' ≠ j := fun hj => hp (by rw [hj])
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hj, zero_mul, add_zero]
    · rw [Pi.single_eq_of_ne hi, Pi.zero_apply, zero_mul, add_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq I] [DecidableEq J] in
theorem zeta_one (b : TensorHeisenbergGroup I J) :
    zeta (1 : TensorHeisenbergGroup I J).coordinates b.coordinates = 1 := by
  simp [zeta, coordinates, Fintype.prod_sum_type]

omit [DecidableEq J] in
theorem zeta_singleX (i : I) (b : TensorHeisenbergGroup I J) :
    zeta (singleX i : TensorHeisenbergGroup I J).coordinates b.coordinates = b.x i := by
  simp only [zeta, coordinates, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, singleX,
    Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, mul_one, prod_single_factor]

omit [DecidableEq I] in
theorem zeta_singleY (j : J) (b : TensorHeisenbergGroup I J) :
    zeta (singleY j : TensorHeisenbergGroup I J).coordinates b.coordinates = b.y j := by
  simp only [zeta, coordinates, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, singleY,
    Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, mul_one, one_mul,
    prod_single_factor]

theorem zeta_singleZ (i : I) (j : J) (b : TensorHeisenbergGroup I J) :
    zeta (singleZ i j : TensorHeisenbergGroup I J).coordinates b.coordinates = b.z i j := by
  simp only [zeta, coordinates, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, singleZ,
    Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, one_mul,
    prod_single_single_factor]

theorem zeta_singleXY (i : I) (j : J) (b : TensorHeisenbergGroup I J) :
    zeta (singleXY i j : TensorHeisenbergGroup I J).coordinates b.coordinates = b.x i * b.y j := by
  simp only [zeta, coordinates, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, singleXY,
    zero_mul, add_zero, Finset.prod_const_one, mul_one, prod_single_factor]

end TensorHeisenbergGroup

end B0146
