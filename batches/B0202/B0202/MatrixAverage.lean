module

public import B0202.LazyAverage
public import B0191.Hyperlinear.CutEnergy

@[expose] public section

namespace B0202

noncomputable section

open B0191
open scoped InnerProductSpace ComplexOrder

variable {d : ℕ}

def matrixVectorMap : ComplexMatrix d →ₗ[ℂ] MatrixSpace d :=
  ((Real.sqrt d : ℂ)⁻¹) • (entryEquiv d).toLinearMap

theorem matrixVectorMap_apply (X : ComplexMatrix d) : matrixVectorMap X = matrixVector X := rfl

theorem matrixVector_injective :
    Function.Injective (matrixVector : ComplexMatrix d → MatrixSpace d) := by
  intro X Y h
  ext i j
  have hd : (Real.sqrt d : ℂ) ≠ 0 := by
    have h0 : (0 : ℝ) < d := by exact_mod_cast i.pos
    exact_mod_cast (Real.sqrt_pos.mpr h0).ne'
  have h2 := congrArg (fun v : MatrixSpace d => v (i, j)) h
  simp only [matrixVector, entries, PiLp.smul_apply, smul_eq_mul] at h2
  exact mul_left_cancel₀ (inv_ne_zero hd) h2

theorem unitary_inv_mul (U : UnitaryMatrix d) : (U⁻¹).val * U.val = 1 := U.property.1

theorem unitary_mul_inv (U : UnitaryMatrix d) : U.val * (U⁻¹).val = 1 := U.property.2

theorem conjugationAction_entries (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    conjugationAction U (entries X) = entries (U.val * X * (U⁻¹).val) := rfl

theorem conj_inv_conj (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    (U⁻¹).val * (U.val * X * (U⁻¹).val) * U.val = X := by
  calc _ = ((U⁻¹).val * U.val) * X * ((U⁻¹).val * U.val) := by simp only [mul_assoc]
    _ = X := by rw [unitary_inv_mul, one_mul, mul_one]

theorem conj_conj_inv (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    U.val * ((U⁻¹).val * X * U.val) * (U⁻¹).val = X := by
  calc _ = (U.val * (U⁻¹).val) * X * (U.val * (U⁻¹).val) := by simp only [mul_assoc]
    _ = X := by rw [unitary_mul_inv, one_mul, mul_one]

def conjugationEquiv (U : UnitaryMatrix d) : MatrixSpace d ≃ₗᵢ[ℂ] MatrixSpace d :=
  { conjugationAction U with
    invFun := conjugationAction U⁻¹
    left_inv := fun x => by
      change conjugationAction U⁻¹ (conjugationAction U (entries ((entryEquiv d).symm x))) =
        entries ((entryEquiv d).symm x)
      rw [conjugationAction_entries, conjugationAction_entries, inv_inv, conj_inv_conj]
    right_inv := fun x => by
      change conjugationAction U (conjugationAction U⁻¹ (entries ((entryEquiv d).symm x))) =
        entries ((entryEquiv d).symm x)
      rw [conjugationAction_entries, conjugationAction_entries, inv_inv, conj_conj_inv] }

theorem conjugationEquiv_apply (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    conjugationEquiv U (matrixVector X) = matrixVector (U.val * X * (U⁻¹).val) :=
  conjugationAction_apply U X

theorem conjugationEquiv_symm_apply (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    (conjugationEquiv U).symm (matrixVector X) = matrixVector ((U⁻¹).val * X * U.val) := by
  have h := conjugationAction_apply U⁻¹ X
  rw [inv_inv] at h
  exact h

def conjugationMap (U : UnitaryMatrix d) : Module.End ℂ (ComplexMatrix d) where
  toFun X := U.val * X * (U⁻¹).val
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem conjugationMap_apply (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    conjugationMap U X = U.val * X * (U⁻¹).val := rfl

theorem conjugationMap_posSemidef (U : UnitaryMatrix d) {X : ComplexMatrix d}
    (hX : X.PosSemidef) : (conjugationMap U X).PosSemidef :=
  hX.mul_mul_conjTranspose_same U.val

variable {ι : Type*} [Fintype ι] (u : ι → UnitaryMatrix d)

def matrixLazyAverage : Module.End ℂ (ComplexMatrix d) :=
  ((2⁻¹ : ℝ) : ℂ) • LinearMap.id + (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ j, (conjugationMap (u j) + conjugationMap (u j)⁻¹)

theorem matrixLazyAverage_apply (X : ComplexMatrix d) :
    matrixLazyAverage u X = ((2⁻¹ : ℝ) : ℂ) • X + (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ j, (conjugationMap (u j) X + conjugationMap (u j)⁻¹ X) := by
  simp only [matrixLazyAverage, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply]

theorem matrixVector_matrixLazyAverage (X : ComplexMatrix d) :
    matrixVector (matrixLazyAverage u X) =
      lazyAverage (fun j => conjugationEquiv (u j)) (matrixVector X) := by
  rw [lazyAverage_apply, ← matrixVectorMap_apply, matrixLazyAverage_apply, map_add, map_smul,
    map_smul, map_sum]
  simp only [map_add, matrixVectorMap_apply, conjugationMap_apply, conjugationEquiv_apply,
    conjugationEquiv_symm_apply, inv_inv]

theorem matrixVector_matrixLazyAverage_pow (k : ℕ) (X : ComplexMatrix d) :
    matrixVector ((matrixLazyAverage u ^ k) X) =
      (lazyAverage (fun j => conjugationEquiv (u j)) ^ k) (matrixVector X) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, matrixVector_matrixLazyAverage,
      ← mul_apply_eq_comp, ← pow_succ]

theorem commutatorEnergy_eq_lazyEnergy (X : ComplexMatrix d) :
    Spectral.commutatorEnergy (fun j => (u j).val) X =
      lazyEnergy (fun j => conjugationEquiv (u j)) (matrixVector X) := by
  have h (j : ι) : ‖conjugationEquiv (u j) (matrixVector X) - matrixVector X‖ ^ 2 =
      Spectral.hilbertSchmidtSq ((u j).val * X - X * (u j).val) / d := by
    have e : (u j).val * X * ((u j)⁻¹).val - X =
        ((u j).val * X - X * (u j).val) * ((u j)⁻¹).val := by
      rw [sub_mul, mul_assoc X, unitary_mul_inv, mul_one]
    rw [conjugationEquiv_apply, ← matrixVector_sub, e, matrixVector_mul_right_norm,
      matrixVector_sq_eq]
  unfold Spectral.commutatorEnergy lazyEnergy
  simp only [h, Fintype.card_fin]
  rw [← Finset.sum_div]
  ring

theorem matrixVector_one_fixed (U : UnitaryMatrix d) :
    conjugationEquiv U (matrixVector (1 : ComplexMatrix d)) = matrixVector 1 := by
  rw [conjugationEquiv_apply, mul_one, unitary_mul_inv]

theorem matrixLazyAverage_pow_one [Nonempty ι] (k : ℕ) :
    (matrixLazyAverage u ^ k) 1 = 1 := by
  apply matrixVector_injective
  rw [matrixVector_matrixLazyAverage_pow, pow_apply_eq_iterate]
  exact Function.iterate_fixed (lazyAverage_fixed _ fun j => matrixVector_one_fixed (u j)) k

theorem matrixVector_inner_one (X : ComplexMatrix d) :
    ⟪matrixVector (1 : ComplexMatrix d), matrixVector X⟫_ℂ = X.trace / d := by
  rw [matrixVector_inner, star_one, one_mul]

theorem trace_matrixLazyAverage_pow [Nonempty ι] (hd : 0 < d) (k : ℕ) (X : ComplexMatrix d) :
    ((matrixLazyAverage u ^ k) X).trace = X.trace := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := matrixVector_inner_one ((matrixLazyAverage u ^ k) X)
  rw [matrixVector_matrixLazyAverage_pow, inner_pow_apply _ (inner_lazyAverage _),
    ← matrixVector_matrixLazyAverage_pow, matrixLazyAverage_pow_one, matrixVector_inner_one]
    at h
  exact ((div_left_inj₀ hd').mp h).symm

theorem matrixLazyAverage_posSemidef {X : ComplexMatrix d} (hX : X.PosSemidef) :
    (matrixLazyAverage u X).PosSemidef := by
  rw [matrixLazyAverage_apply]
  have h2 : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.zero_le_real]; norm_num
  have h4 : (0 : ℂ) ≤ (((4 * Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  exact (hX.smul h2).add ((Matrix.posSemidef_sum _ fun j _ =>
    (conjugationMap_posSemidef (u j) hX).add (conjugationMap_posSemidef (u j)⁻¹ hX)).smul h4)

theorem matrixLazyAverage_pow_posSemidef (k : ℕ) {X : ComplexMatrix d} (hX : X.PosSemidef) :
    ((matrixLazyAverage u ^ k) X).PosSemidef := by
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact matrixLazyAverage_posSemidef u ih

theorem posSemidef_of_projection {p : ComplexMatrix d} (hp : star p = p) (hp' : p * p = p) :
    p.PosSemidef := by
  have hh : (star p * p).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self p
  rwa [hp, hp'] at hh

theorem matrixLazyAverage_pow_projection [Nonempty ι] (hd : 0 < d) (k : ℕ)
    {p : ComplexMatrix d} (hp : star p = p) (hp' : p * p = p) :
    ((matrixLazyAverage u ^ k) p).PosSemidef ∧ (1 - (matrixLazyAverage u ^ k) p).PosSemidef ∧
      ((matrixLazyAverage u ^ k) p).trace = p.trace := by
  refine ⟨matrixLazyAverage_pow_posSemidef u k (posSemidef_of_projection hp hp'), ?_,
    trace_matrixLazyAverage_pow u hd k p⟩
  rw [← matrixLazyAverage_pow_one u k, ← map_sub]
  exact matrixLazyAverage_pow_posSemidef u k (posSemidef_of_projection
    (by rw [star_sub, star_one, hp])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hp', sub_self, sub_zero]))

theorem commutatorEnergy_pow_le [Nonempty ι] (k : ℕ) (X : ComplexMatrix d) :
    (2 * k + 1) * Spectral.commutatorEnergy (fun j => (u j).val) ((matrixLazyAverage u ^ k) X) ≤
      ‖matrixVector X‖ ^ 2 := by
  rw [commutatorEnergy_eq_lazyEnergy, matrixVector_matrixLazyAverage_pow,
    ← re_inner_sub_lazyAverage]
  exact mul_re_inner_sub_pow_le _ (inner_lazyAverage _) (re_inner_lazyAverage_nonneg _) _ k

end

end B0202
