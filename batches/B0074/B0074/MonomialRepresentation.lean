module

public import B0074.Shift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0074

variable {D : Type*} {m : ℕ} {K : Type*} [CommRing K]

section

variable [NeZero m]

theorem apply_of_commute_shift {π : Equiv.Perm (D × ZMod m)} (hπ : Commute π (shift D m))
    (q : D) (j : ZMod m) : π (q, j) = ((π (q, 0)).1, (π (q, 0)).2 + j) := by
  have hj : ((q, j) : D × ZMod m) = (shift D m ^ j.val) (q, 0) := by
    rw [shift_pow, shiftHom_apply, toAdd_ofAdd, ZMod.natCast_zmod_val, zero_add]
  rw [hj, ← Equiv.Perm.mul_apply, (hπ.pow_right j.val).eq, Equiv.Perm.mul_apply, shift_pow,
    shiftHom_apply, toAdd_ofAdd, ZMod.natCast_zmod_val]

end

section

variable [DecidableEq D]

def monomialMatrix (ζ : K) (π : Equiv.Perm (D × ZMod m)) : Matrix D D K :=
  Matrix.of fun q' q => if (π (q, 0)).1 = q' then ζ ^ (π (q, 0)).2.val else 0

theorem monomialMatrix_one (ζ : K) :
    monomialMatrix ζ (1 : Equiv.Perm (D × ZMod m)) = 1 := by
  ext q' q
  simp [monomialMatrix, Matrix.one_apply, eq_comm]

theorem monomialMatrix_shiftHom (ζ : K) (a : Multiplicative (ZMod m)) :
    monomialMatrix ζ (shiftHom D m a) = ζ ^ a.toAdd.val • (1 : Matrix D D K) := by
  ext q' q
  simp [monomialMatrix, shiftHom_apply, Matrix.one_apply, eq_comm]

variable [Fintype D] [NeZero m]

theorem monomialMatrix_mul {ζ : K} (hζ : ζ ^ m = 1) {π π' : Equiv.Perm (D × ZMod m)}
    (hπ : Commute π (shift D m)) :
    monomialMatrix ζ (π * π') = monomialMatrix ζ π * monomialMatrix ζ π' := by
  ext q'' q
  rw [Matrix.mul_apply, Finset.sum_eq_single (π' (q, 0)).1]
  · have h : π (π' (q, 0)) =
        ((π ((π' (q, 0)).1, 0)).1, (π ((π' (q, 0)).1, 0)).2 + (π' (q, 0)).2) :=
      apply_of_commute_shift hπ _ _
    simp only [monomialMatrix, Matrix.of_apply, Equiv.Perm.mul_apply, h, ↓reduceIte]
    split_ifs
    · rw [pow_val_add hζ]
    · rw [zero_mul]
  · intro x _ hx
    have hx' : ¬ (π' (q, 0)).1 = x := fun h => hx h.symm
    simp only [monomialMatrix, Matrix.of_apply, hx', ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

def monomialHom {ζ : K} (hζ : ζ ^ m = 1) :
    Subgroup.centralizer {shift D m} →* Matrix D D K where
  toFun π := monomialMatrix ζ (π : Equiv.Perm (D × ZMod m))
  map_one' := monomialMatrix_one ζ
  map_mul' π π' := monomialMatrix_mul (π' := (π' : Equiv.Perm (D × ZMod m))) hζ
    (Subgroup.mem_centralizer_singleton_iff.1 π.2)

theorem monomialHom_apply {ζ : K} (hζ : ζ ^ m = 1) (π : Subgroup.centralizer {shift D m}) :
    monomialHom hζ π = monomialMatrix ζ (π : Equiv.Perm (D × ZMod m)) :=
  rfl

end

section

variable [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (hs : star ζ * ζ = 1)
include hζ hs

theorem star_pow_val (j : ZMod m) : star (ζ ^ j.val) = ζ ^ (-j).val := by
  have h1 : ζ ^ j.val * ζ ^ (-j).val = 1 := by
    rw [← pow_val_add hζ, add_neg_cancel, ZMod.val_zero, pow_zero]
  have h2 : star (ζ ^ j.val) * ζ ^ j.val = 1 := by
    rw [star_pow, ← mul_pow, hs, one_pow]
  calc star (ζ ^ j.val) = star (ζ ^ j.val) * (ζ ^ j.val * ζ ^ (-j).val) := by
        rw [h1, mul_one]
    _ = ζ ^ (-j).val := by rw [← mul_assoc, h2, one_mul]

variable [DecidableEq D]

theorem star_monomialMatrix {π : Equiv.Perm (D × ZMod m)} (hπ : Commute π (shift D m)) :
    star (monomialMatrix ζ π) = monomialMatrix ζ π⁻¹ := by
  ext i j
  rw [Matrix.star_apply]
  simp only [monomialMatrix, Matrix.of_apply]
  by_cases h : (π (i, 0)).1 = j
  · have h2 : π⁻¹ (j, 0) = (i, -(π (i, 0)).2) := by
      rw [Equiv.Perm.inv_eq_iff_eq, apply_of_commute_shift hπ, add_neg_cancel, h]
    rw [ite_eq_left h, h2, ite_eq_left rfl, star_pow_val hζ hs]
  · rw [ite_eq_right h, star_zero, ite_eq_right]
    intro h3
    apply h
    have h4 : π (π⁻¹ (j, 0)) = (j, 0) := (Equiv.Perm.inv_eq_iff_eq.1 rfl).symm
    rw [← Prod.mk.eta (p := π⁻¹ (j, 0)), h3, apply_of_commute_shift hπ] at h4
    exact (Prod.mk.inj h4).1

variable [Fintype D]

theorem monomialMatrix_mem_unitaryGroup {π : Equiv.Perm (D × ZMod m)}
    (hπ : Commute π (shift D m)) : monomialMatrix ζ π ∈ Matrix.unitaryGroup D ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_monomialMatrix hζ hs hπ,
    ← monomialMatrix_mul hζ hπ.inv_left, inv_mul_cancel, monomialMatrix_one]

def unitaryHom : Subgroup.centralizer {shift D m} →* Matrix.unitaryGroup D ℂ :=
  (monomialHom hζ).codRestrict (Matrix.unitaryGroup D ℂ) fun π => by
    rw [monomialHom_apply]
    exact monomialMatrix_mem_unitaryGroup hζ hs (Subgroup.mem_centralizer_singleton_iff.1 π.2)

theorem coe_unitaryHom (π : Subgroup.centralizer {shift D m}) :
    ((unitaryHom hζ hs π : Matrix.unitaryGroup D ℂ) : Matrix D D ℂ) =
      monomialMatrix ζ (π : Equiv.Perm (D × ZMod m)) :=
  rfl

end

theorem exp_pow_eq_one (hm : m ≠ 0) : Complex.exp (2 * Real.pi * Complex.I / m) ^ m = 1 :=
  (Complex.isPrimitiveRoot_exp m hm).pow_eq_one

theorem star_exp_mul_exp (hm : m ≠ 0) :
    star (Complex.exp (2 * Real.pi * Complex.I / m)) * Complex.exp (2 * Real.pi * Complex.I / m) =
      1 := by
  have h1 := Complex.norm_eq_one_of_pow_eq_one (exp_pow_eq_one hm) hm
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
  simp

theorem exp_pow_val [NeZero m] (hm : m ≠ 0) (z : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / m) ^ (z : ZMod m).val =
      Complex.exp (2 * Real.pi * Complex.I * z / m) := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub z ((z : ZMod m).val : ℤ) m).1 (by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have hw' : (((z : ZMod m).val : ℕ) : ℂ) = (z : ℂ) + (m : ℂ) * w := by
    have := congrArg (Int.cast : ℤ → ℂ) hw
    push_cast at this
    linear_combination this
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [hw']
  field_simp

end B0074
