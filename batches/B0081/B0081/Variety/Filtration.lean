module

public import B0081.Variety.Affine

@[expose] public noncomputable section

namespace B0081

universe u

open AlgebraicGeometry CategoryTheory Polynomial

variable {k : Type u} [Field k]

theorem completionMap_eq_zero_iff (x : LocalizedGrothendieckRing k) :
    completionMap k x = 0 ↔ ∀ d, x ∈ dimensionFiltration k d := by
  constructor
  · intro h d
    have hd := congrArg (fun f : dimensionCompletion k ↦ f.1 d) h
    exact (QuotientAddGroup.eq_zero_iff x).mp hd
  · intro h
    refine Subtype.ext (funext fun d ↦ ?_)
    exact (QuotientAddGroup.eq_zero_iff x).mpr (h d)

variable (k) in
def zeroDimensionalClasses : AddSubgroup (GrothendieckRing k) :=
  AddSubgroup.closure
    {x | ∃ X : Variety k, topologicalKrullDim X.obj.left ≤ 0 ∧ x = varietyClass X}

theorem specClass_mem_zeroDimensionalClasses (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Module.Finite k A] : specClass k A ∈ zeroDimensionalClasses k :=
  AddSubgroup.subset_closure ⟨Variety.spec k A, topologicalKrullDim_spec_le_zero, rfl⟩

theorem eq_neg_sum_of_aeval_mul_eq_zero {R : Type*} [CommRing R] [Algebra ℤ R] {L t : R}
    (htL : t * L = 1) {Δ : ℤ[X]} (hΔ : Δ.Monic) {y : R} (hy : aeval L Δ * y = 0) :
    y = -∑ i ∈ Finset.range Δ.natDegree, (Δ.coeff i : R) * t ^ (Δ.natDegree - i) * y := by
  set m := Δ.natDegree
  have e : aeval L Δ = L ^ m + ∑ i ∈ Finset.range m, (Δ.coeff i : R) * L ^ i := by
    conv_lhs => rw [hΔ.as_sum]
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, map_intCast, eq_intCast, m]
  have hpow : ∀ i ≤ m, t ^ m * L ^ i = t ^ (m - i) := by
    intro i hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, Nat.add_sub_cancel_left, pow_add, mul_comm (t ^ i), mul_assoc, ← mul_pow, htL,
      one_pow, mul_one]
  have h1 : t ^ m * (L ^ m * y) = y := by
    rw [← mul_assoc, ← mul_pow, htL, one_pow, one_mul]
  have h2 : t ^ m * (∑ i ∈ Finset.range m, (Δ.coeff i : R) * L ^ i * y) =
      ∑ i ∈ Finset.range m, (Δ.coeff i : R) * t ^ (m - i) * y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hpow i (Finset.mem_range.mp hi).le]
    ring
  have h3 := congrArg (t ^ m * ·) hy
  simp only [e, add_mul, Finset.sum_mul, mul_add, h1, h2, mul_zero] at h3
  exact eq_neg_of_add_eq_zero_left h3

section Monic

variable (k) in
def unitPower (n : ℤ) : LocalizedGrothendieckRing k := ((lefschetzUnit k ^ n : _ˣ) : _)

theorem unitPower_add (a b : ℤ) : unitPower k a * unitPower k b = unitPower k (a + b) := by
  rw [unitPower, unitPower, unitPower, ← Units.val_mul, ← zpow_add]

theorem unitPower_zero : unitPower k 0 = 1 := by
  rw [unitPower, zpow_zero, Units.val_one]

theorem unitPower_pow (n : ℕ) : unitPower k (-1) ^ n = unitPower k (-n) := by
  rw [unitPower, unitPower, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_one_mul]

theorem unitPower_one : unitPower k 1 = algebraMap _ _ (lefschetzClass k) := by
  rw [unitPower, zpow_one]
  exact IsUnit.unit_spec _

variable (k) in
def weightedZeroDimensionalClasses : AddSubgroup (LocalizedGrothendieckRing k) :=
  AddSubgroup.closure {x | ∃ (X : Variety k) (a : ℤ), topologicalKrullDim X.obj.left ≤ 0 ∧
    a ≤ 0 ∧ x = algebraMap _ _ (varietyClass X) * unitPower k a}

theorem unitPower_mul_mem {z : LocalizedGrothendieckRing k}
    (hz : z ∈ weightedZeroDimensionalClasses k) :
    unitPower k (-1) * z ∈ weightedZeroDimensionalClasses k := by
  have : weightedZeroDimensionalClasses k ≤ (weightedZeroDimensionalClasses k).comap
      (AddMonoidHom.mulLeft (unitPower k (-1))) := by
    refine AddSubgroup.closure_le _ |>.mpr ?_
    rintro x ⟨X, a, hX, ha, rfl⟩
    refine AddSubgroup.subset_closure ⟨X, a - 1, hX, by omega, ?_⟩
    change unitPower k (-1) * (_ * unitPower k a) = _
    rw [mul_left_comm, unitPower_add]
    ring_nf
  exact this hz

theorem unitPower_pow_mul_mem (n : ℕ) {z : LocalizedGrothendieckRing k}
    (hz : z ∈ weightedZeroDimensionalClasses k) :
    unitPower k (-1) ^ n * z ∈ weightedZeroDimensionalClasses k := by
  induction n with
  | zero => rwa [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact unitPower_mul_mem ih

theorem algebraMap_mem_weightedZeroDimensionalClasses {v : GrothendieckRing k}
    (hv : v ∈ zeroDimensionalClasses k) :
    algebraMap _ (LocalizedGrothendieckRing k) v ∈ weightedZeroDimensionalClasses k := by
  have : zeroDimensionalClasses k ≤ (weightedZeroDimensionalClasses k).comap
      (algebraMap (GrothendieckRing k) (LocalizedGrothendieckRing k)).toAddMonoidHom := by
    refine AddSubgroup.closure_le _ |>.mpr ?_
    rintro x ⟨X, hX, rfl⟩
    refine AddSubgroup.subset_closure ⟨X, 0, hX, le_rfl, ?_⟩
    rw [unitPower_zero, mul_one]
    rfl
  exact this hv

theorem unitPower_pow_mul_mem_dimensionFiltration (N : ℕ) (d : ℤ) (hd : d ≤ N)
    {z : LocalizedGrothendieckRing k} (hz : z ∈ weightedZeroDimensionalClasses k) :
    unitPower k (-1) ^ N * z ∈ dimensionFiltration k d := by
  have : weightedZeroDimensionalClasses k ≤ (dimensionFiltration k d).comap
      (AddMonoidHom.mulLeft (unitPower k (-1) ^ N)) := by
    refine AddSubgroup.closure_le _ |>.mpr ?_
    rintro x ⟨X, a, hX, ha, rfl⟩
    refine AddSubgroup.subset_closure ⟨X, N - a, 0, by exact_mod_cast hX, by omega, ?_⟩
    change unitPower k (-1) ^ N * (_ * unitPower k a) = _
    rw [unitPower_pow, mul_left_comm, unitPower_add, unitPower, neg_sub]
    ring_nf
  exact this hz

theorem mem_dimensionFiltration_of_monic {v : GrothendieckRing k}
    (hv : v ∈ zeroDimensionalClasses k) {Δ : ℤ[X]} (hΔ : Δ.Monic)
    (h : aeval (lefschetzClass k) Δ * v = 0) (d : ℤ) :
    algebraMap _ (LocalizedGrothendieckRing k) v ∈ dimensionFiltration k d := by
  set y := algebraMap _ (LocalizedGrothendieckRing k) v
  set t := unitPower k (-1)
  have htL : t * algebraMap _ _ (lefschetzClass k) = 1 := by
    rw [← unitPower_one, unitPower_add, neg_add_cancel, unitPower_zero]
  have hy : aeval (algebraMap _ (LocalizedGrothendieckRing k) (lefschetzClass k)) Δ * y = 0 := by
    rw [aeval_algebraMap_apply, ← map_mul, h, map_zero]
  have key := eq_neg_sum_of_aeval_mul_eq_zero htL hΔ hy
  have hW : ∀ N : ℕ, ∃ z ∈ weightedZeroDimensionalClasses k, y = t ^ N * z := by
    intro N
    induction N with
    | zero =>
      exact ⟨y, algebraMap_mem_weightedZeroDimensionalClasses hv, by rw [pow_zero, one_mul]⟩
    | succ N ih =>
      obtain ⟨z, hz, hzy⟩ := ih
      refine ⟨-∑ i ∈ Finset.range Δ.natDegree, Δ.coeff i • (t ^ (Δ.natDegree - i - 1) * z),
        neg_mem (AddSubgroup.sum_mem _ fun i _ ↦
          AddSubgroup.zsmul_mem _ (unitPower_pow_mul_mem _ hz) _), ?_⟩
      conv_lhs => rw [key]
      rw [mul_neg, Finset.mul_sum, neg_inj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨j, hj⟩ : ∃ j, Δ.natDegree - i = j + 1 :=
        ⟨Δ.natDegree - i - 1, by have := Finset.mem_range.mp hi; omega⟩
      rw [hj, Nat.add_sub_cancel, hzy, zsmul_eq_mul]
      ring
  obtain ⟨z, hz, hzy⟩ := hW d.toNat
  rw [hzy]
  exact unitPower_pow_mul_mem_dimensionFiltration _ _ (Int.self_le_toNat d) hz

end Monic

end B0081
