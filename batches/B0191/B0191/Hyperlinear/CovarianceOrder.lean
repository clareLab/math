module

public import B0191.Hyperlinear.ProductIntertwining

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem resolvent_covariance_le {D : ComplexMatrix m} (hd : D.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    let R := resolvent (c • D)
    (D - R * D * star R).PosSemidef := by
  let R := resolvent (c • D)
  have hr : star R = R := (resolvent_posDef (hd.smul hc)).isHermitian
  have he : star (1 - R) = 1 - R := by rw [star_sub, star_one, hr]
  have h₁ : ((1 - R) * D * (1 - R)).PosSemidef := by
    have hh := hd.mul_mul_conjTranspose_same (1 - R)
    rwa [← Matrix.star_eq_conjTranspose, he] at hh
  have h₂ : ((1 - R) * D * R).PosSemidef := by
    have hh := (Matrix.posSemidef_conjTranspose_mul_self (D * R)).smul hc
    rw [← Matrix.star_eq_conjTranspose, star_mul, hr, show star D = D from hd.isHermitian,
      ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm,
      resolvent_mul_self (hd.smul hc)] at hh
    exact hh
  have h₃ : R * D * (1 - R) = (1 - R) * D * R := by
    have hh : star ((1 - R) * D * R) = (1 - R) * D * R := h₂.isHermitian
    rwa [star_mul, star_mul, he, hr, show star D = D from hd.isHermitian, ← mul_assoc] at hh
  change (D - R * D * star R).PosSemidef
  have hh : D - R * D * star R =
      (1 - R) * D * (1 - R) + (1 - R) * D * R + R * D * (1 - R) := by
    simp only [hr, sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hh, h₃]
  exact (h₁.add h₂).add h₂

theorem familyVector_mono {X : ι → ComplexMatrix d} {Y : κ → ComplexMatrix d}
    (h : (familyCovariance X - familyCovariance Y).PosSemidef)
    (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) :
    ‖familyVector (fun j => f (Y j))‖ ≤ ‖familyVector (fun i => f (X i))‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← covarianceMass_eq, ← covarianceMass_eq]
  have ht := (Complex.nonneg_iff.mp
    (h.mul_mul_conjTranspose_same (operatorMatrix f)).trace_nonneg).1
  rw [← Matrix.star_eq_conjTranspose, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re,
    sub_nonneg] at ht
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

theorem MaximizingFamily.image_contractive {G : Type} [Group G] {U : UnitaryModel G}
    {H : Subgroup G} (M : MaximizingFamily U H) (n : ℕ) :
    IsContractiveFamily (M.image n) := by
  have h : (familyCovariance (M.X n) - familyCovariance (M.image n)).PosSemidef := by
    rw [image, familyCovariance_applyToFamily]
    exact resolvent_covariance_le (familyCovariance_posSemidef _) (M.positive n).le
  exact ⟨fun A => (familyVector_mono h (LinearMap.mulLeft ℂ A)).trans ((M.contractive n).1 A),
    fun A => (familyVector_mono h (LinearMap.mulRight ℂ A)).trans ((M.contractive n).2 A)⟩

end

end B0191
