module

public import B0191.Hyperlinear.CovarianceOperators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {G : Type}

def covarianceBounds (S : Finset G) (U : G → UnitaryMatrix d) (ε : ℝ)
    (D : ComplexMatrix (d * d)) : Prop :=
  D.PosSemidef ∧
  (∀ A : ComplexMatrix d, covarianceMass d D (LinearMap.mulLeft ℂ A) ≤
    ‖matrixVector A‖ ^ 2) ∧
  (∀ A : ComplexMatrix d, covarianceMass d D (LinearMap.mulRight ℂ A) ≤
    ‖matrixVector A‖ ^ 2) ∧
  ∀ g ∈ S, covarianceMass d D
    (LinearMap.mulLeft ℂ (U g).val - LinearMap.mulRight ℂ (U g).val) ≤ ε ^ 2

theorem covarianceBounds_iff (S : Finset G) (U : G → UnitaryMatrix d)
    {ε : ℝ} (hε : 0 ≤ ε) (X : ι → ComplexMatrix d) :
    covarianceBounds S U ε (familyCovariance X) ↔
      IsContractiveFamily X ∧ ∀ g ∈ S, familyDisplacement X (U g) ≤ ε := by
  simp only [covarianceBounds, familyCovariance_posSemidef, true_and, covarianceMass_eq,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_le_sq₀ (norm_nonneg _) hε,
    familyDisplacement_eq, IsContractiveFamily, and_assoc]

theorem exists_family_of_covarianceBounds {S : Finset G} {U : G → UnitaryMatrix d}
    {ε : ℝ} (hε : 0 ≤ ε) {D : ComplexMatrix (d * d)} (h : covarianceBounds S U ε D) :
    ∃ X : Fin (d * d) → ComplexMatrix d, familyCovariance X = D ∧
      IsContractiveFamily X ∧ ∀ g ∈ S, familyDisplacement X (U g) ≤ ε := by
  obtain ⟨X, rfl⟩ := exists_columnFamily h.1
  exact ⟨X, rfl, (covarianceBounds_iff S U hε X).mp h⟩

theorem convex_covarianceBounds (S : Finset G) (U : G → UnitaryMatrix d) (ε : ℝ) :
    Convex ℝ {D | covarianceBounds S U ε D} := by
  intro A ha B hb s t hs ht he
  have hh (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) (b : ℝ)
      (h₁ : covarianceMass d A f ≤ b) (h₂ : covarianceMass d B f ≤ b) :
      covarianceMass d (s • A + t • B) f ≤ b := by
    rw [covarianceMass_linear]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hs)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans ?_
    rw [← add_mul, he, one_mul]
  change covarianceBounds S U ε A at ha
  change covarianceBounds S U ε B at hb
  exact ⟨(ha.1.smul hs).add (hb.1.smul ht), fun x => hh _ _ (ha.2.1 x) (hb.2.1 x),
    fun x => hh _ _ (ha.2.2.1 x) (hb.2.2.1 x),
    fun g hg => hh _ _ (ha.2.2.2 g hg) (hb.2.2.2 g hg)⟩

theorem continuous_covarianceMass (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) :
    Continuous (fun D => covarianceMass d D f) := by
  unfold covarianceMass
  fun_prop

open scoped MatrixOrder in
theorem isClosed_covarianceBounds (S : Finset G) (U : G → UnitaryMatrix d) (ε : ℝ) :
    IsClosed {D | covarianceBounds S U ε D} := by
  simp only [covarianceBounds, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const continuous_id
  · exact isClosed_iInter fun _ => isClosed_le (continuous_covarianceMass _) continuous_const
  · exact isClosed_iInter fun _ => isClosed_le (continuous_covarianceMass _) continuous_const
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_covarianceMass _) continuous_const

end

end B0191
