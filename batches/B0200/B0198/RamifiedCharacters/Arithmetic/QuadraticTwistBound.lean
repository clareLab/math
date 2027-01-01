module

public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter
open scoped Pointwise

theorem finite_nonzero_order {F : Type} [Field F] [NumberField F] (a : Fˣ) :
    {p : PrimeIdeal F | ord p a ≠ 0}.Finite := by
  apply ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (a.val : F)).union
    (IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) ((a⁻¹ : Fˣ).val : F))).subset
  intro p hp
  have h1 : p.valuationOfNeZero a ≠ 1 := by
    intro h
    apply hp
    simp [ord, h]
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < p.valuation F ((a⁻¹ : Fˣ).val : F)
    rw [← IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq, map_inv]
    exact WithZero.one_lt_coe.mpr (one_lt_inv'.mpr h)
  · left
    change 1 < p.valuation F (a.val : F)
    rw [← IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq]
    exact WithZero.one_lt_coe.mpr h

theorem quadratic_twist_bound : Statements.QuadraticTwistBound := by
  classical
  intro F L _ _ _ _ _ n ρ A P a z cont over dyadic triv hz σ
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hz
    exact a.ne_zero ((algebraMap F L).injective (hz.symm.trans (map_zero _).symm))
  have zneg : z ≠ -z := by
    intro h
    have h2 : (2 : L) * z = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact two_ne_zero h3
    · exact z0 h3
  have conj : ∀ g : Gal(L/F), g z = z ∨ g z = -z := by
    intro g
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hz, AlgEquiv.commutes]
  let χ : Gal(L/F) → ℚ_[2] := fun g => if g z = z then 1 else -1
  have χmul : ∀ g h, χ (g * h) = χ g * χ h := by
    intro g h
    rcases conj h with e | e <;> rcases conj g with k | k <;>
      simp [χ, AlgEquiv.mul_apply, e, k, zneg.symm]
  let τ : Gal(L/F) →* (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]) :=
    { toFun := σ
      map_one' := by
        apply LinearMap.ext
        intro x
        simp [σ]
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro x
        change (χ (g * h) • ρ (g * h)) x = (χ g • ρ g) ((χ h • ρ h) x)
        simp only [LinearMap.smul_apply, map_mul, mul_apply_eq_comp, map_smul, smul_smul,
          χmul]
        rw [mul_comm (χ h) (χ g)] }
  have open_stabilizer :
      IsOpen ((MulAction.stabilizer Gal(L/F) z : Subgroup Gal(L/F)) : Set Gal(L/F)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply (krullTopology_mem_nhds_one_iff F L _).mpr
    refine ⟨IntermediateField.adjoin F {z},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) z),
      fun g hg => ?_⟩
    have := (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg z
      (IntermediateField.mem_adjoin_simple_self F z)
    exact MulAction.mem_stabilizer_iff.mpr this
  have χcont : Continuous χ := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have ev : ∀ᶠ g' in 𝓝 g, g⁻¹ * g' ∈ MulAction.stabilizer Gal(L/F) z :=
      Filter.Tendsto.eventually ((continuous_const.mul continuous_id).tendsto g)
        (open_stabilizer.mem_nhds (by simp))
    filter_upwards [ev] with g' hg'
    have e : g' z = g z := by
      have h := MulAction.mem_stabilizer_iff.mp hg'
      rw [mul_smul, inv_smul_eq_iff] at h
      simpa [AlgEquiv.smul_def] using h
    simp [χ, e]
  have τcont : Continuous (fun t : Gal(L/F) × (Fin n → ℚ_[2]) => τ t.1 t.2) := by
    change Continuous fun t : Gal(L/F) × (Fin n → ℚ_[2]) => χ t.1 • ρ t.1 t.2
    exact (χcont.comp continuous_fst).smul cont
  let A' := A ∪ (finite_nonzero_order a).toFinset
  have τtriv : ∀ p, p ∉ A' → ∀ g ∈ (P p).inertia Gal(L/F), τ g = 1 := by
    intro p hp g hg
    have hA : p ∉ A := fun h => hp (Finset.mem_union_left _ h)
    have h0 : ord p a = 0 := by
      by_contra h
      exact hp (Finset.mem_union_right _ ((finite_nonzero_order a).mem_toFinset.mpr h))
    have odd : (2 : 𝓞 F) ∉ p.asIdeal := fun h => hA (dyadic p h)
    have fixed := unramified_square_root F L p (P p) odd (over p).1 (over p).2 a
      (by rw [h0]; exact dvd_zero 2) z hz g hg
    change (if g z = z then (1 : ℚ_[2]) else -1) • ρ g = 1
    simp [fixed, triv p hA g hg]
  obtain ⟨N, hN⟩ := unramified_cohomology_bound F L n τ A' P τcont over τtriv
  refine ⟨N, fun d u hu ind => hN d u (fun i => ⟨(hu i).1, (hu i).2.1, fun p hp g hg => ?_⟩) ind⟩
  have hA : p ∉ A := fun h => hp (Finset.mem_union_left _ h)
  obtain ⟨x, hx⟩ := (hu i).2.2 p hA
  rw [hx g (Ideal.inertia_le_stabilizer _ hg)]
  have e : σ g = 1 := τtriv p hp g hg
  rw [e, one_apply_eq_self, sub_self]

end B0198.RamifiedCharacters
