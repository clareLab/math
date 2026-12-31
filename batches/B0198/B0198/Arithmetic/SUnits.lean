module

public import B0198.Arithmetic.Valuations
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

theorem mem_sUnits (S : Finset (PrimeIdeal K)) (a : Kˣ) :
    a ∈ sUnits S ↔ isSUnit S a := by
  simp only [sUnits, Subgroup.mem_iInf, MonoidHom.mem_ker, isSUnit, ord, neg_eq_zero,
    toAdd_eq_zero]

theorem unit_of_ord_eq_zero (a : Kˣ) (ha : ∀ p : PrimeIdeal K, ord p a = 0) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = a := by
  have he (p : PrimeIdeal K) : p.valuation K a.val = 1 := by
    rw [ord_valuation, ha, neg_zero, WithZero.exp_zero]
  obtain ⟨x, hx⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K a.val fun p => (he p).le
  obtain ⟨y, hy⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K a.val⁻¹
    fun p => by rw [map_inv₀, he, inv_one]
  have hxy : x * y = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, hx, hy, mul_inv_cancel₀ a.ne_zero, map_one]
  exact ⟨⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, Units.ext hx⟩

noncomputable def valuationMap (S : Finset (PrimeIdeal K)) :
    Additive Kˣ →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x p => ord p.val x.toMul
      map_zero' := by ext; simp [ord]
      map_add' := by
        intro a b
        ext p
        simp [ord, add_comm] }

noncomputable def unitMap (K : Type*) [Field K] [NumberField K] :
    Additive (𝓞 K)ˣ →ₗ[ℤ] Additive Kˣ :=
  (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.toIntLinearMap

theorem sUnits_inf_ker (S : Finset (PrimeIdeal K)) :
    (sUnits S).toAddSubgroup.toIntSubmodule ⊓ LinearMap.ker (valuationMap S) =
      LinearMap.range (unitMap K) := by
  ext a
  change (a.toMul ∈ sUnits S ∧ valuationMap S a = 0) ↔ _
  rw [mem_sUnits]
  constructor
  · rintro ⟨ha, he⟩
    obtain ⟨u, hu⟩ := unit_of_ord_eq_zero a.toMul fun p => by
      by_cases hp : p ∈ S
      · exact congrFun he ⟨p, hp⟩
      · exact ha p hp
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  · rintro ⟨u, rfl⟩
    have hz (p : PrimeIdeal K) : ord p (unitMap K u).toMul = 0 := by
      change ord p (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u.toMul) = 0
      rw [ord, valuation_of_unit_eq]
      rfl
    exact ⟨fun p _ => hz p, funext fun p => hz p.val⟩

theorem finiteGenerationSUnits : Statements.FiniteGenerationSUnits := by
  intro K _ _ S
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg]
  suffices h : (sUnits S).toAddSubgroup.toIntSubmodule.FG from
    by rwa [Submodule.fg_iff_addSubgroup_fg] at h
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (valuationMap S)
  · exact IsNoetherian.noetherian _
  · rw [sUnits_inf_ker]
    exact Submodule.fg_range _

end B0198.Arithmetic
