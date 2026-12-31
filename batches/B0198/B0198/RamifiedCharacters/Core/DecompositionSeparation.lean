module

public import B0198.RamifiedCharacters.Core.LocalSquareClasses
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0198.RamifiedCharacters

open NumberField
open scoped Pointwise

theorem eq_of_forall_character {Ξ : Type} [AddCommGroup Ξ] [Module (ZMod 2) Ξ] {x y : Ξ}
    (h : ∀ l : Ξ →+ ZMod 2, l x = l y) : x = y := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (x - y)).mp fun φ => ?_
  have := h φ.toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at this
  rw [map_sub, this, sub_self]

theorem smul_ideal_fixingSubgroupEquiv {F L : Type} [Field F] [Field L] [Algebra F L]
    (K : IntermediateField F L) {g : Gal(L/F)}
    (hg : g ∈ K.fixingSubgroup) (I : Ideal (𝓞 L)) :
    (K.fixingSubgroupEquiv ⟨g, hg⟩) • I = g • I := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : (K.fixingSubgroupEquiv ⟨g, hg⟩)⁻¹ • x = g⁻¹ • x := by
    rw [← map_inv]
    exact RingOfIntegers.ext rfl
  rw [e]

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_decomposition_separation (K : IntermediateField F L) [FiniteDimensional F K]
    [NumberField K] [IsGalois F K] (P : Ideal (𝓞 L)) (hP : P.IsPrime)
    (hw : P.under (𝓞 K) ≠ ⊥) {Ξ : Type} [AddCommGroup Ξ] [Module (ZMod 2) Ξ]
    (act : Gal(L/F) → Ξ →+ Ξ) (hact : ∀ g ∈ K.fixingSubgroup, ∀ x, act g x = x) :
    ∃ κ : {Y : Gal(L/F) → Ξ // IsLocallyConstant Y ∧ ∀ g h, Y (g * h) = Y g + act g (Y h)} →
        (Gal(K/F) → Ξ) × ((Ξ →+ ZMod 2) →
          𝓞 K ⧸ (P.under (𝓞 K)) ^ (2 * Module.finrank ℚ K + 2)),
      ∀ Y Y', κ Y = κ Y' → ∀ g ∈ MulAction.stabilizer Gal(L/F) P, Y.1 g = Y'.1 g := by
  classical
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  have : Normal K L := IsAlgClosure.normal K L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : IsGalois F L := {}
  have : (P.under (𝓞 K)).IsPrime := Ideal.IsPrime.under (𝓞 K) P
  have : (P.under (𝓞 K)).IsMaximal := Ideal.IsPrime.isMaximal ‹_› hw
  obtain ⟨κc, hκc⟩ := exists_character_separation P hP (P.under (𝓞 K)) hw ⟨rfl⟩
  let W := {Y : Gal(L/F) → Ξ // IsLocallyConstant Y ∧ ∀ g h, Y (g * h) = Y g + act g (Y h)}
  let rep : Gal(K/F) → Gal(L/F) := fun σ =>
    if h : ∃ g ∈ MulAction.stabilizer Gal(L/F) P, AlgEquiv.restrictNormalHom K g = σ then
      h.choose else 1
  have hadd : ∀ (Y : W) (n n' : Gal(L/F)), n ∈ K.fixingSubgroup →
      Y.1 (n * n') = Y.1 n + Y.1 n' := fun Y n n' hn => by
    rw [Y.2.2, hact n hn]
  have hcont := B0198.RamifiedCharacters.continuous_restriction (F := F) (L := L) K
  let χ : W → (Ξ →+ ZMod 2) →
      {χ : Gal(L/K) → ZMod 2 // IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h} :=
    fun Y l => ⟨fun h => l (Y.1 (K.fixingSubgroupEquiv.symm h)),
      (Y.2.1.comp_continuous (continuous_subtype_val.comp hcont)).comp l, fun g h => by
        dsimp only
        rw [map_mul, Subgroup.coe_mul, hadd Y _ _ (K.fixingSubgroupEquiv.symm g).2, map_add]⟩
  refine ⟨fun Y => (fun σ => Y.1 (rep σ), fun l => κc (χ Y l)), fun Y Y' hκ g hg => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hκ
  have hex : ∃ g' ∈ MulAction.stabilizer Gal(L/F) P,
      AlgEquiv.restrictNormalHom K g' = AlgEquiv.restrictNormalHom K g := ⟨g, hg, rfl⟩
  set r := rep (AlgEquiv.restrictNormalHom K g) with hr
  have hr' : r = hex.choose := by
    rw [hr]
    simp only [rep]
    split_ifs
    rfl
  have hrstab : r ∈ MulAction.stabilizer Gal(L/F) P := hr' ▸ hex.choose_spec.1
  have hrres : AlgEquiv.restrictNormalHom K r = AlgEquiv.restrictNormalHom K g :=
    hr' ▸ hex.choose_spec.2
  have hn : r⁻¹ * g ∈ K.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hrres,
      inv_mul_cancel]
  have hnstab : r⁻¹ * g ∈ MulAction.stabilizer Gal(L/F) P :=
    (MulAction.stabilizer Gal(L/F) P).mul_mem (inv_mem hrstab) hg
  have hY : Y.1 (r⁻¹ * g) = Y'.1 (r⁻¹ * g) := by
    refine eq_of_forall_character fun l => ?_
    have e := congrFun h2 l
    have hstab' : (K.fixingSubgroupEquiv ⟨r⁻¹ * g, hn⟩) • P = P := by
      rw [smul_ideal_fixingSubgroupEquiv]
      exact hnstab
    have := hκc (χ Y l) (χ Y' l) e _ hstab'
    simpa [χ] using this
  have hg' : g = r * (r⁻¹ * g) := by group
  rw [hg', Y.2.2, Y'.2.2, hY]
  have := congrFun h1 (AlgEquiv.restrictNormalHom K g)
  rw [← hr] at this
  rw [this]

end B0198.RamifiedCharacters
