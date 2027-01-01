module

public import B0198.Arithmetic.SUnitCohomology

public section

namespace B0198.Arithmetic

open NumberField Module

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}
variable (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ) (hT : ↑T = placesAbove L S)

include hσ hu in
theorem normUnits_index :
    (MonoidHom.id (sUnits T) * conjugateUnits hT σ).range.relIndex
        (extensionUnits hT).range =
      ((sUnits T).map (Units.map (Algebra.norm K : L →* K))).relIndex (sUnits S) := by
  let f := Units.map (algebraMap K L : K →* L)
  have hi : Function.Injective f := fun _ _ he =>
    Units.ext ((algebraMap K L).injective (congrArg Units.val he))
  have he : (extensionUnits hT).range.map (sUnits T).subtype = (sUnits S).map f := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  rw [← Subgroup.relIndex_map_map_of_injective _ _ (sUnits T).subtype_injective,
    he, normUnits hσ hu hT, Subgroup.relIndex_map_map_of_injective _ _ hi]

include hσ hu hT in
theorem sUnitNormIndex (a : Kˣ) (ha : ¬ IsSquare a.val)
    (hs : IsSquare (algebraMap K L a.val))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hc : outsidePrincipal S) (m : ℕ)
    (hm : T.card + Fintype.card (InfinitePlace L) + m =
      2 * (S.card + Fintype.card (InfinitePlace K))) :
    0 < m ∧ ((sUnits T).map (Units.map (Algebra.norm K : L →* K))).relIndex
      (sUnits S) = 2 ^ (m - 1) := by
  have : Group.FG (sUnits T) := finiteGenerationSUnits L T
  let d := (MonoidHom.id (sUnits T) / conjugateUnits hT σ).toAdditive
  let n := (MonoidHom.id (sUnits T) * conjugateUnits hT σ).toAdditive
  have hd : d.range = n.ker := congrArg Subgroup.toAddSubgroup
    (sUnitCohomology hσ hu hT a ha hs hS hc)
  have hk : d.ker = (extensionUnits hT).toAdditive.range :=
    congrArg Subgroup.toAddSubgroup (fixedUnits hu hT)
  have hn : n.range ≤ d.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change ((x.toMul.val * Units.map (σ : L →* L) x.toMul.val) /
      Units.map (σ : L →* L) (x.toMul.val * Units.map (σ : L →* L) x.toMul.val)).val = 1
    rw [Units.val_div_eq_div_val]
    change x.toMul.val.val * σ x.toMul.val.val /
      σ (x.toMul.val.val * σ x.toMul.val.val) = 1
    rw [map_mul, conjugation_sq hσ hu, mul_comm, div_self (by simp)]
  have he (x : Additive (sUnits T)) : d x + n x = 2 • x := by
    rw [two_nsmul]
    change (x - (conjugateUnits hT σ).toAdditive x) +
      (x + (conjugateUnits hT σ).toAdditive x) = _
    abel
  have hr : finrank ℤ d.ker = finrank ℤ (Additive (sUnits S)) := by
    rw [hk]
    let f := (extensionUnits hT).toAdditive.toIntLinearMap
    exact LinearMap.finrank_range_of_inj (f := f) fun _ _ h =>
      Additive.toMul.injective (extensionUnits_injective hT (congrArg Additive.toMul h))
  have hp := Fintype.card_pos (α := InfinitePlace K)
  have hp' := Fintype.card_pos (α := InfinitePlace L)
  have e := normIndexRank d n hn hd he m (by rw [hr, sUnitRank, sUnitRank]; omega)
  rw [homologyOrder, hk] at e
  rw [← normUnits_index hσ hu hT]
  exact e

end B0198.Arithmetic
