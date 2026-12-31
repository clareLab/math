module

public import B0198.Arithmetic.SUnitNormKernel
public import B0198.Arithmetic.NormIndexRank

@[expose] public section

namespace B0198.Arithmetic

open NumberField Module

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

noncomputable def extensionUnits (hT : ↑T = placesAbove L S) : sUnits S →* sUnits T :=
  ((Units.map (algebraMap K L : K →* L)).comp (sUnits S).subtype).codRestrict
    (sUnits T) fun x => (mem_sUnits_extension hT x.val).mpr x.property

theorem extensionUnits_injective (hT : ↑T = placesAbove L S) :
    Function.Injective (extensionUnits hT) := by
  intro x y he
  exact Subtype.ext (Units.ext ((algebraMap K L).injective
    (congrArg (fun z : sUnits T => z.val.val) he)))

noncomputable def conjugateUnits (hT : ↑T = placesAbove L S) (σ : Gal(L/K)) :
    sUnits T →* sUnits T :=
  ((Units.map (σ : L →* L)).comp (sUnits T).subtype).codRestrict
    (sUnits T) fun x => mem_sUnits_conjugate hT σ x.val x.property

variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ) (hT : ↑T = placesAbove L S)

include hu in
theorem fixedUnits :
    ((MonoidHom.id (sUnits T)) / conjugateUnits hT σ).ker = (extensionUnits hT).range := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one, MonoidHom.id_apply]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (fixed_iff hu x.val.val).mp
      (congrArg (fun z : sUnits T => z.val.val) h.symm)
    let y := Units.mk0 b (show b ≠ 0 from fun e => x.val.ne_zero (by simp [← hb, e]))
    have he : Units.map (algebraMap K L : K →* L) y = x.val := Units.ext hb
    have hy := (mem_sUnits_extension hT y).mp (he.symm ▸ x.property)
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (Units.ext (σ.commutes y.val.val).symm)

include hσ hu in
theorem normUnits :
    ((MonoidHom.id (sUnits T) * conjugateUnits hT σ).range.map (sUnits T).subtype) =
      ((sUnits T).map (Units.map (Algebra.norm K : L →* K))).map
        (Units.map (algebraMap K L : K →* L)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨y.val, y.property, rfl⟩, Units.ext (norm_conjugate hσ hu y.val.val)⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, Units.ext (norm_conjugate hσ hu y.val).symm⟩

include hσ hu in
theorem sUnitCohomology (a : Kˣ) (ha : ¬ IsSquare a.val)
    (hs : IsSquare (algebraMap K L a.val))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hc : outsidePrincipal S) :
    (MonoidHom.id (sUnits T) / conjugateUnits hT σ).range =
      (MonoidHom.id (sUnits T) * conjugateUnits hT σ).ker := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply Units.ext
    change (y.val / Units.map (σ : L →* L) y.val).val *
      σ (y.val / Units.map (σ : L →* L) y.val).val = 1
    rw [Units.val_div_eq_div_val]
    change (y.val.val / σ y.val.val) * σ (y.val.val / σ y.val.val) = 1
    rw [map_div₀, conjugation_sq hσ hu, div_mul_div_cancel₀ (by simp),
      div_self y.val.ne_zero]
  · intro h
    have hn : Algebra.norm K x.val.val = 1 := by
      apply (algebraMap K L).injective
      rw [norm_conjugate hσ hu, map_one]
      exact congrArg (fun z : sUnits T => z.val.val) h
    obtain ⟨y, hy, he⟩ := sUnitNormKernel hσ hu a ha hs hS hT hc x.val x.property hn
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [MonoidHom.div_apply, div_eq_iff_eq_mul]
    exact Subtype.ext (Units.ext he.symm)

end B0198.Arithmetic
