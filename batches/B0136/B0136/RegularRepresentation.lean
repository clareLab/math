module

public import B0136.Space
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

namespace B0136

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)

def regularRepresentation : Representation ℤ G (G × Fin n → ℤ) where
  toFun g := LinearMap.funLeft ℤ ℤ (fun p : G × Fin n => (g⁻¹ * p.1, p.2))
  map_one' := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp [LinearMap.funLeft_apply, mul_assoc]

omit [Fintype G] [DecidableEq G] in
theorem regularRepresentation_apply (g : G) (x : G × Fin n → ℤ) (p : G × Fin n) :
    regularRepresentation n g x p = x (g⁻¹ * p.1, p.2) := rfl

def leftTranslation (g : G) : Equiv.Perm (G × Fin n) :=
  Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)

omit [Fintype G] [DecidableEq G] in
theorem leftTranslation_ne (g : G) (hg : g ≠ 1) (p : G × Fin n) : leftTranslation n g p ≠ p := by
  intro h
  apply hg
  have := congrArg Prod.fst h
  simpa [leftTranslation] using this

theorem regularRepresentation_basis (g : G) (p : G × Fin n) :
    regularRepresentation n g (Pi.basisFun ℤ (G × Fin n) p) =
      Pi.basisFun ℤ (G × Fin n) (leftTranslation n g p) := by
  funext q
  simp only [regularRepresentation_apply, Pi.basisFun_apply, leftTranslation,
    Equiv.prodCongr_apply, Equiv.coe_mulLeft, Equiv.refl_apply, Prod.map]
  by_cases h : q = (g * p.1, p.2)
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'
    apply h
    rw [← h']
    simp

omit [Fintype G] [DecidableEq G] in
theorem finrank_iInf_eigenspace_regularRepresentation (χ : G →* ℤˣ) :
    Module.finrank ℤ
      ↥(⨅ g, Module.End.eigenspace (regularRepresentation n g) (χ g : ℤ)) = n := by
  set E := ⨅ g, Module.End.eigenspace (regularRepresentation n g) (χ g : ℤ)
  have hmem : ∀ x : G × Fin n → ℤ, x ∈ E ↔ ∀ g p, x (g⁻¹ * p.1, p.2) = (χ g : ℤ) * x p := by
    intro x
    simp only [E, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · intro h g p
      exact congrFun (h g) p
    · intro h g
      funext p
      exact h g p
  let φ : (Fin n → ℤ) →ₗ[ℤ] (G × Fin n → ℤ) :=
    { toFun := fun c p => (χ p.1⁻¹ : ℤ) * c p.2
      map_add' := fun c d => by
        funext p
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c d => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    have := congrFun hc (1, i)
    simpa [φ] using this
  have hrange : LinearMap.range φ = E := by
    ext x
    rw [LinearMap.mem_range, hmem]
    constructor
    · rintro ⟨c, rfl⟩ g p
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, inv_inv, map_mul,
        Units.val_mul]
      ring
    · intro h
      refine ⟨fun i => x (1, i), ?_⟩
      funext p
      have := h p.1 (p.1, p.2)
      simp only [inv_mul_cancel] at this
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, one_mul]
  rw [← hrange, LinearMap.finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

end B0136
