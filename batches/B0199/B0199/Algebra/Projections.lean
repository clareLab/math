module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Cyclic

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : V →ₗ[K] V →ₗ[K] K) (U U' : Submodule K V)
  (hl : ∀ x ∈ U, (∀ y ∈ U', B x y = 0) → x = 0)
  (hdim : Module.finrank K U = Module.finrank K U')

def restrictedPairing : V →ₗ[K] Module.Dual K U' := U'.subtype.dualMap.comp B

omit [FiniteDimensional K V] in
include hl in
theorem restrictedPairing_injective :
    Function.Injective ((restrictedPairing B U').comp U.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := hl x.1 x.2 fun y hy => by
    have := LinearMap.congr_fun hx ⟨y, hy⟩
    simpa [restrictedPairing] using this
  exact Subtype.ext h

include hl hdim

def pairingEquiv : U ≃ₗ[K] Module.Dual K U' :=
  LinearEquiv.ofInjective _ (restrictedPairing_injective B U U' hl) |>.trans
    (LinearEquiv.ofEq _ _ (by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (restrictedPairing_injective B U U' hl),
        Subspace.dual_finrank_eq, hdim])) |>.trans (LinearEquiv.ofTop _ rfl)

def pairedProjection : V →ₗ[K] V :=
  U.subtype ∘ₗ (pairingEquiv B U U' hl hdim).symm.toLinearMap ∘ₗ restrictedPairing B U'

theorem pairingEquiv_apply (a : U) (y : U') : pairingEquiv B U U' hl hdim a y = B a y := rfl

theorem pairedProjection_mem (x : V) : pairedProjection B U U' hl hdim x ∈ U :=
  Submodule.coe_mem _

theorem pairedProjection_pair (x : V) (y : V) (hy : y ∈ U') :
    B (pairedProjection B U U' hl hdim x) y = B x y := by
  have h := LinearMap.congr_fun ((pairingEquiv B U U' hl hdim).apply_symm_apply
    (restrictedPairing B U' x)) ⟨y, hy⟩
  exact h

theorem eq_pairedProjection {x a : V} (ha : a ∈ U) (h : ∀ y ∈ U', B a y = B x y) :
    a = pairedProjection B U U' hl hdim x := by
  have hd : a - pairedProjection B U U' hl hdim x = 0 :=
    hl _ (U.sub_mem ha (pairedProjection_mem B U U' hl hdim x)) fun y hy => by
      rw [map_sub, LinearMap.sub_apply, h y hy, pairedProjection_pair B U U' hl hdim x y hy,
        sub_self]
  exact sub_eq_zero.mp hd

theorem pairedProjection_self {x : V} (hx : x ∈ U) : pairedProjection B U U' hl hdim x = x :=
  (eq_pairedProjection B U U' hl hdim hx fun _ _ => rfl).symm

theorem pairedProjection_kernel (x y : V) (hy : y ∈ U') :
    B (x - pairedProjection B U U' hl hdim x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, pairedProjection_pair B U U' hl hdim x y hy, sub_self]

theorem pairedProjection_commute (f : V →ₗ[K] V) (c : K)
    (hfU : ∀ x ∈ U, f x ∈ U) (hsurj : ∀ y ∈ U', ∃ y' ∈ U', f y' = y)
    (hB : ∀ x y, B (f x) (f y) = c * B x y) (x : V) :
    pairedProjection B U U' hl hdim (f x) = f (pairedProjection B U U' hl hdim x) := by
  refine (eq_pairedProjection B U U' hl hdim (hfU _ (pairedProjection_mem B U U' hl hdim x))
    fun y hy => ?_).symm
  obtain ⟨y', hy', rfl⟩ := hsurj y hy
  rw [hB, hB, pairedProjection_pair B U U' hl hdim x y' hy']

end B0199.Cyclic
