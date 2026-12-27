module

public import B0166.PowerSubspace.Rank
public import B0166.Cone.Avoiding

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)
local notation "ι" => toUnitization μ hμ

theorem mulMap_comm_apply (r : 𝓤) (x a : A) : mulMap μ hμ r (μ x a) = μ x (mulMap μ hμ r a) := by
  apply toUnitization_injective μ hμ
  rw [toUnitization_mulMap, toUnitization_mul, toUnitization_mul, toUnitization_mulMap]
  ring

def powerKernel (n : ℕ) (u : A) : Submodule F A := LinearMap.ker (mulMap μ hμ (ι u ^ n))

theorem powerKernel_ideal (n : ℕ) (u : A) :
    ∀ x, ∀ y ∈ powerKernel μ hμ n u, μ x y ∈ powerKernel μ hμ n u := by
  intro x y hy
  rw [powerKernel, LinearMap.mem_ker] at hy ⊢
  rw [mulMap_comm_apply, hy, map_zero]

def quotientMul (n : ℕ) (u : A) : BilinearProduct F (A ⧸ powerKernel μ hμ n u) :=
  quotientProduct μ _ (powerKernel_ideal μ hμ n u) hμ.2

theorem quotientMul_commAssoc (n : ℕ) (u : A) : IsCommAssocProduct (quotientMul μ hμ n u) :=
  quotient_commAssoc μ _ (powerKernel_ideal μ hμ n u) hμ.2 hμ

theorem quotientMul_power (n m : ℕ) (u a : A) :
    power (quotientMul μ hμ n u) m (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (power μ m a) :=
  (quotient_power μ _ (powerKernel_ideal μ hμ n u) hμ.2 m a).symm

theorem quotientMul_mk (n : ℕ) (u a b : A) :
    quotientMul μ hμ n u (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (μ a b) := rfl

def powerLift (n : ℕ) (u : A) : (A ⧸ powerKernel μ hμ n u) →ₗ[F] A :=
  (powerKernel μ hμ n u).liftQ (mulMap μ hμ (ι u ^ n)) le_rfl

theorem powerLift_mk (n : ℕ) (u a : A) :
    powerLift μ hμ n u (Submodule.Quotient.mk a) = mulMap μ hμ (ι u ^ n) a := rfl

theorem powerLift_injective (n : ℕ) (u : A) : Function.Injective (powerLift μ hμ n u) := by
  intro q q' h
  induction q using Submodule.Quotient.induction_on with
  | H a =>
  induction q' using Submodule.Quotient.induction_on with
  | H b =>
  rw [powerLift_mk, powerLift_mk] at h
  rw [Submodule.Quotient.eq, powerKernel, LinearMap.mem_ker, map_sub, h, sub_self]

theorem range_powerLift (n : ℕ) (u : A) :
    LinearMap.range (powerLift μ hμ n u) = powerRange μ hμ n u := Submodule.range_liftQ _ _ _

def socleIdeal (n : ℕ) (u : A) : Submodule F (A ⧸ powerKernel μ hμ n u) :=
  (LinearMap.ker μ).comap (powerLift μ hμ n u)

theorem quotientMul_eq_zero_of_mem (n : ℕ) (u : A) (q k : A ⧸ powerKernel μ hμ n u)
    (hk : k ∈ socleIdeal μ hμ n u) : quotientMul μ hμ n u q k = 0 := by
  apply powerLift_injective μ hμ n u
  induction q using Submodule.Quotient.induction_on with
  | H a =>
  induction k using Submodule.Quotient.induction_on with
  | H b =>
  rw [socleIdeal, Submodule.mem_comap, powerLift_mk, LinearMap.mem_ker] at hk
  rw [quotientMul_mk, powerLift_mk, map_zero, mulMap_comm_apply, hμ.2, hk, LinearMap.zero_apply]

theorem quotientMul_eq_zero_of_mem_left (n : ℕ) (u : A) (q k : A ⧸ powerKernel μ hμ n u)
    (hk : k ∈ socleIdeal μ hμ n u) : quotientMul μ hμ n u k q = 0 := by
  rw [(quotientMul_commAssoc μ hμ n u).2]
  exact quotientMul_eq_zero_of_mem μ hμ n u q k hk

variable [FiniteDimensional F A]

omit [FiniteDimensional F A] in
theorem finrank_quotient_powerKernel (n : ℕ) (u : A) :
    finrank F (A ⧸ powerKernel μ hμ n u) = finrank F (powerRange μ hμ n u) := by
  rw [← range_powerLift, LinearMap.finrank_range_of_inj (powerLift_injective μ hμ n u)]

omit [FiniteDimensional F A] in
theorem finrank_socleIdeal (n : ℕ) (u : A) :
    finrank F (socleIdeal μ hμ n u) = finrank F ↥(LinearMap.ker μ ⊓ powerRange μ hμ n u) := by
  have e : (socleIdeal μ hμ n u).map (powerLift μ hμ n u) =
      LinearMap.ker μ ⊓ powerRange μ hμ n u := by
    rw [socleIdeal, Submodule.map_comap_eq, range_powerLift, inf_comm]
  rw [← e]
  exact (Submodule.equivMapOfInjective _ (powerLift_injective μ hμ n u) _).finrank_eq

omit [FiniteDimensional F A] in
theorem power_mem_powerKernel {n : ℕ} (hn : 1 ≤ n) {u y : A} (hy : y ∈ powerKernel μ hμ n u) :
    μ (power μ n u) (power μ n y) = 0 := by
  rw [powerKernel, LinearMap.mem_ker] at hy
  apply toUnitization_injective μ hμ
  rw [toUnitization_mul, ← toUnitization_pow μ hμ hn, ← toUnitization_pow μ hμ hn,
    toUnitization_zero]
  have e : ι u ^ n * ι y ^ n = (ι u ^ n * ι y) * ι y ^ (n - 1) := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  rw [e, ← toUnitization_mulMap, hy, toUnitization_zero, zero_mul]

theorem isCone_powerZero {B : Type} [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    (ν : BilinearProduct F B) {n : ℕ} (hn : 1 ≤ n) (W : Submodule F B) :
    IsCone F {x : B | power ν n x ∈ W} :=
  isCone_preimage (isHomogeneousMap_power ν hn) W

theorem power_mem_zero {B : Type} [AddCommGroup B] [Module F B] (ν : BilinearProduct F B)
    {n : ℕ} (W : Submodule F B) : (0 : B) ∈ {x : B | power ν n x ∈ W} := by
  simp [power_zero_vector]

end B0166
