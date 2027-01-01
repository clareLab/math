module

public import B0199.Moment.Cube.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0199.Cyclic B0199.Moment Polynomial Finset

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem lam_injective : Function.Injective (lam D) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  by_contra hne
  have hZ : D.Z y = (1 : ℚ_[D.p]) • y := by
    have h0 : lam D y = 0 := hy
    rw [lam, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h0
    rw [one_smul]
    exact h0
  have hv : D.Z.HasEigenvector 1 y := ⟨Module.End.mem_eigenspace_iff.mpr hZ, hne⟩
  have key := Module.End.aeval_apply_of_hasEigenvector (p := cyclotomic D.p ℚ_[D.p]) hv
  rw [D.cyclotomic, eval_one_cyclotomic_prime, LinearMap.zero_apply] at key
  have hp : (D.p : ℚ_[D.p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero
  exact hne ((smul_eq_zero.mp key.symm).resolve_left hp)

theorem latLam_pow_coe (k : ℕ) (y : Lat D T) :
    (((latLam D T ^ k) y : Lat D T) : SpaceP D.p D.n) = (lam D ^ k) (y : SpaceP D.p D.n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    rfl

theorem lam_pow_injective (k : ℕ) : Function.Injective (lam D ^ k) := by
  rw [FunLike.coe_pow_eq_iterate]
  exact (lam_injective D).iterate k

theorem mem_lamLat_iff (k : ℕ) (z : Lat D T) :
    z ∈ lamLat D T k ↔ ∃ w : Lat D T, (z : SpaceP D.p D.n) = (lam D ^ k) (w : SpaceP D.p D.n) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, latLam_pow_coe D T k w⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, Subtype.ext ((latLam_pow_coe D T k w).trans hw.symm)⟩

def liftLevel (k : ℕ) : Residue D T 1 →ₗ[ℤ_[D.p]] Residue D T (k + 1) :=
  Submodule.mapQ (lamLat D T 1) (lamLat D T (k + 1)) (latLam D T ^ k) (by
    rintro x ⟨y, rfl⟩
    exact ⟨y, by rw [← mul_apply_eq_comp, ← pow_add]⟩)

theorem liftLevel_mk (k : ℕ) (y : Lat D T) :
    liftLevel D T k (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((latLam D T ^ k) y) :=
  rfl

theorem liftLevel_injective (k : ℕ) : Function.Injective (liftLevel D T k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h0 : liftLevel D T k (Submodule.Quotient.mk y) = 0 := hx
  rw [liftLevel_mk, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff] at h0
  obtain ⟨w, hw⟩ := h0
  rw [latLam_pow_coe, pow_succ, mul_apply_eq_comp] at hw
  have hy : (y : SpaceP D.p D.n) = lam D (w : SpaceP D.p D.n) := lam_pow_injective D k hw
  rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  exact ⟨w, by rw [hy, pow_one]⟩

theorem exists_liftLevel (k : ℕ) (x : Residue D T (k + 1))
    (hx : residueMap D T (Nat.le_succ k) x = 0) : ∃ y, liftLevel D T k y = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h0 : (Submodule.Quotient.mk z : Residue D T k) = 0 := hx
  rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff] at h0
  obtain ⟨w, hw⟩ := h0
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  rw [liftLevel_mk]
  congr 1
  exact Subtype.ext ((latLam_pow_coe D T k w).trans hw.symm)

theorem Z_pow_sub_one_eq (a : ℕ) :
    D.Z ^ a - 1 = (∑ i ∈ range a, D.Z ^ i) * lam D := by
  rw [lam, geom_sum_mul]

theorem sum_Z_pow_mem (a : ℕ) : ∀ y ∈ Lat D T, (∑ i ∈ range a, D.Z ^ i) y ∈ Lat D T := by
  intro y hy
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => lat_Z_pow D T i y hy

theorem lam_pow_commute_Z_sum (k a : ℕ) :
    Commute (lam D ^ k) (∑ i ∈ range a, D.Z ^ i) := by
  have hZ : Commute (lam D) D.Z := (Commute.refl D.Z).sub_left (Commute.one_left D.Z)
  exact Commute.pow_left (Commute.sum_right _ _ _ fun i _ => hZ.pow_right i) k

theorem twistedAct_liftLevel (k : ℕ) (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F))
    (y : Residue D T 1) :
    twistedAct D T (k + 1) χ g (liftLevel D T k y) = liftLevel D T k (residueAct D T 1 g y) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [liftLevel_mk]
  change Submodule.Quotient.mk _ = liftLevel D T k (Submodule.Quotient.mk _)
  rw [liftLevel_mk, Submodule.Quotient.eq, mem_lamLat_iff]
  set a := (Multiplicative.toAdd (χ.1 g)).val
  set u : SpaceP D.p D.n := (∑ i ∈ range a, D.Z ^ i) (D.ρ g (y : SpaceP D.p D.n))
  have hu : u ∈ Lat D T := sum_Z_pow_mem D T a _ (lat_rho D T g _ y.2)
  refine ⟨⟨u, hu⟩, ?_⟩
  have hρ : Commute (D.ρ g) (lam D) :=
    (show Commute D.Z (D.ρ g) from D.commute g).symm.sub_right (Commute.one_right _)
  have hc := lam_pow_commute_Z_sum D k a
  change (twistP D.p D.ρ D.Z χ.1 g) (((latLam D T ^ k) y : Lat D T) : SpaceP D.p D.n) -
      (((latLam D T ^ k) ⟨D.ρ g y, lat_rho D T g _ y.2⟩ : Lat D T) : SpaceP D.p D.n) =
    (lam D ^ (k + 1)) u
  rw [latLam_pow_coe, latLam_pow_coe, twistP, mul_apply_eq_comp]
  have e1 : D.ρ g ((lam D ^ k) (y : SpaceP D.p D.n)) = (lam D ^ k) (D.ρ g y) := by
    rw [← mul_apply_eq_comp, (hρ.pow_right k).eq, mul_apply_eq_comp]
  rw [e1, ← sub_eq_zero]
  change (D.Z ^ a) ((lam D ^ k) (D.ρ g y)) - (lam D ^ k) (D.ρ g y) - (lam D ^ (k + 1)) u = 0
  have e2 : (D.Z ^ a) ((lam D ^ k) (D.ρ g y)) - (lam D ^ k) (D.ρ g y) =
      ((D.Z ^ a - 1) * lam D ^ k) (D.ρ g y) := by
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
  have e3 : (∑ i ∈ range a, D.Z ^ i) * lam D * lam D ^ k =
      lam D ^ (k + 1) * (∑ i ∈ range a, D.Z ^ i) := by
    rw [mul_assoc, ← pow_succ', (lam_pow_commute_Z_sum D (k + 1) a).eq]
  rw [e2, Z_pow_sub_one_eq, e3, mul_apply_eq_comp, sub_self]

end B0199.Moment.Cube
