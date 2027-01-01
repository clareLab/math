module

public import B0199.Moment.Cube.ResidueModule
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open Polynomial

variable (D : Datum)

instance neZero_p : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩

theorem Z_pow_p : D.Z ^ D.p = 1 := by
  have h := congrArg (aeval D.Z) (cyclotomic_prime_mul_X_sub_one ℚ_[D.p] D.p)
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, D.cyclotomic, zero_mul] at h
  exact (sub_eq_zero.mp h.symm)

theorem Z_pow_mod (i : ℕ) : D.Z ^ (i % D.p) = D.Z ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i D.p, pow_add, pow_mul, Z_pow_p, one_pow, mul_one]

def extRep : Gal(D.L/D.F) × Multiplicative (ZMod D.p) →* Module.End ℚ_[D.p] (SpaceP D.p D.n) where
  toFun x := D.Z ^ (Multiplicative.toAdd x.2).val * D.ρ x.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ZMod.val_add, Z_pow_mod, map_mul, pow_add]
    have hc := (Z_pow_commute D (Multiplicative.toAdd y.2).val x.1).eq
    simp only [mul_assoc]
    rw [← mul_assoc (D.ρ x.1), ← hc, mul_assoc]

theorem twistP_eq_extRep (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F)) :
    twistP D.p D.ρ D.Z χ g = extRep D (g, χ g) := rfl

theorem twist_one (χ : PChar D.p D.F D.L) (y : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 1 y = y := by
  rw [twistP_eq_extRep, map_one, Prod.mk_one_one, map_one]
  rfl

theorem twist_mul (χ : PChar D.p D.F D.L) (g h : Gal(D.L/D.F)) (y : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 (g * h) y =
      twistP D.p D.ρ D.Z χ.1 g (twistP D.p D.ρ D.Z χ.1 h y) := by
  rw [twistP_eq_extRep, twistP_eq_extRep, twistP_eq_extRep, map_mul,
    ← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp]

theorem continuous_twist_apply (χ : PChar D.p D.F D.L) (y : SpaceP D.p D.n) :
    Continuous fun g => twistP D.p D.ρ D.Z χ.1 g y := by
  have hρ : Continuous fun g : Gal(D.L/D.F) => D.ρ g y :=
    D.cont.comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro g
  have hc : Continuous fun h : Gal(D.L/D.F) =>
      (D.Z ^ (Multiplicative.toAdd (χ.1 g)).val) (D.ρ h y) :=
    (LinearMap.continuous_of_finiteDimensional _).comp hρ
  refine hc.continuousAt.congr ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp χ.2 g] with h hh
  rw [twistP, mul_apply_eq_comp, hh]

variable {D} (T : Set (SpaceP D.p D.n))

theorem twistedAct_mk (k : ℕ) (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (y : Lat D T) :
    twistedAct D T k χ g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (latEnd D T (twistP D.p D.ρ D.Z χ.1 g) (lat_twist D T χ.1 g) y) :=
  rfl

theorem twistedAct_one' (k : ℕ) (χ : PChar D.p D.F D.L) (x : Residue D T k) :
    twistedAct D T k χ 1 x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk]
  congr 1
  exact Subtype.ext (twist_one D χ y)

theorem twistedAct_mul (k : ℕ) (χ : PChar D.p D.F D.L) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    twistedAct D T k χ (g * h) x = twistedAct D T k χ g (twistedAct D T k χ h x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk, twistedAct_mk, twistedAct_mk]
  congr 1
  exact Subtype.ext (twist_mul D χ g h y)

abbrev twistedAction (k : ℕ) (χ : PChar D.p D.F D.L) :
    DistribMulAction Gal(D.L/D.F) (Residue D T k) where
  smul g x := twistedAct D T k χ g x
  one_smul x := twistedAct_one' T k χ x
  mul_smul g h x := twistedAct_mul T k χ g h x
  smul_zero g := map_zero (twistedAct D T k χ g)
  smul_add g := map_add (twistedAct D T k χ g)

variable {T}

theorem isOpen_setOf_twistedAct_eq (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ)
    (χ : PChar D.p D.F D.L) (x x' : Residue D T k) :
    IsOpen {g : Gal(D.L/D.F) | twistedAct D T k χ g x = x'} := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  have e : {g : Gal(D.L/D.F) | twistedAct D T k χ g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk y'} =
      (fun g => twistP D.p D.ρ D.Z χ.1 g (y : SpaceP D.p D.n) - y') ⁻¹'
        (lamSub D T k : Set (SpaceP D.p D.n)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    rw [twistedAct_mk, Submodule.Quotient.eq, ← mem_lamSub_iff]
    rfl
  rw [e]
  exact (isOpen_lamSub hT k).preimage ((continuous_twist_apply D χ y).sub continuous_const)

theorem twistedAct_pow_p {q : PrimeIdeal D.F} (hq : q ∉ D.S) {g : Gal(D.L/D.F)}
    (hg : g ∈ inertiaAt D q) (k : ℕ) (χ : PChar D.p D.F D.L) (x : Residue D T k) :
    twistedAct D T k χ (g ^ D.p) x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk]
  congr 1
  apply Subtype.ext
  change twistP D.p D.ρ D.Z χ.1 (g ^ D.p) (y : SpaceP D.p D.n) = y
  have hχ : χ.1 (g ^ D.p) = 1 := by
    rw [map_pow, ← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [twistP, hχ, map_pow, rho_inertia hq hg, one_pow, toAdd_one, ZMod.val_zero, pow_zero,
    one_mul]
  rfl

end B0199.Moment.Cube
