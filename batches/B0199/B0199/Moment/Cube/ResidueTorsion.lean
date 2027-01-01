module

public import B0199.Moment.Cube.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0199.Cyclic B0199.Moment Finset

variable (D : Datum)

theorem sum_Z_pow_eq_zero : ∑ i ∈ range D.p, D.Z ^ i = 0 := by
  have h := D.cyclotomic
  rw [Polynomial.cyclotomic_prime, map_sum] at h
  simpa using h

def lamComplement : Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
  ∑ i ∈ range D.p, ∑ j ∈ range i, D.Z ^ j

theorem lam_commute_lamComplement : Commute (lam D) (lamComplement D) := by
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((Commute.refl D.Z).pow_right j).sub_left (Commute.one_left _)

theorem nsmul_one_eq_neg_lam_mul :
    D.p • (1 : Module.End ℚ_[D.p] (SpaceP D.p D.n)) = -(lam D * lamComplement D) := by
  have h := sum_Z_pow_eq_zero D
  have e : ∀ i, D.Z ^ i = 1 + (∑ j ∈ range i, D.Z ^ j) * lam D := fun i => by
    rw [lam, geom_sum_mul]
    abel
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_const, card_range,
    ← Finset.sum_mul] at h
  rw [(lam_commute_lamComplement D).eq, lamComplement, eq_neg_iff_add_eq_zero, h]

variable (T : Set (SpaceP D.p D.n))

theorem lamComplement_mem : ∀ y ∈ Lat D T, lamComplement D y ∈ Lat D T := by
  intro y hy
  rw [lamComplement, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => lat_Z_pow D T j y hy

theorem nsmul_mem_lamLat (y : Lat D T) : D.p • y ∈ lamLat D T 1 := by
  refine ⟨⟨-(lamComplement D) y, neg_mem (lamComplement_mem D T y y.2)⟩, Subtype.ext ?_⟩
  have key := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (y : SpaceP D.p D.n))
    (nsmul_one_eq_neg_lam_mul D)
  simp only [LinearMap.smul_apply, one_apply_eq_self, LinearMap.neg_apply,
    mul_apply_eq_comp] at key
  simp only [pow_one, Submodule.coe_smul_of_tower]
  rw [key]
  show lam D ((-(lamComplement D)) (y : SpaceP D.p D.n)) =
    (-(lam D)) (lamComplement D (y : SpaceP D.p D.n))
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg]

theorem residue_one_nsmul_eq_zero (x : Residue D T 1) : D.p • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact nsmul_mem_lamLat D T y

abbrev residueOneModule : Module (ZMod D.p) (Residue D T 1) :=
  AddCommGroup.zmodModule (residue_one_nsmul_eq_zero D T)

end B0199.Moment.Cube
