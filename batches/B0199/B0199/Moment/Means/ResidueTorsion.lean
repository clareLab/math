module

public import B0199.Moment.Means.ActionLaws
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0199.Moment B0199.Cyclic Finset

variable (D : Datum)

theorem sum_Z_pow : ∑ i ∈ range D.p, D.Z ^ i = 0 := by
  have h := D.cyclotomic
  rw [Polynomial.cyclotomic_prime, map_sum] at h
  simpa using h

variable (T : Set (SpaceP D.p D.n))

theorem p_smul_eq_lam (y : SpaceP D.p D.n) :
    D.p • y = -(lam D (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y)) := by
  have hg : ∀ i, lam D (∑ j ∈ range i, (D.Z ^ j) y) = (D.Z ^ i) y - y := by
    intro i
    have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f y) (mul_geom_sum D.Z i)
    simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.sub_apply,
      one_apply_eq_self] at h
    simp only [lam, LinearMap.sub_apply, one_apply_eq_self]
    exact h
  have hZ : ∑ i ∈ range D.p, (D.Z ^ i) y = 0 := by
    have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f y) (sum_Z_pow D)
    simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using h
  rw [map_sum, Finset.sum_congr rfl fun i _ => hg i, Finset.sum_sub_distrib, hZ,
    Finset.sum_const, card_range, zero_sub, neg_neg]

theorem residue_p_smul (x : Residue D T 1) : D.p • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hw : -(∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) (y : SpaceP D.p D.n)) ∈ Lat D T :=
    neg_mem (sum_mem fun i _ => sum_mem fun j _ => lat_Z_pow D T j y y.2)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
  rw [pow_one, Submodule.coe_smul_of_tower, p_smul_eq_lam D y]
  exact map_neg (lam D) _

theorem nsmul_mod_eq {M : Type} [AddCommGroup M] {p : ℕ} {v : M} (hv : p • v = 0) (n : ℕ) :
    (n % p) • v = n • v := by
  conv_rhs => rw [← Nat.div_add_mod n p, add_nsmul, mul_nsmul, hv, nsmul_zero, zero_add]

theorem val_add_nsmul {M : Type} [AddCommGroup M] {p : ℕ} [NeZero p] {v : M} (hv : p • v = 0)
    (a b : ZMod p) : (a + b).val • v = a.val • v + b.val • v := by
  rw [ZMod.val_add, nsmul_mod_eq hv, add_nsmul]

end B0199.Moment.Means
