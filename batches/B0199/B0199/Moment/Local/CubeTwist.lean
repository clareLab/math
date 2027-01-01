module

public import B0199.Moment.Local.CubeResidue
public import B0199.Moment.Local.DecompositionFields
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

section Torsion

variable {T : Set (SpaceP D.p D.n)}

theorem residue_nsmul_mod (n : ℕ) (x : Residue D T 1) : n • x = (n % D.p) • x := by
  conv_lhs => rw [← Nat.mod_add_div n D.p, add_nsmul, mul_comm, ← smul_smul,
    residue_nsmul_eq_zero T x, smul_zero, add_zero]

theorem residue_val_mul_nsmul (a b : ZMod D.p) (x : Residue D T 1) :
    (a * b).val • x = a.val • b.val • x := by
  rw [ZMod.val_mul, ← residue_nsmul_mod, smul_smul]

theorem residue_zsmul_val (n : ℤ) (x : Residue D T 1) : n • x = (n : ZMod D.p).val • x := by
  have hp : (D.p : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact residue_nsmul_eq_zero T x
  have h1 : ((n : ZMod D.p).val : ℤ) = n % D.p := ZMod.val_intCast n
  conv_lhs => rw [← Int.emod_add_ediv_mul n D.p, add_zsmul, ← smul_smul, hp, smul_zero,
    add_zero, ← h1, natCast_zsmul]

theorem residue_val_add_nsmul (a b : ZMod D.p) (x : Residue D T 1) :
    (a + b).val • x = a.val • x + b.val • x := by
  rw [ZMod.val_add, ← residue_nsmul_mod, add_nsmul]

theorem residue_val_neg_nsmul (a : ZMod D.p) (x : Residue D T 1) :
    (-a).val • x = -(a.val • x) := by
  rw [eq_neg_iff_add_eq_zero, ← residue_val_add_nsmul, neg_add_cancel, ZMod.val_zero, zero_smul]

theorem residue_val_one_nsmul (x : Residue D T 1) : (1 : ZMod D.p).val • x = x := by
  rw [ZMod.val_one, one_smul]

end Torsion

section Operators

theorem Z_pow_congr {a b : ℕ} (h : (a : ZMod D.p) = b) : D.Z ^ a = D.Z ^ b := by
  rw [← Z_pow_mod D a, ← Z_pow_mod D b, (ZMod.natCast_eq_natCast_iff' a b D.p).mp h]

@[expose] noncomputable def geomPoly (k : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range k, Polynomial.X ^ i

theorem one_add_geomPoly (k : ℕ) : 1 + (Polynomial.X - 1) * geomPoly k = Polynomial.X ^ k := by
  rw [geomPoly, mul_geom_sum]
  ring

theorem geomPoly_eval_one (k : ℕ) : (geomPoly k).eval 1 = k := by
  simp [geomPoly]

theorem aeval_prod_geomPoly {S : Type} (s : Finset S) (k : S → ℕ) :
    Polynomial.aeval D.Z (∏ x ∈ s, (1 + (Polynomial.X - 1) * geomPoly (k x))) =
      D.Z ^ (∑ x ∈ s, k x) := by
  simp only [one_add_geomPoly, prod_pow_eq_pow_sum, map_pow, Polynomial.aeval_X]

variable {T : Set (SpaceP D.p D.n)}

theorem Z_pow_sub_one_mem (a : ℕ) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    (D.Z ^ a - 1) y ∈ latPow D T 1 := by
  refine ⟨(∑ i ∈ range a, D.Z ^ i) y, ?_, ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => lat_Z_pow D T i y hy
  · change (lam D ^ 1) ((∑ i ∈ range a, D.Z ^ i) y) = (D.Z ^ a - 1) y
    rw [pow_one, ← mul_apply_eq_comp, lam, mul_geom_sum]

theorem twist_sub_rho_mem (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F))
    {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    twistP D.p D.ρ D.Z χ g y - D.ρ g y ∈ latPow D T 1 := by
  have e : twistP D.p D.ρ D.Z χ g y - D.ρ g y =
      (D.Z ^ (Multiplicative.toAdd (χ g)).val - 1) (D.ρ g y) := by
    rw [twistP, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self]
  rw [e]
  exact Z_pow_sub_one_mem _ (lat_rho D T g y hy)

theorem ofSpace_residueOp (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F))
    (v : Algebra.ResidueSpace D.Z (Cube.latSub D T)) :
    ofSpace T (Algebra.residueOp D.Z (Cube.latSub D T) (twistP D.p D.ρ D.Z χ g) v) =
      residueAct D T 1 g (ofSpace T v) := by
  set y : Cube.latSub D T := Quotient.out v
  have hyL : (y : SpaceP D.p D.n) ∈ Lat D T := y.2
  have hv : v = QuotientAddGroup.mk y := (QuotientAddGroup.out_eq' v).symm
  unfold Algebra.residueOp
  rw [ofSpace_toResidue, toResidue_of_mem (lat_twist D T χ g _ hyL)]
  conv_rhs => rw [hv, ofSpace_mk]
  change _ = Submodule.Quotient.mk (⟨D.ρ g y, lat_rho D T g y hyL⟩ : Lat D T)
  rw [mk_eq_mk_iff]
  exact twist_sub_rho_mem χ g hyL

end Operators

section Action

variable {d : LowDatum D} {m : ℕ}

@[expose] noncomputable def sqActRes (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F)) {S : Type}
    [DecidableEq S] (c : S → ZMod D.p) (R : Finset S → Residue D T 1) : Finset S → Residue D T 1 :=
  fun J => ∑ I ∈ J.powerset, (∏ i ∈ I, c i).val • residueAct D T 1 g (R (J \ I))

theorem cubeAction_eq (Q : Cube.CubeData D d m) (g : Gal(D.L/D.F)) (X : Cube.BoolVal D m)
    (ε : Algebra.Cube (Cube.Position m)) :
    Q.cubeAction g X ε = Algebra.cubeOperator D.Z (twistP D.p D.ρ D.Z Q.base.1 g)
      (fun s => geomPoly (Q.η s g).val) ε (X ε) := by
  unfold Cube.CubeData.cubeAction Algebra.cubeOperator
  rw [aeval_prod_geomPoly]
  have hc : ((Multiplicative.toAdd ((Q.χ ε).1 g)).val : ZMod D.p) =
      ((Multiplicative.toAdd (Q.base.1 g)).val +
        ∑ s ∈ Algebra.cornerSet ε, (Q.η s g).val : ℕ) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact Q.char_eq ε g
  have hcomm : Commute (D.ρ g) (D.Z ^ (∑ s ∈ Algebra.cornerSet ε, (Q.η s g).val)) :=
    (Z_pow_commute D _ g).symm
  change (D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 g)).val * D.ρ g) (X ε) =
    (D.Z ^ (Multiplicative.toAdd (Q.base.1 g)).val * D.ρ g *
      D.Z ^ (∑ s ∈ Algebra.cornerSet ε, (Q.η s g).val)) (X ε)
  rw [mul_assoc, hcomm.eq, ← mul_assoc, ← pow_add, Z_pow_congr hc]

theorem cubeAction_spec (hBC : Algebra.BooleanCoefficients) (hT : IsStableLatticeP D.p D.ρ D.Z
      d.lattice) (Q : Cube.CubeData D d m) (g : Gal(D.L/D.F)) (X : Cube.BoolVal D m)
    (hX : ∀ ε, X ε ∈ Lat D d.lattice)
    (hXn : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) X) :
    (∀ ε, Q.cubeAction g X ε ∈ Lat D d.lattice) ∧
      Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Q.cubeAction g X) ∧
      ∀ J, Cube.boolResidue D d.lattice (Q.cubeAction g X) J =
        sqActRes d.lattice g (fun s => Q.η s g) (Cube.boolResidue D d.lattice X) J := by
  have hA : ∀ x ∈ Cube.latSub D d.lattice, twistP D.p D.ρ D.Z Q.base.1 g x ∈
      Cube.latSub D d.lattice := fun x hx => lat_twist D d.lattice Q.base.1 g x hx
  have hAZ : Commute (twistP D.p D.ρ D.Z Q.base.1 g) D.Z :=
    ((Commute.refl D.Z).pow_left _).mul_left (Z_commute_rho D g).symm
  obtain ⟨h1, h2, h3⟩ := (hBC D.p D.n D.Z (Cube.latSub D d.lattice) (Cube.Position m)
    D.cyclotomic (latSub_stable hT)).2 (twistP D.p D.ρ D.Z Q.base.1 g)
    (fun s => geomPoly (Q.η s g).val) hA hAZ X hX hXn
  have hfun : Q.cubeAction g X = fun ε => Algebra.cubeOperator D.Z
      (twistP D.p D.ρ D.Z Q.base.1 g) (fun s => geomPoly (Q.η s g).val) ε (X ε) :=
    funext fun ε => cubeAction_eq Q g X ε
  refine ⟨fun ε => by rw [hfun]; exact h1 ε, by rw [hfun]; exact h2, fun J => ?_⟩
  rw [boolResidue_eq, hfun, h3]
  unfold Algebra.sqAct sqActRes
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_zsmul, ofSpace_residueOp, ← boolResidue_eq, residue_zsmul_val]
  congr 2
  push_cast
  simp only [geomPoly_eval_one, Int.cast_natCast, ZMod.natCast_zmod_val]

end Action

end B0199.Moment.Local
