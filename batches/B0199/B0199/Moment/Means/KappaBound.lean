module

public import B0199.Moment.Means.GoodBound
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Algebraic

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment Polynomial

theorem finrank_roots_eq (hζ : Main.ZetaSpec) (D : Datum) :
    Module.finrank D.F (IntermediateField.adjoin D.F {x : D.L | x ^ D.p = 1}) =
      (minpoly D.F (zetaL D : D.L)).natDegree ∧
    IsIntegral D.F (zetaL D : D.L) := by
  set ζ : D.L := (zetaL D : D.L)
  have hprim : IsPrimitiveRoot ζ D.p := IsPrimitiveRoot.coe_units_iff.mpr (hζ D)
  have hint : IsIntegral D.F ζ := Algebra.IsIntegral.isIntegral ζ
  have hle : IntermediateField.adjoin D.F {x : D.L | x ^ D.p = 1} ≤
      IntermediateField.adjoin D.F {ζ} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
    obtain ⟨i, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one hx
    exact pow_mem (IntermediateField.mem_adjoin_simple_self D.F ζ) i
  have hge : IntermediateField.adjoin D.F {ζ} ≤
      IntermediateField.adjoin D.F {x : D.L | x ^ D.p = 1} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin D.F _ (show ζ ^ D.p = 1 from hprim.pow_eq_one)
  refine ⟨?_, hint⟩
  rw [le_antisymm hle hge]
  exact IntermediateField.adjoin.finrank hint

theorem finrank_roots_bounds (hζ : Main.ZetaSpec) (D : Datum) :
    0 < Module.finrank D.F (IntermediateField.adjoin D.F {x : D.L | x ^ D.p = 1}) ∧
    Module.finrank D.F (IntermediateField.adjoin D.F {x : D.L | x ^ D.p = 1}) ≤ D.p - 1 := by
  obtain ⟨heq, hint⟩ := finrank_roots_eq hζ D
  have hprim : IsPrimitiveRoot (zetaL D : D.L) D.p := IsPrimitiveRoot.coe_units_iff.mpr (hζ D)
  have hp0 : 0 < D.p := D.prime.out.pos
  rw [heq]
  refine ⟨minpoly.natDegree_pos hint, ?_⟩
  have hroot : aeval (zetaL D : D.L) (cyclotomic D.p D.F) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hprim.isRoot_cyclotomic hp0).eq_zero
  have hdvd := minpoly.dvd D.F (zetaL D : D.L) hroot
  calc (minpoly D.F (zetaL D : D.L)).natDegree ≤ (cyclotomic D.p D.F).natDegree :=
        natDegree_le_of_dvd hdvd (cyclotomic_ne_zero D.p D.F)
    _ = D.p - 1 := by rw [natDegree_cyclotomic, Nat.totient_prime D.prime.out]

theorem one_le_kappa (hζ : Main.ZetaSpec) (D : Datum) : 1 ≤ kappa D.p D.F D.L := by
  obtain ⟨hpos, hle⟩ := finrank_roots_bounds hζ D
  unfold kappa
  have hp1 : 1 ≤ D.p := D.prime.out.one_lt.le
  rw [one_le_div (by exact_mod_cast hpos)]
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  rw [Nat.cast_sub hp1, Nat.cast_one] at h
  exact h

theorem le_sc (hζ : Main.ZetaSpec) (D : Datum) {H : ℝ} (hH : Real.exp 1 ≤ H) : H ≤ sc D H := by
  have hH0 : 0 < H := lt_of_lt_of_le (Real.exp_pos 1) hH
  have hlog : 1 ≤ Real.log H := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hH
  have hk : 0 ≤ kappa D.p D.F D.L - 1 := sub_nonneg.mpr (one_le_kappa hζ D)
  unfold sc scale
  exact le_mul_of_one_le_right hH0.le (Real.one_le_rpow hlog hk)

end B0199.Moment.Means
