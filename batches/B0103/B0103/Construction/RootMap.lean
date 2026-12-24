module

public import B0103.Construction.IndexSet
public import B0103.Basic.Functional
public import B0103.Basic.Binomial
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e r : Fin n → ℕ}

theorem monomialPoly_eq (α : Fin n → ℕ) :
    monomialPoly α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp [monomialPoly]

theorem monomial_eq_intCast_mul (u : Fin n →₀ ℕ) (a : ℤ) :
    MvPolynomial.monomial u a = (a : MvPolynomial (Fin n) ℤ) * monomialPoly ⇑u := by
  rw [monomialPoly_eq, Finsupp.equivFunOnFinite_symm_coe, ← eq_intCast MvPolynomial.C,
    MvPolynomial.C_mul_monomial, mul_one]

theorem monomialPoly_add (α β : Fin n → ℕ) :
    monomialPoly (α + β) = monomialPoly α * monomialPoly β := by
  simp only [monomialPoly, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomialPoly_single (i : Fin n) (m : ℕ) :
    monomialPoly (Pi.single i m) = MvPolynomial.X i ^ m := by
  simp only [monomialPoly]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

namespace LiftData

noncomputable def valueFunctional (D : LiftData n) (p : ℕ) [NeZero p] (r : Fin n → ℕ) :
    MvPolynomial (Fin n) ℤ →+ UnitAddCircle :=
  ((MvPolynomial.basisMonomials (Fin n) ℤ).constr ℤ fun s =>
    ZMod.toAddCircle
      ((D.monomialValue p r ⇑s : ℤ) : ZMod (p ^ D.startExponent D.digitBound))).toAddMonoidHom

noncomputable def rootMap (D : LiftData n) (p : ℕ) [NeZero p] (e r : Fin n → ℕ) :
    CyclicProduct p e → UnitAddCircle :=
  mapOfFunctional p e (D.valueFunctional p r)

variable {D : LiftData n}

theorem valueFunctional_monomialPoly [NeZero p] (α : Fin n → ℕ) :
    D.valueFunctional p r (monomialPoly α) =
      ZMod.toAddCircle ((D.monomialValue p r α : ℤ) : ZMod (p ^ D.startExponent D.digitBound)) := by
  have hb : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℤ) =
      MvPolynomial.basisMonomials (Fin n) ℤ (Finsupp.equivFunOnFinite.symm α) := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [monomialPoly_eq, valueFunctional, LinearMap.toAddMonoidHom_coe, hb, Module.Basis.constr_basis]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

theorem polynomial_induction {P : MvPolynomial (Fin n) ℤ → Prop}
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hmul : ∀ (a : ℤ) f, P f → P ((a : MvPolynomial (Fin n) ℤ) * f))
    (hmono : ∀ α, P (monomialPoly α)) (f : MvPolynomial (Fin n) ℤ) : P f := by
  refine MvPolynomial.induction_on' f (fun u a => ?_) hadd
  rw [monomial_eq_intCast_mul]
  exact hmul a _ (hmono _)

theorem nsmul_valueFunctional [NeZero p] (f : MvPolynomial (Fin n) ℤ) :
    p ^ D.startExponent D.digitBound • D.valueFunctional p r f = 0 := by
  refine polynomial_induction
    (P := fun f => p ^ D.startExponent D.digitBound • D.valueFunctional p r f = 0)
    (fun f g hf hg => by rw [map_add, smul_add, hf, hg, add_zero])
    (fun a f hf => by rw [← zsmul_eq_mul, map_zsmul, smul_comm, hf, smul_zero])
    (fun α => ?_) f
  rw [valueFunctional_monomialPoly, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    map_zero]

theorem monomialPoly_mul_periodRelation (α : Fin n → ℕ) (i : Fin n) :
    monomialPoly α * periodRelation p e i = ∑ j ∈ range (p ^ e i),
      ((p ^ e i).choose (j + 1) : MvPolynomial (Fin n) ℤ) *
        monomialPoly (α + Pi.single i (j + 1)) := by
  rw [periodRelation, add_comm (1 : MvPolynomial (Fin n) ℤ), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomialPoly_add, monomialPoly_single]
  ring

theorem valueFunctional_mul_periodRelation (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r)
    (α : Fin n → ℕ) (i : Fin n) :
    D.valueFunctional p r (monomialPoly α * periodRelation p e i) = 0 := by
  rw [monomialPoly_mul_periodRelation, map_sum]
  have hterm : ∀ j ∈ range (p ^ e i), D.valueFunctional p r
      (((p ^ e i).choose (j + 1) : MvPolynomial (Fin n) ℤ) *
        monomialPoly (α + Pi.single i (j + 1))) =
      ZMod.toAddCircle (((((p ^ e i).choose (j + 1) : ℕ) : ℤ) *
        D.monomialValue p r (α + Pi.single i (j + 1)) : ℤ) :
          ZMod (p ^ D.startExponent D.digitBound)) := by
    intro j _
    rw [← nsmul_eq_mul, map_nsmul, valueFunctional_monomialPoly, ← map_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Int.cast_sum]
  have hdvd : ((p ^ D.startExponent D.digitBound : ℕ) : ℤ) ∣ ∑ j ∈ range (p ^ e i),
      (((p ^ e i).choose (j + 1) : ℕ) : ℤ) * D.monomialValue p r (α + Pi.single i (j + 1)) := by
    push_cast
    by_cases h : (∀ k, r k = 0 → α k = 0) ∧ 0 < r i
    · exact dvd_sum_monomialValue hp hD h.1 h.2
    · rw [Finset.sum_eq_zero]
      · exact dvd_zero _
      intro j _
      rw [monomialValue, ite_eq_right, mul_zero]
      intro hall
      apply h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := hall k hk
        rw [Pi.add_apply] at this
        omega
      · by_contra hri
        have := hall i (by omega)
        rw [Pi.add_apply, Pi.single_eq_same] at this
        omega
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd, map_zero]

theorem vanishesOnPeriodRelations_valueFunctional (hp : p.Prime) [NeZero p]
    (hD : D.Admissible p e r) : VanishesOnPeriodRelations p e (D.valueFunctional p r) := by
  intro i g
  refine polynomial_induction (P := fun g => D.valueFunctional p r (g * periodRelation p e i)
    = 0) (fun f g hf hg => by rw [add_mul, map_add, hf, hg, add_zero])
    (fun a f hf => by rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, hf, smul_zero])
    (fun α => valueFunctional_mul_periodRelation hp hD α i) g

theorem multiFwdDiff_rootMap_zero (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r)
    (α : Fin n → ℕ) :
    multiFwdDiff p e α (D.rootMap p e r) 0 =
      ZMod.toAddCircle ((D.monomialValue p r α : ℤ) : ZMod (p ^ D.startExponent D.digitBound)) := by
  rw [rootMap,
    multiFwdDiff_mapOfFunctional_zero hp.ne_zero (vanishesOnPeriodRelations_valueFunctional hp hD),
    valueFunctional_monomialPoly]

theorem rootMap_zero (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r) (hr : r ≠ 0) :
    D.rootMap p e r 0 = 0 := by
  have h := multiFwdDiff_rootMap_zero hp hD 0
  rw [multiFwdDiff_zero_index] at h
  rw [h]
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hr (funext h')
  rw [monomialValue_eq_zero_of_lt (α := 0) hp hD (i := i) (Nat.pos_of_ne_zero hi)
      (show (0 : Fin n → ℕ) i < r i from Nat.pos_of_ne_zero hi),
    Int.cast_zero, map_zero]

theorem nsmul_rootMap [NeZero p] : p ^ D.startExponent D.digitBound • D.rootMap p e r = 0 := by
  funext x
  exact nsmul_valueFunctional _

theorem hasDegreeAtMost_rootMap (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r) :
    HasDegreeAtMost (D.degree p r) (D.rootMap p e r) := by
  refine hasDegreeAtMost_mapOfFunctional hp.ne_zero
    (vanishesOnPeriodRelations_valueFunctional hp hD) fun α hα => ?_
  rw [valueFunctional_monomialPoly, monomialValue_eq_zero_of_degree_lt (α := α) hp hD (by omega),
    Int.cast_zero, map_zero]

theorem toAddCircle_pow_mul [NeZero p] {R : ℕ} (hR : 1 ≤ R) (y : ℤ) :
    ZMod.toAddCircle (((p : ℤ) ^ (R - 1) * y : ℤ) : ZMod (p ^ R)) =
      ZMod.toAddCircle ((y : ℤ) : ZMod p) := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
  congr 1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  push_cast
  rw [pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ hp0)]

theorem nsmul_toAddCircle (m : ℕ) {N : ℕ} [NeZero N] (z : ℤ) :
    m • ZMod.toAddCircle ((z : ℤ) : ZMod N) = ZMod.toAddCircle (((m : ℤ) * z : ℤ) : ZMod N) := by
  rw [← map_nsmul]
  congr 1
  simp [nsmul_eq_mul]

theorem nsmul_multiFwdDiff_rootMap_top (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r)
    {α : Fin n → ℕ} (hdeg : ∑ i, α i = D.degree p r) :
    p ^ D.startExponent 0 • multiFwdDiff p e α (D.rootMap p e r) 0 = 0 ∧
      p ^ (D.startExponent 0 - 1) • multiFwdDiff p e α (D.rootMap p e r) 0 =
        ZMod.toAddCircle (if D.InIndexSet p r α then (1 : ZMod p) else 0) := by
  obtain ⟨t, ht⟩ := monomialValue_top hp hD hdeg
  have hL := startExponent_digitBound hD
  have h1 := hD.one_le_startExponent
  rw [multiFwdDiff_rootMap_zero hp hD, ht]
  constructor
  · rw [nsmul_toAddCircle, hL]
    convert map_zero (ZMod.toAddCircle (N := p ^ (D.startExponent 0 + D.totalLift)))
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact ⟨(if D.InIndexSet p r α then 1 else 0) + p * t, by ring⟩
  · rw [nsmul_toAddCircle, hL]
    have h2 : ((↑(p ^ (D.startExponent 0 - 1) : ℕ) : ℤ) * ((p : ℤ) ^ D.totalLift *
        (if D.InIndexSet p r α then 1 else 0) + (p : ℤ) ^ (D.totalLift + 1) * t)) =
        (p : ℤ) ^ (D.startExponent 0 + D.totalLift - 1) *
          ((if D.InIndexSet p r α then 1 else 0) + p * t) := by
      push_cast
      rw [show D.startExponent 0 + D.totalLift - 1 = (D.startExponent 0 - 1) + D.totalLift by omega]
      ring
    rw [h2, toAddCircle_pow_mul (p := p) (R := D.startExponent 0 + D.totalLift) (by omega)]
    have h3 : (((if D.InIndexSet p r α then 1 else 0) + (p : ℤ) * t : ℤ) : ZMod p) =
        if D.InIndexSet p r α then (1 : ZMod p) else 0 := by
      split_ifs <;> simp
    rw [h3]

theorem nsmul_rootMap_eq (hp : p.Prime) [NeZero p] (hD : D.Admissible p e r)
    (hr : ∀ i, r i < p ^ e i) :
    p ^ (D.startExponent D.digitBound - 1) • D.rootMap p e r =
      ((-1 : ℤ) ^ D.totalLift) • binomialMap p e r := by
  have h1 : 1 ≤ D.startExponent D.digitBound :=
    le_trans hD.one_le_startExponent (startExponent_mono hD (Nat.zero_le _))
  rw [← sub_eq_zero, ← basisDiffsVanish_zero_iff (p := p) (e := e)]
  apply basisDiffsVanish_of_diffs hp.ne_zero
  intro α _
  have h2 : ((D.monomialValue p r α : ℤ) : ZMod p) =
      (-1) ^ D.totalLift * if α = r then 1 else 0 := monomialValue_zmod hp hD α
  have h3 : ((((p ^ (D.startExponent D.digitBound - 1) : ℕ) : ℤ) * D.monomialValue p r α : ℤ) :
      ZMod (p ^ D.startExponent D.digitBound)) =
      (((p : ℤ) ^ (D.startExponent D.digitBound - 1) * D.monomialValue p r α : ℤ) :
        ZMod (p ^ D.startExponent D.digitBound)) := by
    rw [Nat.cast_pow]
  rw [← multiFwdDiffHom_apply, map_sub, map_nsmul, map_zsmul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, multiFwdDiffHom_apply, multiFwdDiffHom_apply, multiFwdDiff_rootMap_zero hp hD,
    multiFwdDiff_binomialMap_zero hp hr, nsmul_toAddCircle, sub_eq_zero, h3,
    toAddCircle_pow_mul (p := p) h1, h2]
  split_ifs
  · rw [mul_one, ← map_zsmul, zsmul_eq_mul, mul_one]
    congr 1
    simp
  · rw [mul_zero, map_zero, smul_zero]

end LiftData

end B0103
