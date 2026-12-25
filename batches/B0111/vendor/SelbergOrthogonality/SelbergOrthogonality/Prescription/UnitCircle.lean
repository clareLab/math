module

public import SelbergDefinitions.Prescription.UnitCircle
public import SelbergDefinitions.Statement.Main
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped PowerSeries

namespace Selberg.Prescription

structure UnitPoly (P : ℂ[X]) : Prop where
  coeff_zero : P.coeff 0 = 1
  unit_root : ∀ z, P.IsRoot z → ‖z‖ = 1

theorem UnitPoly.ne_zero {P : ℂ[X]} (hP : UnitPoly P) : P ≠ 0 := by
  intro h
  have hc := hP.coeff_zero
  simp [h] at hc

@[simp] theorem linearFactors_coeff_zero (α : List ℂ) : (linearFactors α).coeff 0 = 1 := by
  induction α with
  | nil => simp [linearFactors]
  | cons a α ih =>
    change ((1 - C a * X) * linearFactors α).coeff 0 = 1
    simp [ih, coeff_one]

theorem linearFactors_cons (a : ℂ) (α : List ℂ) :
    linearFactors (a :: α) = (1 - C a * X) * linearFactors α := rfl

private theorem normalized_root_product (α : List ℂ) (hα : ∀ a ∈ α, a ≠ 0) :
    (α.map fun a => X - C a).prod =
      C ((α.map fun a => -a).prod) * linearFactors (α.map Inv.inv) := by
  induction α with
  | nil => simp [linearFactors]
  | cons a α ih =>
    have ha := hα a (by simp)
    have he : X - C a = C (-a) * (1 - C a⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
      simp
      ring
    simp only [List.map_cons, List.prod_cons, linearFactors] at *
    rw [ih (fun b hb => hα b (List.mem_cons_of_mem _ hb)), he, map_mul]
    ring

theorem UnitPoly.factorization {P : ℂ[X]} (hP : UnitPoly P) :
    ∃ α : List ℂ, α.length = P.natDegree ∧ (∀ a ∈ α, ‖a‖ = 1) ∧ P = linearFactors α := by
  let roots := P.roots.toList
  have hmem (a : ℂ) (ha : a ∈ roots) : ‖a‖ = 1 :=
    hP.unit_root a ((Polynomial.mem_roots hP.ne_zero).mp (by simpa [roots] using ha))
  have hnz (a : ℂ) (ha : a ∈ roots) : a ≠ 0 := by
    intro h
    simpa [h] using hmem a ha
  have hsplit := IsAlgClosed.splits P
  have hprod : P = C P.leadingCoeff * (roots.map fun a => X - C a).prod := by
    simpa [roots] using hsplit.eq_prod_roots
  rw [normalized_root_product roots hnz, ← mul_assoc, ← C_mul] at hprod
  refine ⟨roots.map Inv.inv, by simpa [roots] using hsplit.natDegree_eq_card_roots.symm, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [norm_inv, hmem b hb, inv_one]
  · have hzero := hP.coeff_zero
    rw [coeff_zero_eq_eval_zero] at hzero
    have he (xs : List ℂ) : (linearFactors xs).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, linearFactors_coeff_zero]
    have hc := congrArg (eval 0) hprod
    simp only [eval_mul, eval_C, he, mul_one] at hc
    rw [← hc, hzero, map_one, one_mul] at hprod
    exact hprod

def geometricFactor (a : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => a ^ n

theorem geometricFactor_mul (a : ℂ) :
    geometricFactor a * ((1 - C a * X : ℂ[X]) : ℂ⟦X⟧) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geometricFactor, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, mul_sub, mul_one, ← mul_assoc, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_mul_X_pow']
    simp [geometricFactor, pow_succ', mul_comm]

def inverseFactors (α : List ℂ) : ℂ⟦X⟧ :=
  (α.map geometricFactor).prod

theorem inverseFactors_mul (α : List ℂ) :
    inverseFactors α * (linearFactors α : ℂ⟦X⟧) = 1 := by
  induction α with
  | nil => simp [inverseFactors, linearFactors]
  | cons a α ih =>
    change (geometricFactor a * inverseFactors α) *
      (((1 - C a * X) * linearFactors α : ℂ[X]) : ℂ⟦X⟧) = 1
    rw [Polynomial.coe_mul, mul_mul_mul_comm, geometricFactor_mul, ih, mul_one]

theorem inv_eq_of_mul_eq_one {f g : ℂ⟦X⟧} (h : g * f = 1) : f⁻¹ = g := by
  have hc : PowerSeries.constantCoeff f ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  calc f⁻¹ = (g * f) * f⁻¹ := by rw [h, one_mul]
    _ = g := by rw [mul_assoc, PowerSeries.mul_inv_cancel f hc, mul_one]

theorem inv_linearFactors (α : List ℂ) :
    ((linearFactors α : ℂ[X]) : ℂ⟦X⟧)⁻¹ = inverseFactors α :=
  inv_eq_of_mul_eq_one (inverseFactors_mul α)

theorem inverseFactors_bound (α : List ℂ) (hα : ∀ a ∈ α, ‖a‖ = 1) (n : ℕ) :
    ‖PowerSeries.coeff n (inverseFactors α)‖ ≤ (α.length.multichoose n : ℝ) := by
  induction α generalizing n with
  | nil =>
    cases n <;> simp [inverseFactors]
  | cons a α ih =>
    have ha := hα a (by simp)
    have hα' (b : ℂ) (hb : b ∈ α) := hα b (List.mem_cons_of_mem _ hb)
    change ‖PowerSeries.coeff n (geometricFactor a * inverseFactors α)‖ ≤ _
    rw [PowerSeries.coeff_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ ij ∈ antidiagonal n, (α.length.multichoose ij.2 : ℝ) := by
        apply sum_le_sum
        intro ij _
        simpa [norm_mul, geometricFactor, norm_pow, ha] using ih hα' ij.2
      _ = _ := by
        rw [← Nat.sum_antidiagonal_swap]
        change (∑ ij ∈ antidiagonal n, (α.length.multichoose ij.1 : ℝ)) = _
        rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (α.length.multichoose i : ℝ))]
        rw [← Nat.cast_sum, Nat.sum_range_multichoose]
        simp only [List.length_cons, Nat.multichoose_eq]
        rw [show α.length + 1 + n - 1 = n + α.length by omega,
          Nat.choose_symm_of_eq_add (add_comm n α.length)]

theorem UnitPoly.inverse_bound {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖PowerSeries.coeff n ((P : ℂ⟦X⟧)⁻¹)‖ ≤ (P.natDegree.multichoose n : ℝ) := by
  obtain ⟨α, hn, hu, he⟩ := hP.factorization
  subst he
  rw [inv_linearFactors, ← hn]
  exact inverseFactors_bound α hu n

theorem linearFactors_coeff_bound (α : List ℂ) (hα : ∀ a ∈ α, ‖a‖ = 1) (n : ℕ) :
    ‖(linearFactors α).coeff n‖ ≤ (α.length.choose n : ℝ) := by
  induction α generalizing n with
  | nil =>
    cases n <;> simp [linearFactors, coeff_one]
  | cons a α ih =>
    have ha := hα a (by simp)
    have hα' (b : ℂ) (hb : b ∈ α) := hα b (List.mem_cons_of_mem _ hb)
    cases n with
    | zero => simp
    | succ n =>
      change ‖((1 - C a * X) * linearFactors α).coeff (n+1)‖ ≤ _
      rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul,
        mul_comm X (linearFactors α), coeff_mul_X]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, ha, one_mul, List.length_cons, Nat.choose_succ_succ, Nat.cast_add]
      simpa [add_comm] using add_le_add (ih hα' n.succ) (ih hα' n)

theorem UnitPoly.coeff_bound {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖P.coeff n‖ ≤ (P.natDegree.choose n : ℝ) := by
  obtain ⟨α, hn, hu, he⟩ := hP.factorization
  rw [← hn, he]
  exact linearFactors_coeff_bound α hu n

theorem UnitPoly.coeff_le_two_pow {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖P.coeff n‖ ≤ 2 ^ P.natDegree :=
  (hP.coeff_bound n).trans (by exact_mod_cast Nat.choose_le_two_pow _ _)

theorem UnitPoly.mul {P Q : ℂ[X]} (hP : UnitPoly P) (hQ : UnitPoly Q) : UnitPoly (P * Q) := by
  refine ⟨by rw [mul_coeff_zero, hP.coeff_zero, hQ.coeff_zero, one_mul], ?_⟩
  intro z hz
  change (P * Q).eval z = 0 at hz
  rw [eval_mul, mul_eq_zero] at hz
  exact hz.elim (hP.unit_root z) (hQ.unit_root z)

theorem norm_inv_sub_le {P Q : ℂ[X]} (hP : UnitPoly P) (hQ : UnitPoly Q) {K : ℝ}
    (hK : ∀ j, ‖Q.coeff j - P.coeff j‖ ≤ K) (n : ℕ) :
    ‖PowerSeries.coeff n ((P : ℂ⟦X⟧)⁻¹) - PowerSeries.coeff n ((Q : ℂ⟦X⟧)⁻¹)‖ ≤
      K * ((P.natDegree + Q.natDegree + 1).multichoose n : ℝ) := by
  let U : ℂ⟦X⟧ := P
  let V : ℂ⟦X⟧ := Q
  have hU : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel U (by simp [U, hP.coeff_zero])
  have hV : V⁻¹ * V = 1 := PowerSeries.inv_mul_cancel V (by simp [V, hQ.coeff_zero])
  have hPQ := hP.mul hQ
  have hUV : U * V * (U * V)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    change PowerSeries.constantCoeff ((P : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)) ≠ 0
    rw [← Polynomial.coe_mul]
    simp [hP.coeff_zero, hQ.coeff_zero])
  have hdelta : U⁻¹ - V⁻¹ = (V-U) * (U*V)⁻¹ := by
    calc
      _ = ((U⁻¹ - V⁻¹) * (U*V)) * (U*V)⁻¹ := by rw [mul_assoc, hUV, mul_one]
      _ = _ := by
        rw [sub_mul, ← mul_assoc (U⁻¹) U V, mul_comm U V, ← mul_assoc (V⁻¹) V U,
          hU, hV, one_mul, one_mul]
  have hcoeff : PowerSeries.coeff n U⁻¹ - PowerSeries.coeff n V⁻¹ =
      ∑ ij ∈ antidiagonal n, (Q.coeff ij.1 - P.coeff ij.1) *
        PowerSeries.coeff ij.2 (((P * Q : ℂ[X]) : ℂ⟦X⟧)⁻¹) := by
    rw [← map_sub, hdelta, PowerSeries.coeff_mul]
    simp only [U, V, ← Polynomial.coe_mul, map_sub, Polynomial.coeff_coe]
  let D := P.natDegree + Q.natDegree
  have hdeg : (P * Q).natDegree = D := natDegree_mul hP.ne_zero hQ.ne_zero
  change ‖PowerSeries.coeff n U⁻¹ - PowerSeries.coeff n V⁻¹‖ ≤ _
  rw [hcoeff]
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, K * (D.multichoose ij.2 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun ij _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hK ij.1) (by simpa only [hdeg] using hPQ.inverse_bound ij.2)
        (norm_nonneg _) ((norm_nonneg _).trans (hK 0))
    _ = _ := by
      rw [← mul_sum, ← Nat.sum_antidiagonal_swap]
      change K * (∑ ij ∈ antidiagonal n, (D.multichoose ij.1 : ℝ)) =
        K * ((D+1).multichoose n : ℝ)
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (D.multichoose i : ℝ)),
        ← Nat.cast_sum, Nat.sum_range_multichoose]
      simp only [Nat.multichoose_eq]
      rw [show D + 1 + n - 1 = n + D by omega, Nat.choose_symm_of_eq_add (add_comm n D)]

def logFactors (α : List ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else -((α.map fun a => a ^ n).sum) / n

theorem logFactors_cons (a : ℂ) (α : List ℂ) :
    logFactors (a :: α) = logFactors [a] + logFactors α := by
  ext n
  simp only [logFactors, PowerSeries.coeff_mk, map_add, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, add_zero]
  split_ifs <;> ring

theorem derivative_logFactors_single (a : ℂ) :
    d⁄dX (logFactors [a]) = PowerSeries.C (-a) * geometricFactor a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [logFactors, geometricFactor, PowerSeries.coeff_mk, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Nat.succ_ne_zero, ite_false]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_succ]
  field_simp
  ring

theorem derivative_logFactors_mul (α : List ℂ) :
    d⁄dX (logFactors α) * (linearFactors α : ℂ⟦X⟧) = d⁄dX (linearFactors α : ℂ⟦X⟧) := by
  induction α with
  | nil =>
    have h0 : logFactors [] = 0 := by ext n; simp [logFactors]
    simp [h0, linearFactors]
  | cons a α ih =>
    rw [logFactors_cons, linearFactors_cons, Polynomial.coe_mul, map_add, Derivation.leibniz,
      derivative_logFactors_single]
    have hg := geometricFactor_mul a
    have hd : d⁄dX (((1 - C a * X : ℂ[X]) : ℂ⟦X⟧)) = PowerSeries.C (-a) := by
      rw [PowerSeries.derivative_coe]
      simp
    rw [hd]
    simp only [smul_eq_mul]
    calc (PowerSeries.C (-a) * geometricFactor a + d⁄dX (logFactors α)) *
          ((((1 - C a * X : ℂ[X])) : ℂ⟦X⟧) * (linearFactors α : ℂ⟦X⟧))
        = PowerSeries.C (-a) * (geometricFactor a * (((1 - C a * X : ℂ[X])) : ℂ⟦X⟧)) *
            (linearFactors α : ℂ⟦X⟧) +
          (d⁄dX (logFactors α) * (linearFactors α : ℂ⟦X⟧)) *
            (((1 - C a * X : ℂ[X])) : ℂ⟦X⟧) := by ring
      _ = _ := by rw [hg, ih]; ring

theorem derivative_logOf_mul {f : ℂ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    d⁄dX (PowerSeries.logOf f) * f = d⁄dX f := by
  have hg : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hg]
  have hkey := congrArg (PowerSeries.subst (f - 1)) (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
  rw [PowerSeries.subst_mul hg, PowerSeries.subst_add hg, PowerSeries.subst_X hg] at hkey
  have h1 : PowerSeries.subst (f - 1) (1 : ℂ⟦X⟧) = (1 : ℂ⟦X⟧) := by
    rw [← PowerSeries.coe_substAlgHom hg, map_one]
  rw [h1] at hkey
  rw [show (1 : ℂ⟦X⟧) + (f - 1) = f by ring] at hkey
  have hd : d⁄dX (f - 1) = d⁄dX f := by
    rw [map_sub, show (1 : ℂ⟦X⟧) = PowerSeries.C (1 : ℂ) by simp, PowerSeries.derivative_C,
      sub_zero]
  rw [hd]
  calc PowerSeries.subst (f - 1) (d⁄dX (PowerSeries.log ℂ)) * d⁄dX f * f
      = (PowerSeries.subst (f - 1) (d⁄dX (PowerSeries.log ℂ)) * f) * d⁄dX f := by ring
    _ = d⁄dX f := by rw [hkey, one_mul]

theorem logSeries_eq_logOf {f : ℂ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    logSeries f = PowerSeries.logOf f := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [logSeries, PowerSeries.coeff_mk, ite_true, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.constantCoeff_logOf hf).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hu : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel _ (by rw [hf]; exact one_ne_zero)
    have hd : d⁄dX (PowerSeries.logOf f) = f⁻¹ * d⁄dX f := by
      rw [← derivative_logOf_mul hf, mul_comm f⁻¹, mul_assoc, mul_comm f, hu, mul_one]
    simp only [logSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      ← hd, PowerSeries.coeff_derivative]
    have : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    field_simp

theorem logOf_linearFactors (α : List ℂ) :
    PowerSeries.logOf (linearFactors α : ℂ⟦X⟧) = logFactors α := by
  have hc : PowerSeries.constantCoeff (linearFactors α : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      linearFactors_coeff_zero]
  have hu : (linearFactors α : ℂ⟦X⟧)⁻¹ * (linearFactors α : ℂ⟦X⟧) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero)
  apply PowerSeries.derivative.ext
  · have h1 := derivative_logOf_mul hc
    have h2 := derivative_logFactors_mul α
    calc d⁄dX (PowerSeries.logOf (linearFactors α : ℂ⟦X⟧))
        = d⁄dX (PowerSeries.logOf (linearFactors α : ℂ⟦X⟧)) * (linearFactors α : ℂ⟦X⟧) *
            (linearFactors α : ℂ⟦X⟧)⁻¹ := by
          rw [mul_assoc, mul_comm (linearFactors α : ℂ⟦X⟧), hu, mul_one]
      _ = d⁄dX (logFactors α) * (linearFactors α : ℂ⟦X⟧) * (linearFactors α : ℂ⟦X⟧)⁻¹ := by
          rw [h1, h2]
      _ = d⁄dX (logFactors α) := by
          rw [mul_assoc, mul_comm (linearFactors α : ℂ⟦X⟧), hu, mul_one]
  · rw [PowerSeries.constantCoeff_logOf hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [logFactors]

theorem logFactors_bound (α : List ℂ) (hα : ∀ a ∈ α, ‖a‖ = 1) (n : ℕ) :
    ‖PowerSeries.coeff n (logFactors α)‖ ≤ α.length := by
  simp only [logFactors, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [norm_div, norm_neg, Complex.norm_natCast]
    have hs : ‖(α.map fun a => a ^ n).sum‖ ≤ α.length := by
      clear hn hn'
      induction α with
      | nil => simp
      | cons a α ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, hα a (by simp), one_pow, add_comm]
        exact add_le_add_left (ih fun b hb => hα b (List.mem_cons_of_mem _ hb)) 1
    calc _ ≤ ‖(α.map fun a => a ^ n).sum‖ := div_le_self (norm_nonneg _) hn'
      _ ≤ _ := hs

theorem UnitPoly.logOf_bound {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.logOf (P : ℂ⟦X⟧))‖ ≤ P.natDegree := by
  obtain ⟨α, hn, hu, he⟩ := hP.factorization
  subst he
  rw [logOf_linearFactors, ← hn]
  exact logFactors_bound α hu n

end Selberg.Prescription
