module

public import B0076.MixedCharpoly.Barrier
public import B0076.Stable.Transfer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace B0076

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder

noncomputable def mixedCharpoly {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (A : Fin m → Matrix n n ℂ) : ℂ[X] :=
  specializeVars (prodOneSubPderiv (List.finRange m) (detPoly 0 A)) 0

variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}

theorem evalAt_detPoly_translate {A : Fin m → Matrix n n ℂ} (hsum : ∑ i, A i = 1) (x : ℂ)
    (z : Fin m → ℂ) : evalAt (detPoly 0 A) 0 (fun k => z k + x) = evalAt (detPoly 0 A) x z := by
  rw [evalAt_detPoly, evalAt_detPoly]
  congr 1
  simp only [zero_smul, sub_zero, zero_add, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    hsum]
  abel

theorem evalAt_prodOneSubPderiv_translate {A : Fin m → Matrix n n ℂ} (hsum : ∑ i, A i = 1) (x : ℂ) :
    evalAt (prodOneSubPderiv (List.finRange m) (detPoly 0 A)) x 0 =
      evalAt (prodOneSubPderiv (List.finRange m) (detPoly 0 A)) 0 (fun _ => x) := by
  have h := evalAt_prodOneSubPderiv_eq_of_mem (F := detPoly 0 A) (G := detPoly 0 A) (fun _ => 0)
    (fun x z k => z k + x) id (List.finRange m) (fun _ _ x z s => by funext k; simp only [id]; ring)
    (fun x z => evalAt_detPoly_translate hsum x z) x 0
  rw [List.map_id] at h
  rw [← h]
  simp

theorem detPoly_restrictLine_eq {A : Fin m → Matrix n n ℂ} (hsum : ∑ i, A i = 1) {t : ℝ}
    (ht : 0 < t) (i : Fin m) :
    restrictLine (detPoly 0 A) 0 (fun _ => (t : ℂ)) (Pi.single i 1) =
      C ((t : ℂ) ^ Fintype.card n) *
        (det (1 + (X : ℂ[X]) • (A i).map C)).comp (C (t : ℂ)⁻¹ * X) := by
  refine Polynomial.funext fun s => ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [eval_restrictLine, evalAt_detPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    ← coe_evalRingHom, RingHom.map_det, ← det_smul]
  congr 1
  have e : ∑ k, ((t : ℂ) + s * (Pi.single i (1 : ℂ) : Fin m → ℂ) k) • A k =
      (t : ℂ) • (1 : Matrix n n ℂ) + s • A i := by
    simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [zero_smul, sub_zero, zero_add, e]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [RingHom.mapMatrix_apply, mul_add]
    field_simp
  · simp [RingHom.mapMatrix_apply, hab]
    field_simp

theorem barrier_detPoly {A : Fin m → Matrix n n ℂ} (hsum : ∑ i, A i = 1) {t : ℝ} (ht : 0 < t)
    (i : Fin m) : barrier (detPoly 0 A) i (fun _ => t) = (trace (A i)).re / t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : evalAt (MvPolynomial.pderiv i (detPoly 0 A)) 0 (fun _ => (t : ℂ)) =
      (t : ℂ) ^ Fintype.card n * (t : ℂ)⁻¹ * trace (A i) := by
    have := congrArg (fun p => (derivative p).eval 0) (detPoly_restrictLine_eq hsum ht i)
    simp only [derivative_restrictLine_single, eval_restrictLine, zero_mul, add_zero] at this
    rw [this, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, eval_mul,
      eval_mul, eval_C, eval_comp, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, eval_C, eval_mul, eval_C, eval_X, mul_zero,
      derivative_det_one_add_X_smul]
    ring
  have h2 : evalAt (detPoly 0 A) 0 (fun _ => (t : ℂ)) = (t : ℂ) ^ Fintype.card n := by
    have := congrArg (fun p => p.eval 0) (detPoly_restrictLine_eq hsum ht i)
    simp only [eval_restrictLine, zero_mul, add_zero] at this
    rw [this, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, mul_zero, ← coe_evalRingHom,
      RingHom.map_det]
    have e : (evalRingHom (0 : ℂ)).mapMatrix (1 + (X : ℂ[X]) • (A i).map C) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [RingHom.mapMatrix_apply]
      · simp [RingHom.mapMatrix_apply, hab]
    rw [e, det_one, mul_one]
  rw [barrier, h1, h2]
  have htn : (t : ℂ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ ht0
  rw [show (t : ℂ) ^ Fintype.card n * (t : ℂ)⁻¹ * trace (A i) / (t : ℂ) ^ Fintype.card n =
    trace (A i) / (t : ℂ) by field_simp]
  rw [show (t : ℂ) = ((t : ℝ) : ℂ) from rfl, Complex.div_ofReal_re]

theorem isAboveRoots_detPoly {A : Fin m → Matrix n n ℂ} (hA : ∀ i, (A i).PosSemidef)
    (hsum : ∑ i, A i = 1) {t : ℝ} (ht : 0 < t) : IsAboveRoots (detPoly 0 A) (fun _ => t) := by
  intro w hw
  rw [evalAt_detPoly]
  have e : (0 : ℂ) • (1 : Matrix n n ℂ) - 0 +
      ∑ k, ((((fun _ => t) + w : Fin m → ℝ) k : ℝ) : ℂ) • A k =
      (t : ℂ) • (1 : Matrix n n ℂ) + ∑ k, (w k : ℂ) • A k := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, hsum, zero_smul, sub_zero, zero_add]
  rw [e]
  have hpd : ((t : ℂ) • (1 : Matrix n n ℂ) + ∑ k, (w k : ℂ) • A k).PosDef :=
    (PosDef.one.smul (Complex.zero_lt_real.mpr ht)).add_posSemidef
      (posSemidef_sum _ fun k _ => (hA k).smul (Complex.zero_le_real.mpr (hw k)))
  have := (Complex.lt_def.mp hpd.det_pos).1
  simpa using this

theorem isAboveRoots_prodOneSubPderiv {A : Fin m → Matrix n n ℂ} (hA : ∀ i, (A i).PosSemidef)
    (hsum : ∑ i, A i = 1) {ε : ℝ} (htr : ∀ i, (A i).trace.re ≤ ε) (hε : 0 < ε) :
    IsAboveRoots (prodOneSubPderiv (List.finRange m) (detPoly 0 A))
      (fun _ => (1 + Real.sqrt ε) ^ 2) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hss : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have ht : 0 < ε + Real.sqrt ε := by linarith
  have hδ : 1 < 1 + Real.sqrt ε := by linarith
  have hD := isStable_detPoly (B := A) isHermitian_zero hA
  have hDr := isRealMvPolynomial_detPoly (B := A) isHermitian_zero fun i => (hA i).isHermitian
  have hval : ε / (ε + Real.sqrt ε) = 1 - 1 / (1 + Real.sqrt ε) := by
    field_simp
    nlinarith
  have key : ∀ L : List (Fin m), L.Nodup →
      IsAboveRoots (prodOneSubPderiv L (detPoly 0 A))
        (fun k => ε + Real.sqrt ε + if k ∈ L then 1 + Real.sqrt ε else 0) ∧
      ∀ i, i ∉ L → barrier (prodOneSubPderiv L (detPoly 0 A)) i
        (fun k => ε + Real.sqrt ε + if k ∈ L then 1 + Real.sqrt ε else 0) ≤
          ε / (ε + Real.sqrt ε) := by
    intro L hL
    induction L with
    | nil =>
      simp only [List.not_mem_nil, ite_false, add_zero,
        show prodOneSubPderiv [] (detPoly 0 A) = detPoly 0 A from rfl]
      refine ⟨isAboveRoots_detPoly hA hsum ht, fun i _ => ?_⟩
      rw [barrier_detPoly hsum ht]
      exact div_le_div_of_nonneg_right (htr i) ht.le
    | cons j L ih =>
      obtain ⟨hjL, hL'⟩ := List.nodup_cons.mp hL
      obtain ⟨hab, hbar⟩ := ih hL'
      have hst := hD.prodOneSubPderiv L
      have hre := hDr.prodOneSubPderiv L
      obtain ⟨hab', hbar'⟩ := hab.sub_pderiv hst hre j hδ
        ((hbar j hjL).trans_eq hval)
      have e : (fun k => ε + Real.sqrt ε + if k ∈ L then 1 + Real.sqrt ε else 0) +
          (1 + Real.sqrt ε) • Pi.single j (1 : ℝ) =
          fun k => ε + Real.sqrt ε + if k ∈ j :: L then 1 + Real.sqrt ε else 0 := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp [hjL]
        · simp [hk]
      rw [prodOneSubPderiv_cons, ← e]
      refine ⟨hab', fun i hi => ?_⟩
      have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
      have hiL : i ∉ L := fun h => hi (List.mem_cons_of_mem j h)
      exact (hbar' i hij).trans (hbar i hiL)
  have hfin := (key (List.finRange m) (List.nodup_finRange m)).1
  have e : (fun k : Fin m => ε + Real.sqrt ε +
      if k ∈ List.finRange m then 1 + Real.sqrt ε else 0) = fun _ => (1 + Real.sqrt ε) ^ 2 := by
    funext k
    simp only [List.mem_finRange, ite_true]
    nlinarith
  rwa [e] at hfin

theorem mixedCharpoly_roots_le (n : Type) [Fintype n] [DecidableEq n] (m : ℕ) (ε : ℝ)
    (A : Fin m → Matrix n n ℂ) (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = 1)
    (htr : ∀ i, (A i).trace.re ≤ ε) (w : ℂ) (hw : (mixedCharpoly A).IsRoot w) :
    w.im = 0 ∧ w.re ≤ (1 + Real.sqrt ε) ^ 2 := by
  have hQs := (isStable_detPoly (B := A) isHermitian_zero hA).prodOneSubPderiv
    (List.finRange m)
  have hQr := (isRealMvPolynomial_detPoly (B := A) isHermitian_zero
    fun i => (hA i).isHermitian).prodOneSubPderiv (List.finRange m)
  rw [mixedCharpoly] at hw
  have hw' : evalAt (prodOneSubPderiv (List.finRange m) (detPoly 0 A)) w 0 = 0 := by
    rw [← eval_specializeVars]
    exact hw
  have hreal : IsRealPolynomial (specializeVars (prodOneSubPderiv (List.finRange m)
      (detPoly 0 A)) 0) := by
    have := hQr.specializeVars 0
    rwa [ofReal_zero_fun] at this
  have him : w.im = 0 := by
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hc : evalAt (prodOneSubPderiv (List.finRange m) (detPoly 0 A)) (conj w) 0 = 0 := by
        rw [← eval_specializeVars, hreal.eval_conj, hw.eq_zero, map_zero]
      exact absurd hc (hQs _ 0 (by simpa using h) fun _ => le_rfl)
    · exact h
    · exact absurd hw' (hQs w 0 h fun _ => le_rfl)
  refine ⟨him, ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    have h1 : detPoly (0 : Matrix n n ℂ) A = 1 := det_isEmpty
    have h2 : ∀ L : List (Fin m), prodOneSubPderiv L (1 : MvPolynomial (Fin m) ℂ[X]) = 1 := by
      intro L
      induction L with
      | nil => rfl
      | cons j L ih => rw [prodOneSubPderiv_cons, ih, MvPolynomial.pderiv_one, sub_zero]
    rw [h1, h2] at hw'
    simp [evalAt] at hw'
  have hε : 0 < ε := by
    have htrace : ∑ i, (A i).trace.re = Fintype.card n := by
      rw [← Complex.re_sum, ← trace_sum, hsum, trace_one]
      simp
    have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    by_contra hle
    rw [not_lt] at hle
    have : ∑ i, (A i).trace.re ≤ 0 :=
      Finset.sum_nonpos fun i _ => (htr i).trans hle
    linarith
  by_contra hgt
  rw [not_le] at hgt
  have habove := isAboveRoots_prodOneSubPderiv hA hsum htr hε
  have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have hpos := habove (fun _ => w.re - (1 + Real.sqrt ε) ^ 2) fun _ => by linarith
  rw [hwr, evalAt_prodOneSubPderiv_translate hsum] at hw'
  have e : (fun k : Fin m => ((((fun _ => (1 + Real.sqrt ε) ^ 2) +
      fun _ => w.re - (1 + Real.sqrt ε) ^ 2 : Fin m → ℝ) k : ℝ) : ℂ)) =
      fun _ => ((w.re : ℝ) : ℂ) := by
    funext k
    simp
  rw [e, hw', Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end B0076
