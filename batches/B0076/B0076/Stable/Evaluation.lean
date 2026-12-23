module

public import B0076.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace B0076

open Polynomial
open scoped ComplexConjugate

variable {σ : Type}

noncomputable def evalAt (Q : MvPolynomial σ ℂ[X]) (x : ℂ) (z : σ → ℂ) : ℂ :=
  MvPolynomial.eval₂Hom (evalRingHom x) z Q

noncomputable def restrictLine (Q : MvPolynomial σ ℂ[X]) (x : ℂ) (y v : σ → ℂ) : ℂ[X] :=
  MvPolynomial.eval₂Hom (C.comp (evalRingHom x)) (fun i => C (y i) + C (v i) * X) Q

noncomputable def specializeVars (Q : MvPolynomial σ ℂ[X]) (z : σ → ℂ) : ℂ[X] :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ[X]) (fun i => C (z i)) Q

def IsRealMvPolynomial (Q : MvPolynomial σ ℂ[X]) : Prop :=
  MvPolynomial.map (mapRingHom (starRingEnd ℂ)) Q = Q

theorem ofReal_zero_fun : (fun k => (((0 : σ → ℝ) k : ℝ) : ℂ)) = 0 := by
  funext k
  simp

theorem evalAt_sub (P Q : MvPolynomial σ ℂ[X]) (x : ℂ) (z : σ → ℂ) :
    evalAt (P - Q) x z = evalAt P x z - evalAt Q x z := map_sub _ _ _

theorem eval_restrictLine (Q : MvPolynomial σ ℂ[X]) (x : ℂ) (y v : σ → ℂ) (s : ℂ) :
    (restrictLine Q x y v).eval s = evalAt Q x (fun i => y i + s * v i) := by
  have h := MvPolynomial.eval₂_comp_left (evalRingHom s) (C.comp (evalRingHom x))
    (fun i => C (y i) + C (v i) * X) Q
  rw [coe_evalRingHom] at h
  rw [restrictLine, evalAt, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, h]
  congr 1
  · exact RingHom.ext fun p => by
      rw [RingHom.comp_apply, RingHom.comp_apply, coe_evalRingHom, coe_evalRingHom, eval_C]
  · funext i
    rw [Function.comp_apply, eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm]

theorem eval_specializeVars (Q : MvPolynomial σ ℂ[X]) (z : σ → ℂ) (x : ℂ) :
    (specializeVars Q z).eval x = evalAt Q x z := by
  have h := MvPolynomial.eval₂_comp_left (evalRingHom x) (RingHom.id ℂ[X]) (fun i => C (z i)) Q
  rw [coe_evalRingHom] at h
  rw [specializeVars, evalAt, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, h]
  congr 1
  funext i
  simp

theorem derivative_restrictLine [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℂ[X]) (x : ℂ)
    (y v : σ → ℂ) : derivative (restrictLine Q x y v) =
      ∑ i, v i • restrictLine (MvPolynomial.pderiv i Q) x y v := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq =>
    simp only [restrictLine, map_add, smul_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    rw [restrictLine, map_mul, MvPolynomial.eval₂Hom_X', derivative_mul, ← restrictLine, hp,
      derivative_add, derivative_C, zero_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, Finset.sum_mul]
    have e1 : ∀ i, restrictLine (MvPolynomial.pderiv i (p * MvPolynomial.X j)) x y v =
        restrictLine (MvPolynomial.pderiv i p) x y v * (C (y j) + C (v j) * X) +
          restrictLine p x y v * (if i = j then 1 else 0) := by
      intro i
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, restrictLine, map_add, map_mul,
        map_mul, MvPolynomial.eval₂Hom_X', ← restrictLine, ← restrictLine]
      congr 2
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Ne.symm hij, hij]
    simp only [e1, smul_add, Finset.sum_add_distrib, smul_mul_assoc, mul_ite, mul_one, mul_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Polynomial.smul_eq_C_mul (v j), mul_comm (restrictLine p x y v)]

theorem derivative_restrictLine_single [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℂ[X])
    (x : ℂ) (y : σ → ℂ) (j : σ) :
    derivative (restrictLine Q x y (Pi.single j 1)) =
      restrictLine (MvPolynomial.pderiv j Q) x y (Pi.single j 1) := by
  rw [derivative_restrictLine, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

noncomputable def prodOneSubPderiv (L : List σ) (Q : MvPolynomial σ ℂ[X]) : MvPolynomial σ ℂ[X] :=
  L.foldr (fun i p => p - MvPolynomial.pderiv i p) Q

theorem prodOneSubPderiv_cons (i : σ) (L : List σ) (Q : MvPolynomial σ ℂ[X]) :
    prodOneSubPderiv (i :: L) Q =
      prodOneSubPderiv L Q - MvPolynomial.pderiv i (prodOneSubPderiv L Q) := rfl

theorem conj_evalAt (Q : MvPolynomial σ ℂ[X]) (x : ℂ) (z : σ → ℂ) :
    conj (evalAt Q x z) =
      evalAt (MvPolynomial.map (mapRingHom (starRingEnd ℂ)) Q) (conj x) (fun i => conj (z i)) := by
  rw [evalAt, evalAt, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [eval_map_apply]

theorem IsRealMvPolynomial.conj_evalAt {Q : MvPolynomial σ ℂ[X]} (hQ : IsRealMvPolynomial Q)
    (x : ℂ) (z : σ → ℂ) : conj (evalAt Q x z) = evalAt Q (conj x) (fun i => conj (z i)) := by
  rw [B0076.conj_evalAt, hQ]

theorem IsRealMvPolynomial.restrictLine {Q : MvPolynomial σ ℂ[X]} (hQ : IsRealMvPolynomial Q)
    (x : ℝ) (y v : σ → ℝ) :
    IsRealPolynomial (restrictLine Q (x : ℂ) (fun i => (y i : ℂ)) (fun i => (v i : ℂ))) := by
  refine Polynomial.funext fun s => ?_
  have e : s = conj (conj s) := (Complex.conj_conj s).symm
  rw [e, eval_map_apply, eval_restrictLine, eval_restrictLine, hQ.conj_evalAt]
  simp

theorem IsRealMvPolynomial.specializeVars {Q : MvPolynomial σ ℂ[X]} (hQ : IsRealMvPolynomial Q)
    (z : σ → ℝ) : IsRealPolynomial (specializeVars Q (fun i => (z i : ℂ))) := by
  refine Polynomial.funext fun s => ?_
  have e : s = conj (conj s) := (Complex.conj_conj s).symm
  rw [e, eval_map_apply, eval_specializeVars, eval_specializeVars, hQ.conj_evalAt]
  simp

theorem IsRealMvPolynomial.sub {P Q : MvPolynomial σ ℂ[X]} (hP : IsRealMvPolynomial P)
    (hQ : IsRealMvPolynomial Q) : IsRealMvPolynomial (P - Q) := by
  rw [IsRealMvPolynomial, map_sub, hP, hQ]

theorem IsRealMvPolynomial.pderiv {Q : MvPolynomial σ ℂ[X]} (hQ : IsRealMvPolynomial Q) (i : σ) :
    IsRealMvPolynomial (MvPolynomial.pderiv i Q) := by
  rw [IsRealMvPolynomial, ← MvPolynomial.pderiv_map, hQ]

theorem IsRealMvPolynomial.prodOneSubPderiv {Q : MvPolynomial σ ℂ[X]}
    (hQ : IsRealMvPolynomial Q) (L : List σ) : IsRealMvPolynomial (prodOneSubPderiv L Q) := by
  induction L with
  | nil => exact hQ
  | cons i L ih =>
    rw [prodOneSubPderiv_cons]
    exact ih.sub (ih.pderiv i)

end B0076
