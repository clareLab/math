module

public import B0180.Algorithm.ReductionCost
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B Q base : ℕ} {F : State → Prop}

structure RadiusInput (d B Q base : ℕ) (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  pow : ∀ σ, F σ → σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ)
  tau : ∀ σ, F σ → σ.arrays 1 30 = B0180.tau d
  bound : ∀ σ, F σ → σ.arrays 1 114 = B
  vars : ∀ k, k = 110 ∨ k = 112 ∨ k = 113 ∨ k = 115 ∨ k = 117 → VarStable F k

def reductionConstants : Command :=
  .seq (mulPower 112 117 1 2 (inputDim * inputDim + 1))
    (.seq (.assign 112 (.var 112 * (.var 30 + .var 12 + .var 12 * .var 30)))
      (.assign 113 (1 + .var 12 * .var 112)))

def strideCommand : Command :=
  .seq (mulPower 110 117 (.var 114) (.var 113) inputDim)
    (mulPower 115 117 1 (radix (.var 110)) inputDim)

def ReductionFactors (F : State → Prop) (d : ℕ) (σ : State) : Prop :=
  (F σ ∧ σ.arrays 1 112 = kX d 1) ∧ σ.arrays 1 113 = reductionFactor d

theorem triple_reductionConstants (hf : RadiusInput d B Q base F)
    (hd : 1 ≤ d) (hb : 1 ≤ B) (hq : ReductionSizes d B Q) :
    Triple Q base reductionConstants F (ReductionFactors F d) (500 + (d * d + 1) * 110) := by
  have hdQ := hq.dim
  have hfac : reductionFactor d ≤ Q := by
    have hr := hq.radius
    unfold reductionRadius at hr
    rw [Nat.sub_zero] at hr
    have hl := Nat.pow_le_pow_right (reductionFactor_pos d) hd
    rw [pow_one] at hl
    exact hl.trans ((Nat.le_mul_of_pos_right _ hb).trans (by omega))
  let t := tau d + 2 ^ d + 2 ^ d * tau d
  have ht : 1 ≤ t := ((one_le_tau d).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hα : 1 ≤ alphaB d := Nat.one_le_two_pow
  have he : kX d 1 = alphaB d * t := by simp [kX, t]
  have hk : kX d 1 ≤ Q := by
    have h := Nat.le_mul_of_pos_left (kX d 1) (show 0 < 2 ^ d by positivity)
    unfold reductionFactor at hfac
    omega
  have hαQ : alphaB d ≤ Q := (Nat.le_mul_of_pos_right _ ht).trans (he.ge.trans hk)
  have htQ : t ≤ Q := (Nat.le_mul_of_pos_left _ hα).trans (he.ge.trans hk)
  have pow := triple_mulPower (u := 1) (v := 2) (e := inputDim * inputDim + 1)
    (show 112 ≠ 117 by decide) (hf.vars 112 (by decide)) (hf.vars 117 (by decide))
    (fun _ _ => Term.val_ofNat 1) (fun _ _ => Term.val_ofNat 2)
    (fun σ h => Term.val_add_nat (Term.val_mul_nat (hf.dim σ h) (hf.dim σ h) (by omega))
      (Term.val_ofNat 1) (by omega)) (by decide) (by rw [one_mul]; exact hαQ)
  rw [one_mul] at pow
  have step : Triple Q base
      (.assign 112 (.var 112 * (.var 30 + .var 12 + .var 12 * .var 30)))
      (fun σ => F σ ∧ σ.arrays 1 112 = alphaB d)
      (fun σ => F σ ∧ σ.arrays 1 112 = kX d 1) 200 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    have e12 := Term.val_var_nat (Q := Q) (base := base) (hf.pow σ h.1)
    have e30 := Term.val_var_nat (Q := Q) (base := base) (hf.tau σ h.1)
    refine ⟨hf.vars 112 (by decide) σ _ h.1, ?_⟩
    rw [write_var_self, he]
    exact Term.val_mul_nat (Term.val_var_nat h.2)
      (Term.val_add_nat (Term.val_add_nat e30 e12 ((Nat.le_add_right _ _).trans htQ))
        (Term.val_mul_nat e12 e30 ((Nat.le_add_left _ _).trans htQ)) htQ) (he.ge.trans hk)
  have last : Triple Q base (.assign 113 (1 + .var 12 * .var 112))
      (fun σ => F σ ∧ σ.arrays 1 112 = kX d 1) (ReductionFactors F d) 100 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    refine ⟨⟨hf.vars 113 (by decide) σ _ h.1, (write_var_ne (by decide) _).trans h.2⟩, ?_⟩
    rw [write_var_self]
    exact Term.val_add_nat (Term.val_ofNat 1) (Term.val_mul_nat (Term.val_var_nat (hf.pow σ h.1))
      (Term.val_var_nat h.2) (by unfold reductionFactor at hfac; omega)) hfac
  refine (pow.seq (step.seq last)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, Term.toExpression_mul, Term.toExpression_add, Term.toExpression_input,
    Term.toExpression_ofNat, Expression.length, length_systemCell, length_wrapExpression]
  omega

theorem triple_stride (hf : RadiusInput d B Q base F) (hd : 1 ≤ d)
    (hq : ReductionSizes d B Q) :
    Triple Q base strideCommand (ReductionFactors F d)
      (fun σ => ReductionFactors F d σ ∧ σ.arrays 1 115 = rowCount d B 0)
      (200 + d * 310) := by
  let G := ReductionFactors F d
  have gv : ∀ k, k = 110 ∨ k = 115 ∨ k = 117 → VarStable G k :=
    fun k hk => ((hf.vars k (by omega)).and (varStable_var (by omega) _)).and
      (varStable_var (by omega) _)
  have hr := hq.radius
  have hn : rowCount d B 0 ≤ Q := by
    have ha := (hq.bounds (Nat.zero_le d)).address
    rw [show tableOffset d B 0 = 0 by simp [tableOffset], zero_add] at ha
    exact (Nat.le_mul_of_pos_right _ hd).trans ((Nat.le_add_right _ _).trans ha.le)
  have pow := triple_mulPower (u := .var 114) (v := .var 113) (e := inputDim)
    (show 110 ≠ 117 by decide) (gv 110 (by decide)) (gv 117 (by decide))
    (fun σ h => Term.val_var_nat (hf.bound σ h.1.1)) (fun σ h => Term.val_var_nat h.2)
    (fun σ h => hf.dim σ h.1.1) (reductionFactor_pos d) (by
      rw [Nat.mul_comm]
      change reductionRadius d B 0 ≤ Q
      omega)
  rw [Nat.mul_comm B] at pow
  let H := fun σ => G σ ∧ σ.arrays 1 110 = reductionRadius d B 0
  have size := triple_mulPower (F := H) (u := 1) (v := radix (.var 110)) (e := inputDim)
    (show 115 ≠ 117 by decide) ((gv 115 (by decide)).and (varStable_var (by decide) _))
    ((gv 117 (by decide)).and (varStable_var (by decide) _)) (fun _ _ => Term.val_ofNat 1)
    (fun σ h => val_radix (Term.val_var_nat h.2) hr) (fun σ h => hf.dim σ h.1.1.1)
    (by omega) (by rw [one_mul]; exact hn)
  rw [one_mul] at size
  refine (pow.seq size).mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  simp only [inputDim, radix, Term.toExpression_input, Term.toExpression_mul,
    Term.toExpression_add, Term.toExpression_var, Term.toExpression_ofNat, Expression.length,
    length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
