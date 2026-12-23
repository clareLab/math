module

public import B0076.Stable.Basic
public import B0076.Polynomial.ProperPosition

@[expose] public section

namespace B0076

open Polynomial Filter Topology
open scoped ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem continuous_evalAt_add_mul_I (Q : MvPolynomial σ ℂ[X]) (x₀ : ℝ) (z : σ → ℂ) :
    Continuous fun η : ℝ => evalAt Q ((x₀ : ℂ) + η * Complex.I) z := by
  have hl : Continuous fun η : ℝ => (x₀ : ℂ) + η * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact ((specializeVars Q z).continuous.comp hl).congr fun η => eval_specializeVars Q z _

omit [Fintype σ] in
theorem ofReal_single (j : σ) :
    (fun k => (((Pi.single j (1 : ℝ) : σ → ℝ) k : ℝ) : ℂ)) = Pi.single j (1 : ℂ) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

theorem IsStable.im_pderiv_mul_conj_nonpos {Q : MvPolynomial σ ℂ[X]} (hQ : IsStable Q)
    (i : σ) {x : ℂ} {z : σ → ℂ} (hx : 0 < x.im) (hz : ∀ k, 0 ≤ (z k).im) :
    (evalAt (MvPolynomial.pderiv i Q) x z * conj (evalAt Q x z)).im ≤ 0 := by
  have h := im_derivative_mul_conj_nonpos (w := 0)
    fun r hr => (hQ.isRoot_im_neg i hx hz r hr).le.trans_eq Complex.zero_im.symm
  rw [derivative_restrictLine_single, eval_restrictLine, eval_restrictLine] at h
  simpa using h

theorem IsStable.isProperPosition {Q : MvPolynomial σ ℂ[X]} (hQ : IsStable Q) (i j : σ)
    (x₀ : ℝ) (y : σ → ℝ) :
    IsProperPosition (restrictLine (MvPolynomial.pderiv i Q) x₀ (fun k => y k) (Pi.single j 1))
      (restrictLine Q x₀ (fun k => y k) (Pi.single j 1)) := by
  intro w hw
  rw [eval_restrictLine, eval_restrictLine]
  have hz : ∀ k, 0 ≤ ((fun k => (y k : ℂ) + w * (Pi.single j (1 : ℂ) : σ → ℂ) k) k).im := by
    intro k
    by_cases hk : k = j
    · rw [hk]
      simpa using hw.le
    · simp [hk]
  have hcont : Continuous fun η : ℝ =>
      (evalAt (MvPolynomial.pderiv i Q) ((x₀ : ℂ) + η * Complex.I)
        (fun k => (y k : ℂ) + w * (Pi.single j (1 : ℂ) : σ → ℂ) k) *
      conj (evalAt Q ((x₀ : ℂ) + η * Complex.I)
        (fun k => (y k : ℂ) + w * (Pi.single j (1 : ℂ) : σ → ℂ) k))).im :=
    Complex.continuous_im.comp ((continuous_evalAt_add_mul_I _ _ _).mul
      (Complex.continuous_conj.comp (continuous_evalAt_add_mul_I Q _ _)))
  have hlim := le_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun η hη =>
      hQ.im_pderiv_mul_conj_nonpos i (by simpa using hη) hz)
  simpa using hlim

omit [Fintype σ] in
theorem IsStable.restrictLine_isRoot_im {Q : MvPolynomial σ ℂ[X]} (hQ : IsStable Q)
    (hQr : IsRealMvPolynomial Q) (j : σ) (x₀ : ℝ) (y : σ → ℝ)
    (hb : restrictLine Q x₀ (fun k => y k) (Pi.single j 1) ≠ 0) :
    ∀ w, (restrictLine Q x₀ (fun k => y k) (Pi.single j 1)).IsRoot w → w.im = 0 := by
  have hreal : IsRealPolynomial (restrictLine Q x₀ (fun k => y k) (Pi.single j 1)) := by
    have := hQr.restrictLine x₀ y (Pi.single j 1)
    rwa [ofReal_single] at this
  refine isRoot_im_eq_zero_of_norm_le hb hreal fun s y' y'' hy' hy => ?_
  have hF : ∀ η : ℝ, 0 < η →
      ‖evalAt Q ((x₀ : ℂ) + η * Complex.I)
        (fun k => (y k : ℂ) + (s + y' * Complex.I) * (Pi.single j (1 : ℂ) : σ → ℂ) k)‖ ≤
      ‖evalAt Q ((x₀ : ℂ) + η * Complex.I)
        (fun k => (y k : ℂ) + (s + y'' * Complex.I) * (Pi.single j (1 : ℂ) : σ → ℂ) k)‖ := by
    intro η hη
    have hroots := hQ.isRoot_im_neg j (x := (x₀ : ℂ) + η * Complex.I) (z := fun k => (y k : ℂ))
      (by simpa using hη) (fun k => by simp)
    have h := norm_eval_le_norm_eval_add_I (w := (s : ℂ) + y' * Complex.I)
      (fun r hr => (hroots r hr).le.trans (by simpa using hy')) (sub_nonneg.mpr hy)
    rw [eval_restrictLine, eval_restrictLine] at h
    convert h using 5
    push_cast
    ring
  have hcont : ∀ t : ℝ, Continuous fun η : ℝ =>
      ‖evalAt Q ((x₀ : ℂ) + η * Complex.I)
        (fun k => (y k : ℂ) + (s + t * Complex.I) * (Pi.single j (1 : ℂ) : σ → ℂ) k)‖ :=
    fun t => continuous_norm.comp (continuous_evalAt_add_mul_I Q _ _)
  have hlim := le_of_tendsto_of_tendsto (((hcont y').tendsto 0).mono_left nhdsWithin_le_nhds)
    (((hcont y'').tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun η hη => hF η hη)
  rw [eval_restrictLine, eval_restrictLine]
  simpa using hlim

end B0076
