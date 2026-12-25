module

public import SelbergOrthogonality.FixedPoint.TwFixed
public import SelbergOrthogonality.FixedPoint.Real

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

def RealVec : Set (Fin 2 → ℂ) := {z | ∀ r, (z r).im = 0}

theorem realVec_closed : IsClosed RealVec := by
  have : RealVec = ⋂ r : Fin 2, (fun z : Fin 2 → ℂ => (z r).im) ⁻¹' {0} := by
    ext z
    simp [RealVec]
  rw [this]
  exact isClosed_iInter fun r =>
    isClosed_singleton.preimage (Complex.continuous_im.comp (continuous_apply r))

theorem zero_mem_realVec : (0 : Fin 2 → ℂ) ∈ RealVec := fun r => by simp

theorem star_single_I (r : Fin 2) :
    star (Pi.single r Complex.I : Fin 2 → ℂ) = -(Pi.single r Complex.I : Fin 2 → ℂ) := by
  funext t
  by_cases h : t = r
  · subst h
    simp
  · simp [h]

theorem dualVec_im (ψ : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) (r : Fin 2) :
    (dualVec ψ r).im = -ψ (Pi.single r Complex.I) := by
  simp [dualVec]

theorem row_im (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (c : ℂ) (r : Fin 2) :
    (row Φ c r).im = -(c * Φ (Pi.single r Complex.I)).re := by
  simp [row, rowLin]

theorem conj_fix_zero (ψ : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) (h : ∀ z, ψ (star z) = ψ z) (r : Fin 2) :
    ψ (Pi.single r Complex.I) = 0 := by
  have e := h (Pi.single r Complex.I)
  rw [star_single_I, map_neg] at e
  linarith

theorem conj_re_zero (Φ : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (h : ∀ z, Φ (star z) = conj (Φ z)) (r : Fin 2) :
    (Φ (Pi.single r Complex.I)).re = 0 := by
  have e := congrArg Complex.re (h (Pi.single r Complex.I))
  rw [star_single_I, map_neg, Complex.neg_re, Complex.conj_re] at e
  linarith

theorem corrFactor_real {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hR : RealData S L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hcr : ∀ p : ℕ, p.Prime → L ≤ p → (c p).im = 0) (n : ℕ) :
    (eulerCoeff (corrFactor S L ε c) n).im = 0 := by
  refine eulerCoeff_real (fun p hp k => ?_) n
  unfold corrFactor
  by_cases hpL : p < L
  · rw [ite_eq_left hpL]
    rcases k with _ | k
    · simp
    · simp [PowerSeries.coeff_one]
  · rw [ite_eq_right hpL]
    have hpL' : L ≤ p := not_lt.mp hpL
    have hL₀ : L₀ ≤ p := hL.trans hpL'
    have hQ : ∀ m, (PowerSeries.coeff m (S.Q (ε p) p (c p))⁻¹).im = 0 := by
      refine inv_real ?_ (fun m => ?_)
      · rw [hS.constQ (ε p) p (c p) hp hL₀ (hc p hp hpL')]
        exact one_ne_zero
      · have h := hR.2.2 (ε p) p (c p) m hp hL₀ (hc p hp hpL')
        rw [Complex.conj_eq_iff_im.mpr (hcr p hp hpL')] at h
        exact Complex.conj_eq_iff_im.mp h.symm
    rw [PowerSeries.coeff_mul]
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Complex.mul_im, hR.2.1 (ε p) p q.1 hp, hQ q.2]
    ring

theorem cOf_real {ι : Type*} {idx : ℕ → ι} {v : ℕ → ℝ} {u : ι → Fin 2 → ℂ}
    (hu : ∀ I, u I ∈ RealVec) (p : ℕ) : (cOf idx v u p).im = 0 := by
  unfold cOf
  have h0 := hu (idx p) 0
  have h1 := hu (idx p) 1
  simp [Complex.add_im, Complex.mul_im, h0, h1]

variable {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

theorem real_inv {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hR : RealData S L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ)
    (Ev : ℕ → F →L[ℝ] ℂ) (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (cj : F → F)
    (hKc : ∀ I z, K I (star z) = cj (K I z)) (hVc : ∀ g, V (cj g) = V g)
    (hEc : ∀ n g, Ev n (cj g) = conj (Ev n g)) (hDc : ∀ I n z, Dop I n (star z) = conj (Dop I n z))
    (u : ℕ × ℕ × ℕ → Fin 2 → ℂ)
    (hadm : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p))
    (hu : ∀ I, u I ∈ RealVec) (I : ℕ × ℕ × ℕ) :
    seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n) ∈ RealVec := by
  have hrr : ∀ n, (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n).im = 0 := by
    intro n
    unfold rcoef
    split_ifs
    · simp
    · exact corrFactor_real hS hR hL ε hadm (fun p _ _ => cOf_real hu p) n
  have hphi : ∀ n z, phiOf K Ev Dop I n (star z) = conj (phiOf K Ev Dop I n z) := by
    intro n z
    simp only [phiOf, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, hKc, hEc, hDc, map_add]
  have hterm : ∀ n r, (row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n) r).im
      = 0 := by
    intro n r
    rw [row_im, Complex.mul_re, hrr n, conj_re_zero _ (hphi n) r]
    ring
  intro r
  rw [Pi.sub_apply, Complex.sub_im]
  have hseed : (seedOf K V I r).im = 0 := by
    unfold seedOf
    rw [dualVec_im, conj_fix_zero _ (fun z => by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
        hKc, hVc]) r, neg_zero]
  rw [hseed, zero_sub, neg_eq_zero]
  by_cases hsum : Summable fun n => row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n)
  · rw [Pi.tsum_apply hsum, Complex.im_tsum ((Pi.summable.mp hsum) r)]
    simp [hterm]
  · rw [tsum_eq_zero_of_not_summable hsum]
    simp

end Selberg.FixedPoint
