module

public import B0197.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace B0197

open MeasureTheory
open scoped ContDiff

noncomputable section

variable {n : ℕ}

def directionalDeriv (i : Fin n) (φ : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : ℝ :=
  fderiv ℝ φ w (Pi.single i 1)

theorem contDiff_directionalDeriv {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (directionalDeriv i φ) :=
  (contDiff_infty_iff_fderiv.1 hφ).2.clm_apply contDiff_const

theorem hasCompactSupport_directionalDeriv {φ : (Fin n → ℝ) → ℝ} (hs : HasCompactSupport φ)
    (i : Fin n) : HasCompactSupport (directionalDeriv i φ) :=
  (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
    rfl

theorem fderiv_apply_eq_deriv {ψ : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ}
    (h : DifferentiableAt ℝ ψ w) (v : Fin n → ℝ) :
    fderiv ℝ ψ w v = deriv (fun s : ℝ => ψ (w + s • v)) 0 := by
  rw [← h.lineDeriv_eq_fderiv]
  rfl

theorem cons_add_smul_single_succ (t s : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    (Fin.cons t w : Fin (n + 1) → ℝ) + s • (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ) =
      Fin.cons t (w + s • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Pi.single_apply, Fin.succ_inj]

theorem cons_add_smul_single_zero (t s : ℝ) (w : Fin n → ℝ) :
    (Fin.cons t w : Fin (n + 1) → ℝ) + s • (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) =
      Fin.cons (t + s) w := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

theorem differentiable_cons (t : ℝ) :
    Differentiable ℝ (fun w : Fin n → ℝ => (Fin.cons t w : Fin (n + 1) → ℝ)) := by
  refine differentiable_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    exact differentiable_const t
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).differentiable

theorem contDiff_cons (t : ℝ) :
    ContDiff ℝ ∞ (fun w : Fin n → ℝ => (Fin.cons t w : Fin (n + 1) → ℝ)) := by
  refine contDiff_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    exact contDiff_const
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).contDiff

theorem contDiff_cons_left (w : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (Fin.cons t w : Fin (n + 1) → ℝ)) := by
  refine contDiff_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    exact contDiff_id
  · simp only [Fin.cons_succ]
    exact contDiff_const

theorem directionalDeriv_succ_cons {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (i : Fin n) (t : ℝ) (w : Fin n → ℝ) :
    directionalDeriv i.succ ψ (Fin.cons t w) =
      directionalDeriv i (fun v => ψ (Fin.cons t v)) w := by
  have h : DifferentiableAt ℝ (fun v => ψ (Fin.cons t v)) w :=
    (hψ.comp (differentiable_cons t)) w
  rw [directionalDeriv, directionalDeriv, fderiv_apply_eq_deriv (hψ _), fderiv_apply_eq_deriv h]
  simp_rw [cons_add_smul_single_succ]

theorem directionalDeriv_zero_cons {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (t : ℝ) (w : Fin n → ℝ) :
    directionalDeriv 0 ψ (Fin.cons t w) = deriv (fun t' => ψ (Fin.cons t' w)) t := by
  rw [directionalDeriv, fderiv_apply_eq_deriv (hψ _)]
  simp_rw [cons_add_smul_single_zero]
  have h := deriv_comp_const_add (fun t' => ψ (Fin.cons t' w)) t 0
  simpa using h

def secondDerivs (l : List (Fin n)) (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  l.foldr (fun i ψ => directionalDeriv i (directionalDeriv i ψ)) φ

theorem contDiff_secondDerivs (l : List (Fin n)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (secondDerivs l φ) := by
  induction l with
  | nil => exact hφ
  | cons i l ih => exact contDiff_directionalDeriv (contDiff_directionalDeriv ih i) i

theorem hasCompactSupport_secondDerivs (l : List (Fin n)) {φ : (Fin n → ℝ) → ℝ}
    (hs : HasCompactSupport φ) : HasCompactSupport (secondDerivs l φ) := by
  induction l with
  | nil => exact hs
  | cons i l ih =>
    exact hasCompactSupport_directionalDeriv (hasCompactSupport_directionalDeriv ih i) i

theorem differentiable_of_contDiff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Differentiable ℝ φ :=
  (contDiff_infty_iff_fderiv.1 hφ).1

theorem secondDerivs_map_succ (l : List (Fin n)) {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    (fun w => secondDerivs (l.map Fin.succ) ψ (Fin.cons t w)) =
      secondDerivs l (fun w => ψ (Fin.cons t w)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext w
    have hS := contDiff_secondDerivs (l.map Fin.succ) hψ
    show directionalDeriv i.succ (directionalDeriv i.succ (secondDerivs (l.map Fin.succ) ψ))
        (Fin.cons t w) =
      directionalDeriv i (directionalDeriv i (secondDerivs l (fun w => ψ (Fin.cons t w)))) w
    rw [directionalDeriv_succ_cons
      (differentiable_of_contDiff (contDiff_directionalDeriv hS i.succ)) i t w]
    congr 1
    funext v
    rw [directionalDeriv_succ_cons (differentiable_of_contDiff hS) i t v, ih]

def mixedSecondDeriv (n : ℕ) (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  secondDerivs (List.finRange n) φ

theorem mixedSecondDeriv_succ (φ : (Fin (n + 1) → ℝ) → ℝ) :
    mixedSecondDeriv (n + 1) φ = directionalDeriv 0
      (directionalDeriv 0 (secondDerivs ((List.finRange n).map Fin.succ) φ)) := by
  rw [mixedSecondDeriv, List.finRange_succ]
  rfl

theorem hasCompactSupport_comp_cons {ψ : (Fin (n + 1) → ℝ) → ℝ} (hs : HasCompactSupport ψ)
    (t : ℝ) : HasCompactSupport (fun w : Fin n → ℝ => ψ (Fin.cons t w)) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → ℝ) R) fun w hw =>
    image_eq_zero_of_notMem_tsupport fun h => hw ?_
  have h1 := hR h
  rw [mem_closedBall_zero_iff] at h1 ⊢
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)).2 fun j => ?_
  have h2 := norm_le_pi_norm (Fin.cons t w : Fin (n + 1) → ℝ) j.succ
  rw [Fin.cons_succ] at h2
  exact h2.trans h1

theorem hasCompactSupport_comp_cons_left {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hs : HasCompactSupport ψ) (w : Fin n → ℝ) :
    HasCompactSupport (fun t : ℝ => ψ (Fin.cons t w)) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht ?_
  have h1 := hR h
  rw [mem_closedBall_zero_iff] at h1 ⊢
  have h2 := norm_le_pi_norm (Fin.cons t w : Fin (n + 1) → ℝ) 0
  rw [Fin.cons_zero] at h2
  exact h2.trans h1

theorem integral_prod_posPart_mul_mixedSecondDeriv :
    ∀ (n : ℕ) {φ : (Fin n → ℝ) → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ y : Fin n → ℝ, ∫ w, (∏ i, max (y i - w i) 0) * mixedSecondDeriv n φ w = φ y
  | 0, φ, _, _, y => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [show mixedSecondDeriv 0 φ = φ from rfl, volume_pi, Measure.pi_of_empty (x := y),
      integral_dirac]
  | n + 1, φ, hφ, hs, y => by
    set S := secondDerivs ((List.finRange n).map Fin.succ) φ
    have hS := contDiff_secondDerivs ((List.finRange n).map Fin.succ) hφ
    have hSs := hasCompactSupport_secondDerivs ((List.finRange n).map Fin.succ) hs
    have hD := contDiff_directionalDeriv (contDiff_directionalDeriv hS 0) 0
    have hDs := hasCompactSupport_directionalDeriv (hasCompactSupport_directionalDeriv hSs 0) 0
    rw [mixedSecondDeriv_succ]
    set F := fun w : Fin (n + 1) → ℝ =>
      (∏ i, max (y i - w i) 0) * directionalDeriv 0 (directionalDeriv 0 S) w
    have hFc : Continuous F := (continuous_finsetProd _ fun i _ =>
      (continuous_const.sub (continuous_apply i)).max continuous_const).mul hD.continuous
    have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hDs.mul_left
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hmps := MeasurePreserving.symm _ hmp
    have he : ∀ p : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p =
          Fin.cons p.1 p.2 := fun p => by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero']
    have hG : Integrable (fun p : ℝ × (Fin n → ℝ) => F (Fin.cons p.1 p.2))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
      have h := (hmps.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
        (show Integrable F (Measure.pi fun _ => volume) from hFi)
      refine h.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, he]
    have hdd : ∀ (t : ℝ) (w' : Fin n → ℝ), directionalDeriv 0 (directionalDeriv 0 S)
        (Fin.cons t w') = deriv (deriv (fun t' => S (Fin.cons t' w'))) t := fun t w' => by
      rw [directionalDeriv_zero_cons (differentiable_of_contDiff (contDiff_directionalDeriv hS 0))]
      congr 1
      funext t'
      exact directionalDeriv_zero_cons (differentiable_of_contDiff hS) t' w'
    have hinner : ∀ w' : Fin n → ℝ, ∫ t, F (Fin.cons t w') =
        (∏ i : Fin n, max (y i.succ - w' i) 0) *
          mixedSecondDeriv n (fun v => φ (Fin.cons (y 0) v)) w' := fun w' => by
      have h1 : ∀ t, F (Fin.cons t w') = (∏ i : Fin n, max (y i.succ - w' i) 0) *
          (max (y 0 - t) 0 * deriv (deriv (fun t' => S (Fin.cons t' w'))) t) := fun t => by
        simp only [F]
        rw [Fin.prod_univ_succ, Fin.cons_zero, hdd]
        simp only [Fin.cons_succ]
        ring
      simp_rw [h1]
      rw [integral_const_mul, integral_posPart_mul_deriv_deriv (φ := fun t' => S (Fin.cons t' w'))
        (hS.comp (contDiff_cons_left w'))
        (hasCompactSupport_comp_cons_left hSs w')]
      congr 1
      exact congrFun (secondDerivs_map_succ (List.finRange n) hφ (y 0)) w'
    calc ∫ w, F w = ∫ p : ℝ × (Fin n → ℝ), F (Fin.cons p.1 p.2)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
          rw [volume_pi, ← hmps.integral_comp' F]
          simp only [he]
      _ = ∫ w' : Fin n → ℝ, ∫ t, F (Fin.cons t w') ∂volume
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := integral_prod_symm _ hG
      _ = ∫ w' : Fin n → ℝ, (∏ i : Fin n, max (Fin.tail y i - w' i) 0) *
            mixedSecondDeriv n (fun v => φ (Fin.cons (y 0) v)) w' := by
          rw [volume_pi]
          exact integral_congr_ae (ae_of_all _ fun w' => hinner w')
      _ = φ y := by
          rw [integral_prod_posPart_mul_mixedSecondDeriv n (φ := fun v => φ (Fin.cons (y 0) v))
            (hφ.comp (contDiff_cons (y 0)))
            (hasCompactSupport_comp_cons hs (y 0)) (Fin.tail y)]
          exact congrArg φ (Fin.cons_self_tail y)

end

end B0197
