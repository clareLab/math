module

public import B0197.Calculus.CoordinateDeriv

@[expose] public section

namespace B0197

open scoped ContDiff

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def partialDirectionalDeriv (i : Fin n) (Ψ : P × (Fin n → ℝ) → ℝ) (q : P × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ Ψ q (0, Pi.single i 1)

theorem contDiff_partialDirectionalDeriv {Ψ : P × (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (i : Fin n) : ContDiff ℝ ∞ (partialDirectionalDeriv i Ψ) :=
  (contDiff_infty_iff_fderiv.1 hΨ).2.clm_apply contDiff_const

theorem directionalDeriv_slice {Ψ : P × (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (i : Fin n)
    (q : P) (v : Fin n → ℝ) :
    directionalDeriv i (fun v' => Ψ (q, v')) v = partialDirectionalDeriv i Ψ (q, v) := by
  have h1 := ((contDiff_infty_iff_fderiv.1 hΨ).1 (q, v)).hasFDerivAt
  have h2 : HasFDerivAt (fun v' : Fin n → ℝ => (q, v'))
      (ContinuousLinearMap.inr ℝ P (Fin n → ℝ)) v :=
    (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have h3 : HasFDerivAt (fun v' => Ψ (q, v'))
      ((fderiv ℝ Ψ (q, v)).comp (ContinuousLinearMap.inr ℝ P (Fin n → ℝ))) v := h1.comp v h2
  rw [directionalDeriv, partialDirectionalDeriv, h3.fderiv]
  rfl

def partialSecondDerivs (l : List (Fin n)) (Ψ : P × (Fin n → ℝ) → ℝ) :
    P × (Fin n → ℝ) → ℝ :=
  l.foldr (fun i Φ => partialDirectionalDeriv i (partialDirectionalDeriv i Φ)) Ψ

theorem contDiff_partialSecondDerivs (l : List (Fin n)) {Ψ : P × (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ (partialSecondDerivs l Ψ) := by
  induction l with
  | nil => exact hΨ
  | cons i l ih => exact contDiff_partialDirectionalDeriv (contDiff_partialDirectionalDeriv ih i) i

theorem secondDerivs_slice (l : List (Fin n)) {Ψ : P × (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (q : P) : secondDerivs l (fun v => Ψ (q, v)) = fun v => partialSecondDerivs l Ψ (q, v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext v
    have h1 := contDiff_partialSecondDerivs l hΨ
    show directionalDeriv i (directionalDeriv i (secondDerivs l fun v => Ψ (q, v))) v =
      partialDirectionalDeriv i (partialDirectionalDeriv i (partialSecondDerivs l Ψ)) (q, v)
    rw [ih, show (directionalDeriv i fun v' => partialSecondDerivs l Ψ (q, v')) =
      fun v' => partialDirectionalDeriv i (partialSecondDerivs l Ψ) (q, v') from
        funext fun v' => directionalDeriv_slice h1 i q v']
    exact directionalDeriv_slice (contDiff_partialDirectionalDeriv h1 i) i q v

theorem continuous_coordinateSecondDeriv_param {ι : Type*} [Fintype ι]
    {Φ : P × (ι → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    Continuous fun q : P × (ι → ℝ) => coordinateSecondDeriv (fun w => Φ (q.1, w)) q.2 := by
  have hΨ : ContDiff ℝ ∞ fun q : P × (Fin (Fintype.card ι) → ℝ) =>
      Φ (q.1, reindexIsometry ι q.2) :=
    hΦ.comp (contDiff_fst.prodMk ((reindexIsometry ι).contDiff.comp contDiff_snd))
  have e : (fun q : P × (ι → ℝ) => coordinateSecondDeriv (fun w => Φ (q.1, w)) q.2) =
      fun q => partialSecondDerivs (List.finRange _)
        (fun q : P × (Fin (Fintype.card ι) → ℝ) => Φ (q.1, reindexIsometry ι q.2))
        (q.1, (reindexIsometry ι).symm q.2) := by
    funext q
    exact congrFun (secondDerivs_slice (List.finRange _) hΨ q.1) _
  rw [e]
  exact (contDiff_partialSecondDerivs _ hΨ).continuous.comp
    (continuous_fst.prodMk ((reindexIsometry ι).symm.continuous.comp continuous_snd))

end

end B0197
