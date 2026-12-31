module

public import B0197.Calculus.TaylorIntegralPi
public import B0197.Calculus.ParametricSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace B0197

open MeasureTheory
open scoped ContDiff

noncomputable section

theorem norm_single_le_one {n : ℕ} (i : Fin n) : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
  le_of_eq (by rw [Pi.norm_single, norm_one])

theorem norm_iteratedFDeriv_directionalDeriv_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin n) (m : ℕ) (w : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ m (directionalDeriv i φ) w‖ ≤ ‖iteratedFDeriv ℝ (m + 1) φ w‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 hφ).2
  show ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ φ y (Pi.single i 1)) w‖ ≤ _
  calc ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ φ y (Pi.single i 1)) w‖ ≤
        ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ φ) w‖ :=
        norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (natCast_le_infinity m)
    _ ≤ 1 * ‖iteratedFDeriv ℝ m (fderiv ℝ φ) w‖ :=
        mul_le_mul_of_nonneg_right (norm_single_le_one i) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (m + 1) φ w‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

theorem norm_iteratedFDeriv_secondDerivs_le {n : ℕ} (l : List (Fin n)) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (m : ℕ) (w : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ m (secondDerivs l φ) w‖ ≤ ‖iteratedFDeriv ℝ (m + 2 * l.length) φ w‖ := by
  induction l generalizing m with
  | nil => exact le_of_eq (by simp [secondDerivs])
  | cons i l ih =>
    have hS := contDiff_secondDerivs l hφ
    show ‖iteratedFDeriv ℝ m (directionalDeriv i (directionalDeriv i (secondDerivs l φ))) w‖ ≤ _
    calc ‖iteratedFDeriv ℝ m (directionalDeriv i (directionalDeriv i (secondDerivs l φ))) w‖ ≤
          ‖iteratedFDeriv ℝ (m + 1) (directionalDeriv i (secondDerivs l φ)) w‖ :=
          norm_iteratedFDeriv_directionalDeriv_le (contDiff_directionalDeriv hS i) i m w
      _ ≤ ‖iteratedFDeriv ℝ (m + 1 + 1) (secondDerivs l φ) w‖ :=
          norm_iteratedFDeriv_directionalDeriv_le hS i (m + 1) w
      _ ≤ ‖iteratedFDeriv ℝ (m + 1 + 1 + 2 * l.length) φ w‖ := ih (m + 1 + 1)
      _ = ‖iteratedFDeriv ℝ (m + 2 * (i :: l).length) φ w‖ := by
          rw [List.length_cons, show m + 2 * (l.length + 1) = m + 1 + 1 + 2 * l.length by ring]

theorem abs_mixedSecondDeriv_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (w : Fin n → ℝ) : |mixedSecondDeriv n φ w| ≤ ‖iteratedFDeriv ℝ (2 * n) φ w‖ := by
  have h := norm_iteratedFDeriv_secondDerivs_le (List.finRange n) hφ 0 w
  rw [norm_iteratedFDeriv_zero, List.length_finRange, zero_add] at h
  rw [← Real.norm_eq_abs]
  exact h

variable {ι : Type*} [Fintype ι]

def reindexLinearEquiv (ι : Type*) [Fintype ι] : (Fin (Fintype.card ι) → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun v c := v (Fintype.equivFin ι c)
  invFun w b := w ((Fintype.equivFin ι).symm b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun b => by simp
  right_inv w := funext fun c => by simp

theorem norm_reindexLinearEquiv (v : Fin (Fintype.card ι) → ℝ) :
    ‖reindexLinearEquiv ι v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun c =>
    norm_le_pi_norm v _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  have h := norm_le_pi_norm (reindexLinearEquiv ι v) ((Fintype.equivFin ι).symm b)
  have e : reindexLinearEquiv ι v ((Fintype.equivFin ι).symm b) = v b := by
    show v (Fintype.equivFin ι ((Fintype.equivFin ι).symm b)) = v b
    rw [Equiv.apply_symm_apply]
  rwa [e] at h

def reindexIsometry (ι : Type*) [Fintype ι] : (Fin (Fintype.card ι) → ℝ) ≃ₗᵢ[ℝ] (ι → ℝ) :=
  ⟨reindexLinearEquiv ι, norm_reindexLinearEquiv⟩

theorem reindexIsometry_apply (v : Fin (Fintype.card ι) → ℝ) (c : ι) :
    reindexIsometry ι v c = v (Fintype.equivFin ι c) := rfl

theorem reindexIsometry_symm_apply (w : ι → ℝ) (b : Fin (Fintype.card ι)) :
    (reindexIsometry ι).symm w b = w ((Fintype.equivFin ι).symm b) := rfl

def coordinateSecondDeriv (φ : (ι → ℝ) → ℝ) (w : ι → ℝ) : ℝ :=
  mixedSecondDeriv (Fintype.card ι) (φ ∘ reindexIsometry ι) ((reindexIsometry ι).symm w)

theorem abs_coordinateSecondDeriv_le {φ : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : ι → ℝ) :
    |coordinateSecondDeriv φ w| ≤ ‖iteratedFDeriv ℝ (2 * Fintype.card ι) φ w‖ := by
  have h := abs_mixedSecondDeriv_le (hφ.comp (reindexIsometry ι).contDiff)
    ((reindexIsometry ι).symm w)
  rwa [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
    LinearIsometryEquiv.apply_symm_apply] at h

theorem coordinateSecondDeriv_eq_zero {φ : (ι → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {w : ι → ℝ}
    (hw : w ∉ tsupport φ) : coordinateSecondDeriv φ w = 0 := by
  have h := abs_coordinateSecondDeriv_le hφ w
  have h0 : iteratedFDeriv ℝ (2 * Fintype.card ι) φ w = 0 := by
    by_contra hne
    exact hw (support_iteratedFDeriv_subset _ hne)
  rw [h0, norm_zero] at h
  exact abs_nonpos_iff.1 h

theorem measurePreserving_reindexIsometry :
    MeasurePreserving (reindexIsometry ι) volume volume := by
  have e : (⇑(reindexIsometry ι) : (Fin (Fintype.card ι) → ℝ) → ι → ℝ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Fintype.equivFin ι).symm) := by
    funext v c
    have h := MeasurableEquiv.piCongrLeft_apply_apply (Fintype.equivFin ι).symm
      (β := fun _ => ℝ) v (Fintype.equivFin ι c)
    rw [Equiv.symm_apply_apply] at h
    rw [h, reindexIsometry_apply]
  rw [e]
  exact volume_measurePreserving_piCongrLeft (fun _ => ℝ) (Fintype.equivFin ι).symm

theorem integral_prod_posPart_mul_coordinateSecondDeriv {φ : (ι → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (y : ι → ℝ) :
    ∫ w, (∏ c, max (y c - w c) 0) * coordinateSecondDeriv φ w = φ y := by
  have hT : ContDiff ℝ ∞ (φ ∘ reindexIsometry ι) := hφ.comp (reindexIsometry ι).contDiff
  have hTs : HasCompactSupport (φ ∘ reindexIsometry ι) :=
    hs.comp_homeomorph (reindexIsometry ι).toHomeomorph
  have h1 := integral_prod_posPart_mul_mixedSecondDeriv (Fintype.card ι) hT hTs
    ((reindexIsometry ι).symm y)
  rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h1
  rw [← h1, ← (measurePreserving_reindexIsometry (ι := ι)).integral_comp
    (reindexIsometry ι).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [coordinateSecondDeriv, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rw [← (Fintype.equivFin ι).prod_comp]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [reindexIsometry_symm_apply, reindexIsometry_apply, Equiv.symm_apply_apply]

end

end B0197
