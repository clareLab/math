module

public import B0033.Analysis.Order

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n : ℕ}

def rndFun (t : ℝ) : ℝ := if (2 : ℝ)⁻¹ ≤ t then 1 else 0

def rnd (H : Mat n) : Mat n := cfc rndFun H

theorem rnd_isStarProjection (H : Mat n) : IsStarProjection (rnd H) := by
  refine ⟨?_, cfc_predicate _ H⟩
  show rnd H * rnd H = rnd H
  unfold rnd
  rw [← cfc_mul _ _ H (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  congr 1
  funext t
  unfold rndFun
  split_ifs <;> simp

theorem rnd_sub_eq_cfc {H : Mat n} (hH : H.IsHermitian) :
    H - rnd H = cfc (fun t => t - rndFun t) H := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  rw [cfc_sub (fun t : ℝ => t) rndFun H (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    cfc_id' ℝ H]
  rfl

theorem sub_mul_self_eq_cfc {H : Mat n} (hH : H.IsHermitian) :
    H - H * H = cfc (fun t : ℝ => t - t * t) H := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  rw [cfc_sub (fun t : ℝ => t) (fun t => t * t) H (continuousOn_spectrum _ _)
      (continuousOn_spectrum _ _),
    cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) H (continuousOn_spectrum _ _)
      (continuousOn_spectrum _ _), cfc_id' ℝ H]

theorem two_smul_sub_mul_self_eq_cfc {H : Mat n} (hH : H.IsHermitian) :
    (2 : ℂ) • (H - H * H) = cfc (fun t : ℝ => 2 * (t - t * t)) H := by
  have hsm : (2 : ℂ) • (H - H * H) = (2 : ℝ) • (H - H * H) := by
    ext i j
    simp [Complex.real_smul]
  rw [cfc_const_mul (2 : ℝ) (fun t => t - t * t) H (continuousOn_spectrum _ _),
    ← sub_mul_self_eq_cfc hH, hsm]

theorem rnd_sub_bounds (H : Mat n) (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    -((2 : ℂ) • (H - H * H)) ≤ H - rnd H ∧ H - rnd H ≤ (2 : ℂ) • (H - H * H) := by
  have hH := isHermitian_of_nonneg h0
  have hs0 := spectrum_nonneg h0
  have hs1 := spectrum_le_one hH h1
  have eKn : -((2 : ℂ) • (H - H * H)) = cfc (fun t : ℝ => -(2 * (t - t * t))) H := by
    rw [cfc_neg (fun t : ℝ => 2 * (t - t * t)) H, two_smul_sub_mul_self_eq_cfc hH]
  rw [eKn, rnd_sub_eq_cfc hH, two_smul_sub_mul_self_eq_cfc hH]
  refine ⟨cfc_mono (fun t ht => ?_) (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    cfc_mono (fun t ht => ?_) (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)⟩
  all_goals
    have a := hs0 t ht
    have b := hs1 t ht
    unfold rndFun
    split_ifs with h <;> nlinarith

theorem rnd_sub_sq_le (H : Mat n) (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    (H - rnd H) * (H - rnd H) ≤ H - H * H := by
  have hH := isHermitian_of_nonneg h0
  have hs0 := spectrum_nonneg h0
  have hs1 := spectrum_le_one hH h1
  rw [rnd_sub_eq_cfc hH, ← cfc_mul _ _ H (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    sub_mul_self_eq_cfc hH]
  refine cfc_mono (fun t ht => ?_) (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)
  have a := hs0 t ht
  have b := hs1 t ht
  unfold rndFun
  split_ifs with h <;> nlinarith

end

end B0033
