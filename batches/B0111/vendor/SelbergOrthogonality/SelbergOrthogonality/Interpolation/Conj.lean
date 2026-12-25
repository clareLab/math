module

public import SelbergOrthogonality.Interpolation.KOp

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter
open scoped ComplexConjugate Classical

namespace Selberg.Interpolation

theorem recover_star (J : ℕ) (X H : ℝ) (z : Fin J → ℂ) (x : ℝ) :
    recover J X H (star z) x = conj (recover J X H z x) := by
  unfold recover
  simp only [map_mul, map_sum, map_pow, Complex.conj_ofReal, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Pi.star_apply, Complex.star_def]

theorem moment_conj (J : ℕ) (X H : ℝ) (g : ℕ → ℂ) :
    moment J X H (fun p => conj (g p)) = star (moment J X H g) := by
  funext r
  unfold moment
  simp only [Pi.star_apply, Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_ofReal]

namespace Data

variable (D : Data)

theorem R_conj (hw : conj D.w = D.w) (f : ℝ → ℂ) (x : ℝ) :
    D.R (fun y => conj (f y)) x = conj (D.R f x) := by
  unfold R recR
  rw [map_mul, hw, ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]

theorem blockSmall_conj (hA : ∀ m, conj (D.A m) = D.A m) (hw : conj D.w = D.w) (M : ℕ)
    (f : ℝ → ℂ) (x : ℝ) :
    D.blockSmall M (fun y => conj (f y)) x = conj (D.blockSmall M f x) := by
  unfold blockSmall
  simp only [map_neg, map_sum, map_mul, hA, D.R_conj hw]

theorem blockLarge_conj (hA : ∀ m, conj (D.A m) = D.A m) (hw : conj D.w = D.w) (M : ℕ)
    (f : ℝ → ℂ) (x : ℝ) :
    D.blockLarge M (fun y => conj (f y)) x = conj (D.blockLarge M f x) := by
  unfold blockLarge
  simp only [map_sum, map_mul, map_add, map_sub, map_div₀, hA, Complex.conj_ofReal,
    D.R_conj hw, ← integral_conj]

theorem block_conj (hA : ∀ m, conj (D.A m) = D.A m) (hw : conj D.w = D.w) (Xr : ℝ) (M : ℕ)
    (f : ℝ → ℂ) : D.block Xr M (fun y => conj (f y)) = fun x => conj (D.block Xr M f x) := by
  funext x
  unfold block
  split_ifs
  · exact D.blockSmall_conj hA hw M f x
  · exact D.blockLarge_conj hA hw M f x

theorem mom_conj (g : ℕ → ℂ) (I : Idx) : D.mom (fun p => conj (g p)) I = star (D.mom g I) := by
  unfold mom
  exact moment_conj 2 _ _ g

theorem localErr_conj (g : ℝ → ℂ) (I : Idx) (y : ℝ) :
    D.localErr (fun x => conj (g x)) I y = conj (D.localErr g I y) := by
  unfold localErr
  simp only [D.mom_conj, recover_star, map_sub]

theorem pieceSum_conj (F : Idx → ℝ → ℂ) (x : ℝ) :
    D.pieceSum (fun I y => conj (F I y)) x = conj (D.pieceSum F x) := by
  unfold pieceSum
  split_ifs
  · simp
  · rw [map_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    split_ifs <;> simp

theorem E_conj (hA : ∀ m, conj (D.A m) = D.A m) (hw : conj D.w = D.w) (f : ℝ → ℂ) (x : ℝ) :
    D.E (fun y => conj (f y)) x = conj (D.E f x) := by
  unfold E
  split_ifs
  · rw [Complex.conj_tsum]
    simp only [D.block_conj hA hw]
  · rw [← D.pieceSum_conj]
    congr 1
    funext I y
    rw [Complex.conj_tsum]
    simp only [D.block_conj hA hw, D.localErr_conj]

theorem U_conj (hA : ∀ m, conj (D.A m) = D.A m) (hb : ∀ m, conj (D.b m) = D.b m)
    (hw : conj D.w = D.w) (f : ℝ → ℂ) (x : ℝ) :
    D.U (fun y => conj (f y)) x = conj (D.U f x) := by
  unfold U
  split_ifs
  · rw [D.R_conj hw, map_neg]
  · rw [Complex.conj_tsum]
    simp only [map_mul, hb, D.E_conj hA hw]

theorem Jp_conj (hb : ∀ m, conj (D.b m) = D.b m) (I : Idx) (z : Fin 2 → ℂ) (x : ℝ) :
    D.Jp I (star z) x = conj (D.Jp I z x) := by
  unfold Jp
  split_ifs
  · simp
  · rw [Complex.conj_tsum]
    refine tsum_congr fun m => ?_
    rw [map_mul, hb]
    congr 1
    simp only [Set.indicator_apply]
    split_ifs
    · exact recover_star 2 _ _ z _
    · simp

theorem KI_conj (hA : ∀ m, conj (D.A m) = D.A m) (hb : ∀ m, conj (D.b m) = D.b m)
    (hw : conj D.w = D.w) {δ σ₂ : ℝ} (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4)
    (hδ : δ < 1 / 2) {I : Idx} (z : Fin 2 → ℂ)
    (hm : MemLp (D.Jp I z) 1 (spM constructionVarpi σ₂)) :
    (⇑(D.KI hU hσ0 hσ hδ I (star z)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x => conj (D.KI hU hσ0 hσ hδ I z x) := by
  set y := D.KI hU hσ0 hσ hδ I z with hyd
  have hm' : MemLp (D.Jp I (star z)) 1 (spM constructionVarpi σ₂) := by
    have e : D.Jp I (star z) = fun x => conj (D.Jp I z x) := funext (D.Jp_conj hb I z)
    rw [e]
    exact hm.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (Eventually.of_forall fun x => (Complex.norm_conj _).symm)
  have hyeq : y = D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y := D.Kinv_eq hU hσ0 hσ hδ _
  have hae : (⇑y : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] D.Jp I z + D.U ⇑y := by
    have e : (⇑y : ℝ → ℂ) = ⇑(D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y) := by rw [← hyeq]
    filter_upwards [ae_sp (Lp.coeFn_add (D.Jsp σ₂ I z) (D.Uop hU hσ0 hσ y)), D.Jsp_ae hm,
      D.Ufun_ae hU hσ0 hσ y] with x h1 h2 h3
    have e2 : (⇑y : ℝ → ℂ) x = ⇑(D.Jsp σ₂ I z + D.Uop hU hσ0 hσ y) x := congrFun e x
    rw [e2, h1, Pi.add_apply, h2, Pi.add_apply, D.Uop_apply, h3]
  have hcm : MemLp (fun x => conj (y x)) 1 (spM constructionVarpi σ₂) :=
    (Lp.memLp y).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y))
      (Eventually.of_forall fun x => (Complex.norm_conj _).symm)
  set c : Sp constructionVarpi σ₂ := hcm.toLp _ with hcd
  have hc : (⇑c : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun x => conj (y x) :=
    ae_sp hcm.coeFn_toLp
  have hsub : c - D.Uop hU hσ0 hσ c = D.Jsp σ₂ I (star z) := by
    apply Lp.ext
    rw [EventuallyEq, spM_ae]
    have eU : D.U ⇑c = D.U (fun x => conj (y x)) := D.U_congr hc
    filter_upwards [ae_sp (Lp.coeFn_sub c (D.Uop hU hσ0 hσ c)), hc, D.Ufun_ae hU hσ0 hσ c, hae,
      D.Jsp_ae hm'] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, D.Uop_apply, h3, eU, D.U_conj hA hb hw, h4, h5, D.Jp_conj hb,
      Pi.add_apply, map_add]
    ring
  have hlt : ‖D.Uop hU hσ0 hσ‖ < 1 := by have := D.Uop_norm hU hσ0 hσ; linarith
  have hK : D.KI hU hσ0 hσ hδ I (star z) = c := by
    have h := (Units.oneSub (D.Uop hU hσ0 hσ) hlt).inv_mul
    rw [Units.val_oneSub] at h
    have h2 := ContinuousLinearMap.ext_iff.mp h c
    show D.Kinv hU hσ0 hσ hδ (D.Jsp σ₂ I (star z)) = c
    rw [← hsub]
    exact h2
  rw [hK]
  exact hc

theorem klin_conj (hA : ∀ m, conj (D.A m) = D.A m) (hb : ∀ m, conj (D.b m) = D.b m)
    (hw : conj D.w = D.w) (hL : 1 ≤ D.L) {Cb ε η σ₂ δ : ℝ} (hJ : JGood D Cb ε η σ₂)
    (hU : UGood D δ) (hσ0 : 0 ≤ σ₂) (hσ : σ₂ ≤ 1 / 4) (hδ : δ < 1 / 2) (I : Idx)
    (z : Fin 2 → ℂ) :
    D.klin hU hσ0 hσ hδ I (star z) =ᵐ[volume.restrict (Ioi 0)]
      fun x => conj (D.klin hU hσ0 hσ hδ I z x) := by
  by_cases hI : D.Retained I
  · filter_upwards [D.klin_ae hL hJ hU hσ0 hσ hδ hI (star z), D.klin_ae hL hJ hU hσ0 hσ hδ hI z,
      D.KI_conj hA hb hw hU hσ0 hσ hδ z (D.Jp_memLp hL hJ hI z)] with x h1 h2 h3
    rw [h1, h3, h2]
  · rw [D.klin_ret hU hσ0 hσ hδ hI]
    exact Eventually.of_forall fun x => by simp

end Data

end Selberg.Interpolation
