module

public import SelbergDefinitions.Interpolation.ELin
public import SelbergOrthogonality.Interpolation.RMeas
public import SelbergOrthogonality.Interpolation.ManyErrorMain

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped ComplexConjugate Classical

namespace Selberg.Interpolation

theorem moment_add (J : ℕ) (X H : ℝ) (g h : ℕ → ℂ) :
    moment J X H (fun p => g p + h p) = moment J X H g + moment J X H h := by
  ext r
  simp only [moment, Pi.add_apply, mul_add, sum_add_distrib]

theorem moment_smul (J : ℕ) (X H c : ℝ) (g : ℕ → ℂ) :
    moment J X H (fun p => c • g p) = c • moment J X H g := by
  ext r
  simp only [moment, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem recover_smul (J : ℕ) (X H c : ℝ) (z : Fin J → ℂ) (x : ℝ) :
    recover J X H (c • z) x = c • recover J X H z x := by
  have hz : c • z = (c : ℂ) • z := by ext r; simp [Complex.real_smul]
  rw [hz]
  simp only [recover, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem int_add {f g : ℝ → ℂ} {σ : ℝ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-σ)) (Ioi 0))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-σ)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t => ‖(f + g) t‖ * t ^ (-σ)) (Ioi 0) := by
  refine (hf.add hg).mono' ((hfm.add hgm).norm.mul
    (measurable_id.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hp : 0 ≤ t ^ (-σ) := rpow_nonneg ht'.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hp), Pi.add_apply]
  show ‖f t + g t‖ * t ^ (-σ) ≤ ‖f t‖ * t ^ (-σ) + ‖g t‖ * t ^ (-σ)
  have := norm_add_le (f t) (g t)
  nlinarith

theorem int_smul {f : ℝ → ℂ} {σ : ℝ} (c : ℝ)
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-σ)) (Ioi 0)) :
    IntegrableOn (fun t => ‖(c • f) t‖ * t ^ (-σ)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (hf.const_mul ‖c‖) (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.smul_apply, norm_smul]
  ring

namespace Data

variable (D : Data)

theorem R_add (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {x : ℝ} (hx : 0 < x) :
    D.R (f + g) x = D.R f x + D.R g x := by
  unfold R recR
  have h1 := kc_integrable hd hL D.e hx hf hfm
  have h2 := kc_integrable hd hL D.e hx hg hgm
  simp only [Pi.add_apply, map_add, mul_add]
  rw [integral_add h1 h2]
  ring

theorem R_smul {f : ℝ → ℂ} (c : ℝ) (x : ℝ) : D.R (c • f) x = c • D.R f x := by
  unfold R recR
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have : ∀ y : ℝ, (recKernel D.d D.L D.e (x * y) : ℂ) * ((c : ℂ) * conj (f y)) =
      (c : ℂ) * ((recKernel D.d D.L D.e (x * y) : ℂ) * conj (f y)) := fun y => by ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

theorem blockSmall_add (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {y : ℝ} (hy : 0 < y) :
    D.blockSmall M (f + g) y = D.blockSmall M f y + D.blockSmall M g y := by
  unfold blockSmall
  rw [← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm1 : (0 : ℝ) < m := by
    have := (mem_Ico.mp hm).1
    exact_mod_cast (show 0 < m by omega)
  rw [D.R_add hd hL hf hfm hg hgm (mul_pos hm1 hy)]
  ring

theorem blockSmall_smul {M : ℕ} {f : ℝ → ℂ} (c : ℝ) (y : ℝ) :
    D.blockSmall M (c • f) y = c • D.blockSmall M f y := by
  unfold blockSmall
  simp only [D.R_smul, Complex.real_smul]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun m _ => by ring

theorem blockLarge_eq (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {y : ℝ} (hy : 0 < y) :
    D.blockLarge M f y = ∑ m ∈ Ico M (2 * M), D.A m *
      ((∫ t in Ioi 0, (kap ((t / y - m) / blockB M) : ℂ) * f t) / (blockB M * y) +
        D.w * ∫ t in Ioi 0, delK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (blockB M) (y * t) m *
          conj (f t)) := by
  unfold blockLarge
  obtain ⟨hB1, -⟩ := blockB_bounds M hM
  refine sum_congr rfl fun m hm => ?_
  have hm1 : (0 : ℝ) < m := by
    have := (mem_Ico.mp hm).1
    exact_mod_cast (show 0 < m by omega)
  have h := (large_second_term hd hL D.e D.w hm1 (by linarith) hy hf hfm).1
  unfold R
  rw [add_sub_assoc, h]

theorem blockLarge_add (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {y : ℝ} (hy : 0 < y) :
    D.blockLarge M (f + g) y = D.blockLarge M f y + D.blockLarge M g y := by
  obtain ⟨hB1, -⟩ := blockB_bounds M hM
  rw [D.blockLarge_eq hd hL hM (int_add hf hg hfm hgm) (hfm.add hgm) hy, D.blockLarge_eq hd hL hM hf hfm hy,
    D.blockLarge_eq hd hL hM hg hgm hy, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm1 : (0 : ℝ) < m := by
    have := (mem_Ico.mp hm).1
    exact_mod_cast (show 0 < m by omega)
  have i1 := kap_window_integrable (m := (m : ℝ)) (B := blockB M) (by linarith) hy (by linarith) hf hfm
  have i2 := kap_window_integrable (m := (m : ℝ)) (B := blockB M) (by linarith) hy (by linarith) hg hgm
  have j1 := (large_second_term hd hL D.e D.w hm1 (by linarith : (0 : ℝ) ≤ blockB M) hy hf hfm).2
  have j2 := (large_second_term hd hL D.e D.w hm1 (by linarith : (0 : ℝ) ≤ blockB M) hy hg hgm).2
  simp only [Pi.add_apply, map_add, mul_add]
  rw [integral_add i1 i2, integral_add j1 j2]
  ring

theorem blockLarge_smul (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (c : ℝ) {y : ℝ} (hy : 0 < y) :
    D.blockLarge M (c • f) y = c • D.blockLarge M f y := by
  rw [D.blockLarge_eq hd hL hM (int_smul c hf) (hfm.const_smul c) hy, D.blockLarge_eq hd hL hM hf hfm hy]
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have e1 : ∀ t : ℝ, (kap ((t / y - m) / blockB M) : ℂ) * ((c : ℂ) * f t) =
      (c : ℂ) * ((kap ((t / y - m) / blockB M) : ℂ) * f t) := fun t => by ring
  have e2 : ∀ t : ℝ, delK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (blockB M) (y * t) m *
      ((c : ℂ) * conj (f t)) = (c : ℂ) * (delK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ))
        (blockB M) (y * t) m * conj (f t)) := fun t => by ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul]
  ring

theorem block_add (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (Xr : ℝ) {M : ℕ} (hM : 1 ≤ M) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {y : ℝ} (hy : 0 < y) :
    D.block Xr M (f + g) y = D.block Xr M f y + D.block Xr M g y := by
  unfold block
  split_ifs
  · exact D.blockSmall_add hd hL hM hf hfm hg hgm hy
  · exact D.blockLarge_add hd hL hM hf hfm hg hgm hy

theorem block_smul (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (Xr : ℝ) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (c : ℝ) {y : ℝ} (hy : 0 < y) :
    D.block Xr M (c • f) y = c • D.block Xr M f y := by
  unfold block
  split_ifs
  · exact D.blockSmall_smul c y
  · exact D.blockLarge_smul hd hL hM hf hfm c hy

theorem localErr_add {G G1 G2 : ℝ → ℂ} {I : Idx} (hX : 0 ≤ D.X I)
    (h : ∀ y, 0 < y → G y = G1 y + G2 y) {x : ℝ} (hx : 0 < x) :
    D.localErr G I x = D.localErr G1 I x + D.localErr G2 I x := by
  unfold localErr mom
  rw [moment_congr hX (g := fun p => G p) (h := fun p => G1 p + G2 p)
    (fun p hp => h p (by exact_mod_cast hp.pos)), moment_add, recover_add, h x hx]
  ring

theorem localErr_smul {G G1 : ℝ → ℂ} {I : Idx} (hX : 0 ≤ D.X I) (c : ℝ)
    (h : ∀ y, 0 < y → G y = c • G1 y) {x : ℝ} (hx : 0 < x) :
    D.localErr G I x = c • D.localErr G1 I x := by
  unfold localErr mom
  rw [moment_congr hX (g := fun p => G p) (h := fun p => c • G1 p)
    (fun p hp => h p (by exact_mod_cast hp.pos)), moment_smul, recover_smul, h x hx, smul_sub]

theorem exists_piece (hL : 1 ≤ D.L) {x : ℝ} (hx : (D.L : ℝ) ≤ x) :
    ∃ I : Idx, D.Retained I ∧ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  set a := D.scale x
  have hxL : 1 ≤ x / D.L := by rw [le_div_iff₀ hL0]; linarith
  have hlog : 0 ≤ logb 2 (x / D.L) := logb_nonneg one_lt_two hxL
  have h1 : (a : ℝ) ≤ logb 2 (x / D.L) := Nat.floor_le hlog
  have h2 : logb 2 (x / D.L) < a + 1 := Nat.lt_floor_add_one _
  have hx0 : 0 < x / D.L := by linarith
  have e1 : (2 : ℝ) ^ a ≤ x / D.L := by
    rw [← rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two hx0).mp h1
  have e2 : x / D.L < (2 : ℝ) ^ (a + 1) := by
    rw [← rpow_natCast]
    push_cast
    exact (Real.logb_lt_iff_lt_rpow one_lt_two hx0).mp h2
  have hP1 : 1 ≤ D.bigP a := by
    unfold bigP
    have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
    nlinarith
  have hmem : x ∈ Set.Ico (D.bigP a) (2 * D.bigP a) := by
    unfold bigP
    constructor
    · rw [le_div_iff₀ hL0] at e1; linarith
    · rw [div_lt_iff₀ hL0, pow_succ] at e2; linarith
  obtain ⟨ij, ⟨hr, hpi⟩, -⟩ := mainLevels.exists_unique_retained hP1 hmem
  exact ⟨(a, ij), hr, hpi⟩

theorem pieceSum_low (F : Idx → ℝ → ℂ) {x : ℝ} (hx : x < D.L) : D.pieceSum F x = 0 := by
  unfold pieceSum
  rw [ite_eq_left hx]

theorem E_add (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t => ‖g t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (sf : D.Summ f) (sg : D.Summ g) (x : ℝ) :
    D.E (f + g) x = D.E f x + D.E g x := by
  unfold E
  split_ifs with hx1
  · rw [← sf.1.tsum_add sg.1]
    exact tsum_congr fun j => D.block_add hd hL 1 Nat.one_le_two_pow hf hfm hg hgm one_pos
  · rcases lt_or_ge x D.L with hxL | hxL
    · rw [D.pieceSum_low _ hxL, D.pieceSum_low _ hxL, D.pieceSum_low _ hxL, add_zero]
    · obtain ⟨I, hI, hxI⟩ := D.exists_piece hL hxL
      rw [D.pieceSum_eq hL _ hI hxI, D.pieceSum_eq hL _ hI hxI, D.pieceSum_eq hL _ hI hxI]
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hL) hxL
      rw [← (sf.2 I hI x hxI).tsum_add (sg.2 I hI x hxI)]
      exact tsum_congr fun j => D.localErr_add (D.X_nonneg hL I)
        (fun y hy => D.block_add hd hL _ Nat.one_le_two_pow hf hfm hg hgm hy) hx0

theorem E_smul (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (sf : D.Summ f) (c : ℝ) (x : ℝ) :
    D.E (c • f) x = c • D.E f x := by
  unfold E
  split_ifs with hx1
  · rw [← sf.1.tsum_const_smul c]
    exact tsum_congr fun j => D.block_smul hd hL 1 Nat.one_le_two_pow hf hfm c one_pos
  · rcases lt_or_ge x D.L with hxL | hxL
    · rw [D.pieceSum_low _ hxL, D.pieceSum_low _ hxL, smul_zero]
    · obtain ⟨I, hI, hxI⟩ := D.exists_piece hL hxL
      rw [D.pieceSum_eq hL _ hI hxI, D.pieceSum_eq hL _ hI hxI]
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hL) hxL
      rw [← (sf.2 I hI x hxI).tsum_const_smul c]
      exact tsum_congr fun j => D.localErr_smul (D.X_nonneg hL I) c
        (fun y hy => D.block_smul hd hL _ Nat.one_le_two_pow hf hfm c hy) hx0

end Data

end Selberg.Interpolation
