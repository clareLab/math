module

public import SelbergOrthogonality.Interpolation.JIdent
public import SelbergOrthogonality.FixedPoint.MasterSigned
public import SelbergOrthogonality.Interpolation.Conj

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter Topology
open scoped Classical ENNReal ComplexConjugate

namespace Selberg.Interpolation

theorem tau_le {d : ℕ} (hd : 5 ≤ d) : 0 < tau d ∧ tau d ≤ constructionVarpi := by
  have h : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 100 * (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  unfold tau constructionVarpi
  refine ⟨div_pos one_pos hp, ?_⟩
  rw [div_le_div_iff₀ hp (by norm_num)]
  nlinarith

theorem rpow_comb {X η : ℝ} (hX : 0 < X) : X ^ η * X * X ^ (-3 : ℝ) = X ^ (-(2 - η)) := by
  rw [← rpow_add_one hX.ne', ← rpow_add hX]
  congr 1
  ring

theorem rpow_comb2 {X : ℝ} (hX : 0 < X) : X * X ^ (-3 : ℝ) = X ^ (-2 : ℝ) := by
  rw [mul_comm, ← rpow_add_one hX.ne']
  norm_num

namespace Data

variable (D : Data)

theorem Jt_ret {z : Idx → Fin 2 → ℂ} {I : Idx} (hI : D.Retained I) : D.Jt z I = D.Jp I (z I) := by
  funext x
  unfold Jt
  rw [ite_eq_left hI]

theorem Jt_nret {z : Idx → Fin 2 → ℂ} {I : Idx} (hI : ¬ D.Retained I) : D.Jt z I = 0 := by
  funext x
  unfold Jt
  rw [ite_eq_right hI]
  rfl

end Data

theorem klim_exists {d : ℕ} (hd : 5 ≤ d) {ε C1 C2 C3 Cb η CA : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) (hCb : 0 ≤ Cb) (hη0 : 0 < η)
    (hη : η ≤ tau d / 16) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ L₀ : ℕ, ∀ D : Data, D.d = d → L₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 → ShortB D.b Cb ε → (∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) →
      (∀ m, ‖D.A m‖ ≤ CA * m) →
      ∃ k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ), UGood D δ ∧
        Selberg.FixedPoint.KHyp D k (2 * CJ Cb η) ∧ Selberg.FixedPoint.KLim D k δ ∧
        ((∀ m, conj (D.A m) = D.A m) → (∀ m, conj (D.b m) = D.b m) → conj D.w = D.w →
          ∀ I z, k I (star z) =ᵐ[volume.restrict (Ioi 0)] fun x => conj (k I z x)) := by
  obtain ⟨hτ0, hτv⟩ := tau_le hd
  have hv0 : (0 : ℝ) ≤ constructionVarpi := by unfold constructionVarpi; norm_num
  have hv4 : constructionVarpi ≤ 1 / 4 := by unfold constructionVarpi; norm_num
  have hv10 : constructionVarpi ≤ 1 / 10 := by unfold constructionVarpi; norm_num
  have hvτ : constructionVarpi ≤ 1 / 1000 := by unfold constructionVarpi; norm_num
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨L₁, hU⟩ := ugood_exists hd hC1 hC2 hC3 hε0 hε hCb (η := η) (by linarith) hδ0
  obtain ⟨L₂, -, hpf⟩ := pieceOK_eventually
  refine ⟨max L₁ L₂, fun D hDd hL hadm hE hsh hbg hA => ?_⟩
  have hU' : UGood D δ := hU D hDd (le_trans (le_max_left _ _) hL) hadm hE hbg
  have hLD : 1 ≤ D.L := hU'.hL
  have hσ0 : 0 ≤ tau D.d := by rw [hDd]; exact hτ0.le
  have hσ : tau D.d ≤ 1 / 4 := by rw [hDd]; linarith
  have hJ : JGood D Cb ε η (tau D.d) :=
    { short := hsh
      growth := hbg
      hCb := hCb
      hε0 := hε0
      hε := by linarith
      hη0 := hη0
      hη1 := hη1
      hησ := by rw [hDd]; exact hη
      hσv := by rw [hDd]; exact hτv
      pieces := hpf D (le_trans (le_max_right _ _) hL) hadm }
  refine ⟨D.klin hU' hσ0 hσ hδ, hU', ?_, ?_,
    fun hA' hb' hw' I z => D.klin_conj hA' hb' hw' hLD hJ hU' hσ0 hσ hδ I z⟩
  · refine ⟨fun I hI => D.klin_ret hU' hσ0 hσ hδ hI, fun I z => ?_, fun I z => ?_,
      fun I hI z => ?_, fun I hI z => ?_⟩
    · by_cases hI : D.Retained I
      · have hae := D.klin_ae hLD hJ hU' hσ0 hσ hδ hI z
        refine ⟨(sp_aesm _).congr hae.symm, Integrable.congr (sp_int_a (D.KI hU' hσ0 hσ hδ I z)) ?_⟩
        filter_upwards [hae] with x hx
        rw [hx]
      · rw [D.klin_ret hU' hσ0 hσ hδ hI, LinearMap.zero_apply]
        exact Selberg.FixedPoint.finNorm_zero _
    · by_cases hI : D.Retained I
      · have hae := D.klin_ae hLD hJ hU' hσ0 hσ hδ hI z
        refine ⟨(sp_aesm _).congr hae.symm, Integrable.congr (sp_int_b (D.KI hU' hσ0 hσ hδ I z)) ?_⟩
        filter_upwards [hae] with x hx
        rw [hx]
      · rw [D.klin_ret hU' hσ0 hσ hδ hI, LinearMap.zero_apply]
        exact Selberg.FixedPoint.finNorm_zero _
    · rw [tn_congr (D.klin_ae hLD hJ hU' hσ0 hσ hδ hI z)]
      exact (D.KI_bounds hLD hJ hU' hσ0 hσ hδ hI z).1
    · rw [tn_congr (D.klin_ae hLD hJ hU' hσ0 hσ hδ hI z)]
      exact (D.KI_bounds hLD hJ hU' hσ0 hσ hδ hI z).2
  refine ⟨fun g hg => ⟨⟨D.U_aesm hU' hg.1, (D.U_tn hU' hg.2 hg.1 hv0 hv4).1⟩,
      ⟨D.U_aesm hU' hg.1, (D.U_tn hU' hg.2 hg.1 hσ0 hσ).1⟩⟩, fun g h hg hh => ?_,
    fun g hg => ⟨(D.U_tn hU' hg.2 hg.1 hv0 hv4).2, (D.U_tn hU' hg.2 hg.1 hσ0 hσ).2⟩, fun f hf => ?_⟩
  · have hh2 : IntegrableOn (fun t => ‖((-1 : ℝ) • h) t‖ * t ^ (-constructionVarpi)) (Ioi 0) := by
      refine hh.2.congr_fun (fun t _ => ?_) measurableSet_Ioi
      rw [Pi.smul_apply, norm_smul]
      norm_num
    have e : g - h = g + (-1 : ℝ) • h := by
      funext x
      simp [sub_eq_add_neg]
    rw [e]
    filter_upwards [D.U_add_ae hU' hg.2 hg.1 hh2 (hh.1.const_smul _)] with x hx
    rw [hx, D.U_smul hU' hh.2 hh.1, neg_smul, one_smul, ← sub_eq_add_neg]
  obtain ⟨-, -, C, hC⟩ := hf
  set z := D.mom (fun p => D.S f p) with hzd
  set B := CA * C * ∑' m : ℕ, 1 / (m : ℝ) ^ 3 with hBd
  have hC0 : 0 ≤ C := by simpa using hC 0 le_rfl
  have hCA : 0 ≤ CA := by
    have := hA 1
    rw [Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hCA hC0) (tsum_nonneg fun m => by positivity)
  have hz : ∀ I, D.Retained I → ‖z I‖ ≤ 2 * B * D.X I ^ (-3 : ℝ) := by
    intro I hI
    obtain ⟨hX, hH, hHX, -⟩ := hJ.pieces I hI
    refine D.mom_le I hX.le hH hHX hB0 fun p hp => ?_
    exact D.S_le hA hC (by have : (0 : ℝ) < D.X I := by linarith
                           linarith)
  have hc := CJ_nonneg hCb hη0
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  set c : Idx → ℝ := fun I => if D.Retained I then
      CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z I‖ +
        CJ Cb η * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) * ‖z I‖ else 0 with hcd
  have hc0 : ∀ I, 0 ≤ c I := by
    intro I
    simp only [hcd]
    split_ifs with hI
    · obtain ⟨hX, -⟩ := hJ.pieces I hI
      have hX0 : 0 < D.X I := by linarith
      have hlog := Real.log_nonneg hX.le
      have h1 := rpow_nonneg hX0.le (-(3 * constructionVarpi / 16))
      have h2 := rpow_nonneg hX0.le (-(3 * tau D.d / 16))
      positivity
    · exact le_rfl
  have hcs : Summable c := by
    refine Summable.of_nonneg_of_le hc0 (fun I => ?_) ((D.ret_summable hLD (s := 2) one_lt_two).mul_left
      (4 * CJ Cb η * B))
    simp only [hcd]
    split_ifs with hI
    · obtain ⟨hX, -⟩ := hJ.pieces I hI
      have hX0 : 0 < D.X I := by linarith
      have hlog := Real.log_nonneg hX.le
      have hlX : Real.log (D.X I) ≤ D.X I := by linarith [Real.log_le_sub_one_of_pos hX0]
      have hza := hz I hI
      have hzn := norm_nonneg (z I)
      have p1 : D.X I ^ (-(3 * constructionVarpi / 16)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos hX.le (by linarith)
      have p2 : D.X I ^ (-(3 * tau D.d / 16)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos hX.le (by linarith)
      have q1 := rpow_nonneg hX0.le (-(3 * constructionVarpi / 16))
      have q2 := rpow_nonneg hX0.le (-(3 * tau D.d / 16))
      have hlz : Real.log (D.X I) * ‖z I‖ ≤ 2 * B * D.X I ^ (-2 : ℝ) := by
        rw [← rpow_comb2 hX0]
        have := mul_le_mul hlX hza hzn hX0.le
        nlinarith
      have hlz0 : 0 ≤ Real.log (D.X I) * ‖z I‖ := mul_nonneg hlog hzn
      have e1 : CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z I‖ ≤
          CJ Cb η * (2 * B * D.X I ^ (-2 : ℝ)) := by
        have := mul_le_mul p1 hlz hlz0 zero_le_one
        calc _ = CJ Cb η * (D.X I ^ (-(3 * constructionVarpi / 16)) * (Real.log (D.X I) * ‖z I‖)) := by ring
          _ ≤ CJ Cb η * (1 * (2 * B * D.X I ^ (-2 : ℝ))) := mul_le_mul_of_nonneg_left this hc
          _ = _ := by ring
      have e2 : CJ Cb η * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) * ‖z I‖ ≤
          CJ Cb η * (2 * B * D.X I ^ (-2 : ℝ)) := by
        have := mul_le_mul p2 hlz hlz0 zero_le_one
        calc _ = CJ Cb η * (D.X I ^ (-(3 * tau D.d / 16)) * (Real.log (D.X I) * ‖z I‖)) := by ring
          _ ≤ CJ Cb η * (1 * (2 * B * D.X I ^ (-2 : ℝ))) := mul_le_mul_of_nonneg_left this hc
          _ = _ := by ring
      linarith
    · simp
  set G : Idx → ℝ := fun I => if D.Retained I then
      32 * gramK * Cb * B * D.X I ^ (-(2 - η)) else 0 with hGd
  have hG0 : ∀ I, 0 ≤ G I := by
    intro I
    simp only [hGd]
    split_ifs with hI
    · have := rpow_nonneg (D.X_nonneg hLD I) (-(2 - η))
      positivity
    · exact le_rfl
  have hGs : Summable G := by
    refine Summable.of_nonneg_of_le hG0 (fun I => ?_)
      ((D.ret_summable hLD (s := 2 - η) (by linarith)).mul_left (32 * gramK * Cb * B))
    simp only [hGd]
    split_ifs <;> simp
  have hGb : ∀ I, D.Retained I →
      16 * gramK * Cb * D.X I ^ η * Real.log (D.X I) * ‖z I‖ ≤ G I := by
    intro I hI
    simp only [hGd, ite_eq_left hI]
    obtain ⟨hX, -⟩ := hJ.pieces I hI
    have hX0 : 0 < D.X I := by linarith
    have hlog := Real.log_nonneg hX.le
    have hlX : Real.log (D.X I) ≤ D.X I := by linarith [Real.log_le_sub_one_of_pos hX0]
    have hza := hz I hI
    have hzn := norm_nonneg (z I)
    have hXη := rpow_nonneg hX0.le η
    have h1 : Real.log (D.X I) * ‖z I‖ ≤ D.X I * (2 * B * D.X I ^ (-3 : ℝ)) :=
      mul_le_mul hlX hza hzn hX0.le
    have h2 : 16 * gramK * Cb * D.X I ^ η * (Real.log (D.X I) * ‖z I‖) ≤
        16 * gramK * Cb * D.X I ^ η * (D.X I * (2 * B * D.X I ^ (-3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [← rpow_comb hX0]
    calc 16 * gramK * Cb * D.X I ^ η * Real.log (D.X I) * ‖z I‖
        = 16 * gramK * Cb * D.X I ^ η * (Real.log (D.X I) * ‖z I‖) := by ring
      _ ≤ 16 * gramK * Cb * D.X I ^ η * (D.X I * (2 * B * D.X I ^ (-3 : ℝ))) := h2
      _ = _ := by ring
  have hmem : ∀ I, D.Retained I → MemLp (D.Jp I (z I)) 1 (spM constructionVarpi (tau D.d)) :=
    fun I hI => D.Jp_memLp hLD hJ hI (z I)
  set Y : Idx → Sp constructionVarpi (tau D.d) := fun I =>
    if D.Retained I then D.Jsp (tau D.d) I (z I) else 0 with hYd
  have hY : ∀ I, (⇑(Y I) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] D.Jt z I := by
    intro I
    by_cases hI : D.Retained I
    · have e : Y I = D.Jsp (tau D.d) I (z I) := ite_eq_left hI
      rw [e, D.Jt_ret hI]
      exact D.Jsp_ae (hmem I hI)
    · have e : Y I = 0 := ite_eq_right hI
      rw [e, D.Jt_nret hI]
      exact ae_sp (Lp.coeFn_zero _ _ _)
  have hb : ∀ I, ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.Jt z I x‖ * wt constructionVarpi (tau D.d) x) ≤
      ENNReal.ofReal (c I) := by
    intro I
    by_cases hI : D.Retained I
    · obtain ⟨hX, hH, hHX, hXH, hYH, hinv⟩ := hJ.pieces I hI
      have e : c I = CJ Cb η * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z I‖ +
          CJ Cb η * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) * ‖z I‖ := ite_eq_left hI
      have hX0 : 0 < D.X I := by linarith
      have hlog := Real.log_nonneg hX.le
      rw [e, D.Jt_ret hI]
      exact lint_wt_split (D.Jp_measurable hLD I (z I)).aestronglyMeasurable
        (by have := rpow_nonneg hX0.le (-(3 * constructionVarpi / 16)); positivity)
        (by have := rpow_nonneg hX0.le (-(3 * tau D.d / 16)); positivity)
        (D.Jp_total hLD I (z I) hJ.short hJ.growth hJ.hCb hJ.hε0 hJ.hε hJ.hη0 hJ.hη1
          (σ := constructionVarpi) (by have := hJ.hησ; have := hJ.hσv; linarith) hv10 hX hH hHX hXH
          hYH hinv)
        (D.Jp_total hLD I (z I) hJ.short hJ.growth hJ.hCb hJ.hε0 hJ.hε hJ.hη0 hJ.hη1
          (σ := tau D.d) hJ.hησ (hJ.hσv.trans hv10) hX hH hHX hXH hYH hinv)
    · rw [D.Jt_nret hI]
      simp
  have hpt : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Summable (fun I => ‖D.Jt z I x‖) ∧ D.J z x = ∑' I, D.Jt z I x := by
    refine Eventually.of_forall fun x => ?_
    by_cases hxL : x < D.L
    · have h0 : ∀ I, D.Jt z I x = 0 := fun I => D.Jt_low z I hxL
      simp only [h0, norm_zero, tsum_zero]
      refine ⟨summable_zero, ?_⟩
      unfold Data.J
      rw [ite_eq_left hxL]
    · exact D.J_eq hLD hbg hCb hη0.le hη1 z hJ.pieces hG0 hGs hGb (not_lt.mp hxL)
  obtain ⟨Z, hZ, hZJ⟩ := hasSum_sp (fun I => (D.Jt_measurable hLD z I).aestronglyMeasurable)
    hc0 hcs hb hpt Y hY
  set Kv := D.Kinv hU' hσ0 hσ hδ with hKv
  have hKsum : HasSum (fun I => Kv (Y I)) (Kv Z) := hZ.mapL Kv
  have hkI : ∀ I, (D.klin hU' hσ0 hσ hδ I (z I)) =ᵐ[volume.restrict (Ioi 0)] ⇑(Kv (Y I)) := by
    intro I
    by_cases hI : D.Retained I
    · have e : Y I = D.Jsp (tau D.d) I (z I) := ite_eq_left hI
      rw [e]
      exact D.klin_ae hLD hJ hU' hσ0 hσ hδ hI (z I)
    · have e : Y I = 0 := ite_eq_right hI
      rw [e, map_zero, D.klin_ret hU' hσ0 hσ hδ hI, LinearMap.zero_apply]
      exact (ae_sp (Lp.coeFn_zero _ _ _)).symm
  refine ⟨⇑(Kv Z), ⟨sp_aesm _, sp_int_a _⟩, ⟨sp_aesm _, sp_int_b _⟩, ?_, ?_⟩
  · have hn : Tendsto (fun s : Finset Idx => ‖Kv Z - ∑ I ∈ s, Kv (Y I)‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hKsum)
      simp only [norm_sub_rev] at this
      exact this
    have hae : ∀ s : Finset Idx, (⇑(Kv Z) - ∑ I ∈ s, D.klin hU' hσ0 hσ hδ I (z I)) =ᵐ[volume.restrict (Ioi 0)]
        ⇑(Kv Z - ∑ I ∈ s, Kv (Y I)) := by
      intro s
      filter_upwards [ae_sp (Lp.coeFn_sub (Kv Z) (∑ I ∈ s, Kv (Y I))), coeFn_fsum s (fun I => Kv (Y I)),
        ae_all_iff.mpr hkI] with x h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2, Finset.sum_apply, Finset.sum_apply]
      simp only [h3]
    intro σ hσm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσm
    rcases hσm with rfl | rfl
    · refine squeeze_zero (fun s => Selberg.FixedPoint.tn_nonneg _ _) (fun s => ?_) hn
      rw [tn_congr (hae s)]
      exact testNorm_le_sp_a _
    · refine squeeze_zero (fun s => Selberg.FixedPoint.tn_nonneg _ _) (fun s => ?_) hn
      rw [tn_congr (hae s)]
      exact testNorm_le_sp_b _
  · have hGeq : Kv Z = Z + D.Uop hU' hσ0 hσ (Kv Z) := D.Kinv_eq hU' hσ0 hσ hδ Z
    have e : (⇑(Kv Z) : ℝ → ℂ) = ⇑(Z + D.Uop hU' hσ0 hσ (Kv Z)) := by rw [← hGeq]
    filter_upwards [ae_sp (Lp.coeFn_add Z (D.Uop hU' hσ0 hσ (Kv Z))), hZJ,
      D.Ufun_ae hU' hσ0 hσ (Kv Z)] with x h1 h2 h3
    have e2 : (⇑(Kv Z) : ℝ → ℂ) x = ⇑(Z + D.Uop hU' hσ0 hσ (Kv Z)) x := congrFun e x
    rw [e2, h1, Pi.add_apply, h2, D.Uop_apply, h3]

end Selberg.Interpolation
