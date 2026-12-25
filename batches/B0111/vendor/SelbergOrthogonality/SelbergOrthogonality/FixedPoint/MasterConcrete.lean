module

public import SelbergDefinitions.FixedPoint.MasterConcrete
public import SelbergOrthogonality.FixedPoint.MasterOps
public import SelbergOrthogonality.FixedPoint.Finish
public import SelbergOrthogonality.MainFinish.Root

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped Classical Topology ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

section Bounds

variable {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK : ℝ} {L : ℕ}

theorem mc_V (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK) : ∀ g, |Vc D k CK ς g| ≤ ‖g‖ :=
  Vc_norm hd hL hCK hς hk

theorem mc_K_ret (hDL : D.L = L) (hL : 1 ≤ L) : ∀ I, ¬ RetI L I → Kc D CK I = 0 := by
  intro I hI
  unfold Kc wgt
  rw [ite_eq_right fun h => hI (retI_of_retained hDL hL h)]
  ext1 z
  rw [weightedSingle_apply, zero_smul]
  simp

theorem mc_K (hDL : D.L = L) (hL : 1 ≤ L) (hCK : 0 ≤ CK) :
    ∀ I, RetI L I → ∀ z, ‖Kc D CK I z‖ ≤
      CK * Xof L I ^ (-(3 * tau D.d / 16)) * Real.log (Xof L I) * ‖z‖ := by
  intro I hI z
  have hR := retained_of_retI hDL hI
  have hL1 : 1 ≤ D.L := hDL ▸ hL
  unfold Kc
  rw [norm_weightedSingle I (wgt_nonneg hL1 hCK I)]
  unfold wgt
  rw [ite_eq_left hR, X_eq hDL]

theorem mc_Ev_one (hd : 4 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) (hE : ELin D) (hk : KHyp D k CK)
    {CE : ℝ} (hCE : 0 ≤ CE) (hEB : EBound D CE) : ∀ g, ‖Evc D k CK 1 g‖ ≤ CE * ‖g‖ :=
  Evc_norm hd hL hCK hE hk 1 hCE (fun g hg => by simpa using hEB.one g hg)

theorem mc_Ev_piece (hDL : D.L = L) (hd : 4 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) (hE : ELin D)
    (hk : KHyp D k CK) {CE : ℝ} (hCE : 0 ≤ CE) (hEB : EBound D CE) :
    ∀ a, ∀ ij ∈ retFin L a, ∀ n : ℕ, (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 →
      ∀ g, ‖Evc D k CK n g‖ ≤ CE * lvP L a ^ (-(lam ij.1) - 0.004) * ‖g‖ := by
  intro a ij hij n hn
  have hR : D.Retained (a, ij) := retained_of_retI hDL hij
  have hx : (n : ℝ) ∈ mainLevels.piece (D.bigP a) ij.1 ij.2 := by
    subst hDL
    exact hn
  have hP1 : 1 ≤ lvP L a := lvP_one (hDL ▸ hL) a
  have hXP : lvP L a ≤ D.X (a, ij) := by
    rw [X_eq hDL]
    exact mainLevels.left_ge (by linarith) _ _
  have hpow : D.X (a, ij) ^ (-lam ij.1 - 4 / 1000) ≤ lvP L a ^ (-(lam ij.1) - 0.004) := by
    rw [show -(lam ij.1) - 0.004 = -lam ij.1 - 4 / 1000 by norm_num]
    exact rpow_le_rpow_of_nonpos (by linarith) hXP (by linarith [lam_nonneg ij.1])
  have hB0 : 0 ≤ CE * lvP L a ^ (-(lam ij.1) - 0.004) := by
    have : 0 ≤ lvP L a ^ (-(lam ij.1) - 0.004) := rpow_nonneg (by linarith) _
    positivity
  refine Evc_norm hd hL hCK hE hk n hB0 (fun g hg => ?_)
  refine (hEB.piece g hg (a, ij) hR n hx).trans ?_
  have := tn_nonneg constructionVarpi g
  gcongr

end Bounds

theorem rootSign_eq (d L : ℕ) : ((rootSign d L : ℝ) : ℂ) = twistRoot d L PrimChar.one := by
  exact Complex.conj_eq_iff_re.mp (Selberg.MainFinish.twistRoot_one_conj d L)

theorem rootSign_cases (d L : ℕ) : rootSign d L = 1 ∨ rootSign d L = -1 := by
  have hn : ‖twistRoot d L PrimChar.one‖ = 1 := (baseArch d L).hr
  rw [← rootSign_eq, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases abs_eq (zero_le_one) |>.mp hn with h | h
  · exact Or.inl h
  · exact Or.inr h

def Sample (d : ℕ) (f : ℝ → ℂ) : Prop :=
  FinNorm constructionVarpi f ∧ FinNorm (tau d) f ∧ ∃ C, ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C

def Recovers (D : Data) (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (f : ℝ → ℂ) : Prop :=
  ∀ σ ∈ ({constructionVarpi, tau D.d} : Set ℝ),
    Tendsto (fun s : Finset Idx => testNorm σ (f - ∑ I ∈ s, k I (D.mom (fun p => D.S f p) I)))
      atTop (𝓝 0)

theorem hasSum_V_of_tendsto {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} (hkf : ∀ I z, FinNorm (tau d) (k I z)) {F : ℝ → ℂ}
    (hF : FinNorm (tau d) F) (zz : Idx → Fin 2 → ℂ)
    (hlim : Tendsto (fun s : Finset Idx => testNorm (tau d) (F - ∑ I ∈ s, k I (zz I))) atTop (𝓝 0)) :
    HasSum (fun I => recFunctional d L e ς (k I (zz I))) (recFunctional d L e ς F) := by
  have key : ∀ s : Finset Idx, ‖∑ I ∈ s, recFunctional d L e ς (k I (zz I)) -
      recFunctional d L e ς F‖ ≤ testNorm (tau d) (F - ∑ I ∈ s, k I (zz I)) := by
    intro s
    have hs : FinNorm (tau d) (∑ I ∈ s, k I (zz I)) := FinNorm.sum s fun I => hkf I (zz I)
    rw [← recFunctional_sum hd L e hς s (fun I => hkf I (zz I)),
      ← recFunctional_sub hd L e hς hs hF, Real.norm_eq_abs, tn_sub_comm]
    exact recFunctional_abs_le hd L e hς (hs.sub hF)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun s => norm_nonneg _) key hlim)

theorem hasSum_E_of_tendsto {D : Data} (hE : ELin D) {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)}
    (hkf : ∀ I z, FinNorm constructionVarpi (k I z)) {F : ℝ → ℂ}
    (hF : FinNorm constructionVarpi F) (zz : Idx → Fin 2 → ℂ) (x : ℝ) {B : ℝ}
    (hB : ∀ g, FinNorm constructionVarpi g → ‖D.E g x‖ ≤ B * testNorm constructionVarpi g)
    (hlim : Tendsto (fun s : Finset Idx => testNorm constructionVarpi (F - ∑ I ∈ s, k I (zz I)))
      atTop (𝓝 0)) :
    HasSum (fun I => D.E (k I (zz I)) x) (D.E F x) := by
  have key : ∀ s : Finset Idx, ‖∑ I ∈ s, D.E (k I (zz I)) x - D.E F x‖ ≤
      B * testNorm constructionVarpi (F - ∑ I ∈ s, k I (zz I)) := by
    intro s
    have hs : FinNorm constructionVarpi (∑ I ∈ s, k I (zz I)) :=
      FinNorm.sum s fun I => hkf I (zz I)
    rw [← hE.sum s (fun I => hkf I (zz I)), ← hE.sub hs hF, tn_sub_comm]
    exact hB _ (hs.sub hF)
  have hlim' := hlim.const_mul B
  rw [mul_zero] at hlim'
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun s => norm_nonneg _) key hlim')

theorem finNorm_const_mul {σ : ℝ} {g : ℝ → ℂ} (hg : FinNorm σ g) (c : ℂ) :
    FinNorm σ (fun x => c * g x) := by
  refine ⟨hg.1.const_mul c,
    IntegrableOn.congr_fun (hg.2.const_mul ‖c‖) (fun t _ => ?_) measurableSet_Ioi⟩
  simp only [norm_mul]
  ring

theorem profile_finNorm {d : ℕ} (hd : 2 ≤ d) (L e : ℕ) {σ : ℝ} (hσ : σ < 1) {c : ℝ}
    (hc : 0 < c) : FinNorm σ (fun x => (twistGammaProfile d L e (x * c) : ℂ)) := by
  refine ⟨(Complex.measurable_ofReal.comp ((twistGammaProfile_measurable d L e).comp
    (measurable_id.mul_const c))).aestronglyMeasurable, ?_⟩
  have hm : MellinConvergent (fun x => (twistGammaProfile d L e (c * x) : ℂ))
      ((1 - σ : ℝ) : ℂ) :=
    (MellinConvergent.comp_mul_left hc).mpr
      (twistGammaProfile_hasMellin hd L e (s := ((1 - σ : ℝ) : ℂ)) (by simp; linarith)).1
  refine IntegrableOn.congr_fun hm.norm (fun x hx => ?_) measurableSet_Ioi
  have hp : 0 < x := hx
  have hre : ((((1 - σ : ℝ) : ℂ) - 1).re) = -σ := by simp
  simp only []
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hp, hre, mul_comm c x, mul_comm]

theorem pow4_exp_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → t ^ 4 * Real.exp (-b * t ^ a) ≤ M := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 / a) b hb
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨max 1 (max S 0 ^ (4 / a)), le_max_of_le_left zero_le_one, fun t ht => ?_⟩
  have hs0 : 0 ≤ t ^ a := rpow_nonneg ht _
  have heq : t ^ 4 = (t ^ a) ^ (4 / a) := by
    rw [← rpow_mul ht, mul_div_cancel₀ _ ha.ne', show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
  rw [heq]
  by_cases h : S ≤ t ^ a
  · exact (hS _ h).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : (t ^ a) ^ (4 / a) ≤ max S 0 ^ (4 / a) :=
      rpow_le_rpow hs0 ((not_le.mp h).le.trans (le_max_left _ _)) (by positivity)
    have h2 : Real.exp (-b * t ^ a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    calc (t ^ a) ^ (4 / a) * Real.exp (-b * t ^ a) ≤ (t ^ a) ^ (4 / a) * 1 :=
          mul_le_mul_of_nonneg_left h2 (rpow_nonneg hs0 _)
      _ ≤ max S 0 ^ (4 / a) := by rw [mul_one]; exact h1

theorem profile_decay {d : ℕ} (hd : 2 ≤ d) (L e : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖(twistGammaProfile d L e (x * c) : ℂ)‖ ≤ C := by
  obtain ⟨-, b, C, hb, hC, hg⟩ := twistGammaProfile_decay hd L e
  have ha : 0 < ((d : ℝ) / 2)⁻¹ := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  obtain ⟨M, hM, hMb⟩ := pow4_exp_bound ha hb
  refine ⟨C * c⁻¹ ^ 4 * M, by positivity, fun x hx => ?_⟩
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  have hxc : 0 < x * c := mul_pos hpos hc
  rw [Complex.norm_real]
  have h1 := hg (x * c) hxc
  have h2 := hMb (x * c) hxc.le
  have hx4 : x ^ 4 = c⁻¹ ^ 4 * (x * c) ^ 4 := by
    field_simp
  rw [hx4]
  calc c⁻¹ ^ 4 * (x * c) ^ 4 * ‖twistGammaProfile d L e (x * c)‖
      ≤ c⁻¹ ^ 4 * (x * c) ^ 4 * (C * Real.exp (-b * (x * c) ^ ((d : ℝ) / 2)⁻¹)) := by
        gcongr
    _ = C * c⁻¹ ^ 4 * ((x * c) ^ 4 * Real.exp (-b * (x * c) ^ ((d : ℝ) / 2)⁻¹)) := by ring
    _ ≤ C * c⁻¹ ^ 4 * M := by gcongr

theorem theta_one {d L e : ℕ} {w : ℂ} (hw : conj w = w) (y : ℝ) :
    twistThetaTest (twistGammaProfile d L e) 1 y w 1 = recTestMinus d L e w y := by
  funext x
  simp [twistThetaTest, recTestMinus, recPsi, hw]

theorem theta_I {d L e : ℕ} {w : ℂ} (hw : conj w = w) (y : ℝ) :
    twistThetaTest (twistGammaProfile d L e) 1 y w Complex.I = recTestPlus d L e w y := by
  funext x
  simp [twistThetaTest, recTestPlus, recPsi, hw]
  ring

theorem theta_sample {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) (w : ℂ) {y : ℝ} (hy : 0 < y) (phase : ℂ) :
    Sample d (twistThetaTest (twistGammaProfile d L e) 1 y w phase) := by
  have hd2 : 2 ≤ d := by omega
  set K : ℂ := conj phase * conj w * ((y⁻¹ : ℝ) : ℂ)
  have hF : twistThetaTest (twistGammaProfile d L e) 1 y w phase =
      (fun x => phase * (twistGammaProfile d L e (x * y) : ℂ)) -
        (fun x => K * (twistGammaProfile d L e (x * y⁻¹) : ℂ)) := by
    funext x
    simp only [twistThetaTest, div_one, Pi.sub_apply, K]
  have hτ1 : tau d < 1 := by
    have := recTau_le hd2
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (4 * ((d : ℝ) / 2)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hv1 : constructionVarpi < 1 := by unfold constructionVarpi; norm_num
  rw [hF]
  refine ⟨(finNorm_const_mul (profile_finNorm hd2 L e hv1 hy) phase).sub
      (finNorm_const_mul (profile_finNorm hd2 L e hv1 (inv_pos.mpr hy)) K),
    (finNorm_const_mul (profile_finNorm hd2 L e hτ1 hy) phase).sub
      (finNorm_const_mul (profile_finNorm hd2 L e hτ1 (inv_pos.mpr hy)) K), ?_⟩
  obtain ⟨C1, hC1, h1⟩ := profile_decay hd2 L e hy
  obtain ⟨C2, hC2, h2⟩ := profile_decay hd2 L e (inv_pos.mpr hy)
  refine ⟨‖phase‖ * C1 + ‖K‖ * C2, fun x hx => ?_⟩
  have hx4 : 0 ≤ x ^ 4 := by positivity
  simp only [Pi.sub_apply]
  calc x ^ 4 * ‖phase * (twistGammaProfile d L e (x * y) : ℂ) -
        K * (twistGammaProfile d L e (x * y⁻¹) : ℂ)‖
      ≤ x ^ 4 * (‖phase‖ * ‖(twistGammaProfile d L e (x * y) : ℂ)‖ +
          ‖K‖ * ‖(twistGammaProfile d L e (x * y⁻¹) : ℂ)‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    _ = ‖phase‖ * (x ^ 4 * ‖(twistGammaProfile d L e (x * y) : ℂ)‖) +
          ‖K‖ * (x ^ 4 * ‖(twistGammaProfile d L e (x * y⁻¹) : ℂ)‖) := by ring
    _ ≤ ‖phase‖ * C1 + ‖K‖ * C2 := by
        gcongr
        · exact h1 x hx
        · exact h2 x hx

theorem wgt_le {D : Data} (hL : 1 ≤ D.L) {CK : ℝ} (hCK : 0 ≤ CK) (hτ : 0 < tau D.d) (I : Idx) :
    wgt D CK I ≤ CK / (3 * tau D.d / 16) := by
  have hs : 0 < 3 * tau D.d / 16 := by positivity
  unfold wgt
  split_ifs
  · have hX := X_ge_one hL I
    have hX0 : 0 < D.X I := by linarith
    have hlog := Real.log_le_rpow_div hX0.le hs
    have hp : 0 ≤ D.X I ^ (-(3 * tau D.d / 16)) := rpow_nonneg hX0.le _
    calc CK * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I)
        ≤ CK * D.X I ^ (-(3 * tau D.d / 16)) * (D.X I ^ (3 * tau D.d / 16) / (3 * tau D.d / 16)) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hCK hp)
      _ = CK / (3 * tau D.d / 16) := by
          rw [rpow_neg hX0.le]
          have : 0 < D.X I ^ (3 * tau D.d / 16) := rpow_pos_of_pos hX0 _
          field_simp
  · positivity

theorem master_reduce {S : LocalData} {ε : ℕ → ℤˣ} {u : Idx → Fin 2 → ℂ} {D : Data}
    (hd : 4 ≤ D.d) (hL : 2 ≤ D.L) (hDA : D.A = eulerCoeff (initFactor S ε))
    {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK CE CA Cf ς : ℝ} (hCK : 0 < CK) (hCE : 0 ≤ CE)
    (hς : ς = 1 ∨ ς = -1) (hk : KHyp D k CK) (hE : ELin D) (hEB : EBound D CE)
    (hA : ∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m)
    {f : ℝ → ℂ} (hf : ∀ n : ℕ, (n : ℝ) ^ 4 * ‖f n‖ ≤ Cf)
    (hMF : MasterEq S D.L ε u (Kc D CK) (Vc D k CK ς) (Evc D k CK) (dop D.L) fun n : ℕ => f n)
    {g : ℝ → ℂ} (hg1 : FinNorm constructionVarpi g) (hg2 : FinNorm (tau D.d) g)
    (hlim : ∀ σ ∈ ({constructionVarpi, tau D.d} : Set ℝ),
      Tendsto (fun s : Finset Idx =>
        testNorm σ (g - ∑ I ∈ s, k I (D.mom (fun p => D.S f p) I))) atTop (𝓝 0)) :
    (∑' n : ℕ, localCoeff S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n * f n).re =
      recFunctional D.d D.L D.e ς g + (∑' n : ℕ, rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n *
        (D.S f n - D.E g n - D.Dz (D.mom fun p => D.S f p) n)).re := by
  have hd3 : 3 ≤ D.d := by omega
  have hL1 : 1 ≤ D.L := by omega
  unfold MasterEq at hMF
  rw [hMF]
  have hG : ∀ n : ℕ, (∑' m, eulerCoeff (initFactor S ε) m * f ((m * n : ℕ) : ℝ)) = D.S f n :=
    fun n => by rw [← hDA]; exact S_eq D f n
  simp only [hG]
  set zz := D.mom (fun p => D.S f p) with hzz
  have hKz : ∀ I, Kc D CK I (momA (pieceOf D.L) (vOf D.L) D.L (fun n => D.S f n) I) =
      Kc D CK I (zz I) := by
    intro I
    by_cases hI : RetI D.L I
    · rw [momA_eq_mom rfl hL1 hI]
    · rw [mc_K_ret rfl hL1 I hI]
      simp
  have hDz : ∀ n I, dop D.L I n (momA (pieceOf D.L) (vOf D.L) D.L (fun n => D.S f n) I) =
      dop D.L I n (zz I) := by
    intro n I
    by_cases hI : InPiece D.L I n
    · rw [momA_eq_mom rfl hL1 hI.1]
    · rw [dop_zero hI]
      simp
  simp only [hKz, hDz, tsum_dop rfl hL1]
  have hτ : 0 < tau D.d := recTau_pos (by omega)
  have hGs : Summable fun p : ℕ => ‖D.S f p‖ := by
    have h := G_summable (f := fun n : ℕ => f n) hA hf
    simpa only [hG] using h
  have hms := mom_summable (idx := pieceOf D.L) (fun p _ hpL => vOf_mem hL1 hpL) hGs
  have hKs : Summable fun I => Kc D CK I (zz I) := by
    refine Summable.of_norm_bounded (hms.mul_left (CK / (3 * tau D.d / 16))) fun I => ?_
    unfold Kc
    rw [norm_weightedSingle I (wgt_nonneg hL1 hCK.le I)]
    by_cases hI : D.Retained I
    · have h := momA_eq_mom (D := D) rfl hL1 (retI_of_retained rfl hL1 hI)
        (fun p : ℕ => D.S f p)
      have h' : ‖zz I‖ = ‖momA (pieceOf D.L) (vOf D.L) D.L (fun p : ℕ => D.S f p) I‖ := by
        rw [h]
      rw [h']
      exact mul_le_mul_of_nonneg_right (wgt_le hL1 hCK.le hτ I) (norm_nonneg _)
    · have : wgt D CK I = 0 := by unfold wgt; rw [ite_eq_right hI]
      rw [this, zero_mul]
      positivity
  have hV : Vc D k CK ς (∑' I, Kc D CK I (zz I)) = recFunctional D.d D.L D.e ς g := by
    rw [ContinuousLinearMap.map_tsum _ hKs]
    simp only [Vc_Kc hd3 hL hCK hς hk]
    exact (hasSum_V_of_tendsto hd3 D.L D.e hς hk.fint hg2 zz (hlim _ (by simp))).tsum_eq
  have hEv : ∀ n : ℕ, Evc D k CK n (∑' I, Kc D CK I (zz I)) = D.E g n := by
    intro n
    obtain ⟨B, -, hB⟩ := ebound_at hL1 hCE hEB n
    rw [ContinuousLinearMap.map_tsum _ hKs]
    simp only [Evc_Kc hd hL hCK hCE hEB hE hk]
    exact (hasSum_E_of_tendsto hE hk.finv hg1 zz n hB (hlim _ (by simp))).tsum_eq
  rw [hV]
  simp only [hEv]

theorem mc_tests {d L : ℕ} (hd : 5 ≤ d) (hL : 2 ≤ L) {S : LocalData} {ε : ℕ → ℤˣ}
    {u : Idx → Fin 2 → ℂ} {D : Data} (hDd : D.d = d) (hDL : D.L = L)
    (hDe : D.e = twistE d PrimChar.one) (hDw : D.w = twistRoot d L PrimChar.one)
    (hDA : D.A = eulerCoeff (initFactor S ε)) {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)}
    {CK CE CA : ℝ} (hCK : 0 < CK) (hCE : 0 ≤ CE) (hk : KHyp D k CK) (hE : ELin D)
    (hEB : EBound D CE)
    (hrec : ∀ f, Sample D.d f → (∀ x > 0, D.R f x = -f x) → Recovers D k f)
    (hid : ∀ f, Sample D.d f → (∀ x > 0, D.R f x = -f x) → ∀ n : ℕ, (n = 1 ∨ D.L ≤ n) →
      D.S f n = D.Dz (D.mom fun p => D.S f p) n + D.E f n)
    (hA : ∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m)
    (hM : ∀ (f : ℕ → ℂ) (CA Cf : ℝ), (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
      (∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) →
      MasterEq S L ε u (Kc D CK) (Vc D k CK (rootSign d L)) (Evc D k CK) (dop L) f) :
    ∀ y > 0, ∀ phase : ℂ, phase = 1 ∨ phase = Complex.I →
      (∑' n : ℕ, localCoeff S L ε (cOf (pieceOf L) (vOf L) u) n *
        twistThetaTest (twistGammaProfile d L (twistE d PrimChar.one)) 1 y
          (twistRoot d L PrimChar.one) phase n).re = 0 := by
  intro y hy phase hph
  subst hDd hDL
  have hd3 : 3 ≤ D.d := by omega
  have hd4 : 4 ≤ D.d := by omega
  have hL1 : 1 ≤ D.L := by omega
  have hς := rootSign_cases D.d D.L
  have hwς : D.w = ((rootSign D.d D.L : ℝ) : ℂ) := hDw.trans (rootSign_eq D.d D.L).symm
  have hw1 : D.w = 1 ∨ D.w = -1 := by
    rcases hς with h | h
    · left; rw [hwς, h, Complex.ofReal_one]
    · right; rw [hwς, h, Complex.ofReal_neg, Complex.ofReal_one]
  have hwc : conj D.w = D.w := by rcases hw1 with h | h <;> simp [h]
  rw [← hDe, ← hDw]
  set F := twistThetaTest (twistGammaProfile D.d D.L D.e) 1 y D.w phase with hFdef
  have hSF : Sample D.d F := theta_sample hd3 D.L D.e D.w hy phase
  have hRF : ∀ x > 0, D.R F x = -F x := by
    intro x hx
    change recR D.d D.L D.e D.w F x = -F x
    rcases hph with h | h
    · rw [hFdef, h, theta_one hwc]
      exact recR_testMinus hd3 hL1 D.e hw1 hy hx
    · rw [hFdef, h, theta_I hwc]
      exact recR_testPlus hd3 hL1 D.e hw1 hy hx
  have hVF : recFunctional D.d D.L D.e (rootSign D.d D.L) F = 0 := by
    rcases hph with h | h
    · rw [hFdef, h, theta_one hwc, hwς]
      exact recFunctional_testMinus hd3 D.L D.e hς hy
    · rw [hFdef, h, theta_I hwc, hwς]
      exact recFunctional_testPlus D.d D.L D.e _ y
  obtain ⟨hF1, hF2, Cf, hCf⟩ := hSF
  have hf4 : ∀ n : ℕ, (n : ℝ) ^ 4 * ‖F n‖ ≤ Cf := fun n => hCf n (Nat.cast_nonneg n)
  rw [master_reduce hd4 hL hDA hCK hCE hς hk hE hEB hA hf4 (hM _ CA Cf hA hf4) hF1 hF2
    (hrec F ⟨hF1, hF2, Cf, hCf⟩ hRF), hVF]
  have hterm : ∀ n : ℕ, rcoef S D.L ε (cOf (pieceOf D.L) (vOf D.L) u) n *
      (D.S F n - D.E F n - D.Dz (D.mom fun p => D.S F p) n) = 0 := by
    intro n
    by_cases hn : n = 1 ∨ D.L ≤ n
    · rw [hid F ⟨hF1, hF2, Cf, hCf⟩ hRF n hn]
      ring
    · rw [rcoef_small S ε _ hn, zero_mul]
  simp only [hterm, tsum_zero, Complex.zero_re, add_zero]

end Selberg.FixedPoint
