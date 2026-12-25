module

public import SelbergDefinitions.FixedPoint.MasterOps
public import SelbergOrthogonality.FixedPoint.MasterGlue
public import SelbergOrthogonality.FixedPoint.MasterSpace
public import SelbergOrthogonality.Recovery.Functional
public import SelbergOrthogonality.Interpolation.ESum

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped Classical Topology
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem finNorm_zero (σ : ℝ) : FinNorm σ 0 :=
  ⟨aestronglyMeasurable_const, by simp⟩

theorem rpow_aesm (σ : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => t ^ (-σ)) (volume.restrict (Ioi 0)) :=
  (measurable_id.pow_const (-σ)).aestronglyMeasurable

theorem FinNorm.add {σ : ℝ} {g h : ℝ → ℂ} (hg : FinNorm σ g) (hh : FinNorm σ h) :
    FinNorm σ (g + h) := by
  refine ⟨hg.1.add hh.1, (hg.2.add hh.2).mono' ((hg.1.add hh.1).norm.mul (rpow_aesm σ)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h0 : 0 ≤ t ^ (-σ) := rpow_nonneg (le_of_lt ht) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h0)]
  simp only [Pi.add_apply]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) h0

theorem FinNorm.smul {σ : ℝ} {g : ℝ → ℂ} (hg : FinNorm σ g) (c : ℝ) : FinNorm σ (c • g) := by
  refine ⟨hg.1.const_smul c,
    IntegrableOn.congr_fun (hg.2.const_mul |c|) (fun t _ => ?_) measurableSet_Ioi⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  ring

theorem FinNorm.neg {σ : ℝ} {g : ℝ → ℂ} (hg : FinNorm σ g) : FinNorm σ (-g) := by
  have h := hg.smul (-1)
  rwa [neg_one_smul] at h

theorem FinNorm.sub {σ : ℝ} {g h : ℝ → ℂ} (hg : FinNorm σ g) (hh : FinNorm σ h) :
    FinNorm σ (g - h) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

theorem FinNorm.sum {σ : ℝ} {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i, FinNorm σ (g i)) : FinNorm σ (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using finNorm_zero σ
  | insert a s ha ih => rw [sum_insert ha]; exact (hg a).add ih

theorem tn_nonneg (σ : ℝ) (g : ℝ → ℂ) : 0 ≤ testNorm σ g :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt ht) _)

theorem tn_add_le {σ : ℝ} {g h : ℝ → ℂ} (hg : FinNorm σ g) (hh : FinNorm σ h) :
    testNorm σ (g + h) ≤ testNorm σ g + testNorm σ h := by
  unfold testNorm
  rw [← integral_add hg.2 hh.2]
  refine integral_mono_of_nonneg ?_ (hg.2.add hh.2) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt ht) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 ≤ t ^ (-σ) := rpow_nonneg (le_of_lt ht) _
    simp only [Pi.add_apply]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) h0

theorem tn_neg (σ : ℝ) (g : ℝ → ℂ) : testNorm σ (-g) = testNorm σ g := by
  unfold testNorm
  simp only [Pi.neg_apply, norm_neg]

theorem tn_sub_comm (σ : ℝ) (g h : ℝ → ℂ) : testNorm σ (g - h) = testNorm σ (h - g) := by
  rw [← neg_sub, tn_neg]

theorem tn_congr_ae {σ : ℝ} {g h : ℝ → ℂ} (hgh : ∀ᵐ t ∂(volume.restrict (Ioi 0)), g t = h t) :
    testNorm σ g = testNorm σ h :=
  integral_congr_ae (hgh.mono fun t ht => by simp only [ht])

theorem tn_le_of_le {σ : ℝ} {g : ℝ → ℂ} {B : ℝ → ℝ}
    (hB : IntegrableOn (fun t => B t * t ^ (-σ)) (Ioi 0)) (hgB : ∀ t, 0 < t → ‖g t‖ ≤ B t) :
    testNorm σ g ≤ ∫ t in Ioi 0, B t * t ^ (-σ) := by
  unfold testNorm
  refine integral_mono_of_nonneg ?_ hB ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt ht) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_of_nonneg_right (hgB t ht) (rpow_nonneg (le_of_lt ht) _)

section Functional

variable {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)

include hd hς in
theorem integrable_recV_mul {g : ℝ → ℂ} (hg : FinNorm (tau d) g) :
    IntegrableOn (fun x => (recV d L e ς x : ℂ) * g x) (Ioi 0) := by
  refine hg.2.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_continuousOn
      (recV_continuousOn hd L e ς)).aestronglyMeasurable measurableSet_Ioi).mul hg.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (recV_bound hd L e hς hx) (norm_nonneg _)

include hd hς in
theorem recFunctional_add {g h : ℝ → ℂ} (hg : FinNorm (tau d) g) (hh : FinNorm (tau d) h) :
    recFunctional d L e ς (g + h) = recFunctional d L e ς g + recFunctional d L e ς h := by
  unfold recFunctional
  rw [← Complex.add_re, ← integral_add (integrable_recV_mul hd L e hς hg)
    (integrable_recV_mul hd L e hς hh)]
  congr 2
  funext x
  simp only [Pi.add_apply, mul_add]

theorem recFunctional_smul (d L e : ℕ) (ς c : ℝ) (g : ℝ → ℂ) :
    recFunctional d L e ς (c • g) = c * recFunctional d L e ς g := by
  unfold recFunctional
  have h : (fun x => (recV d L e ς x : ℂ) * (c • g) x) =
      fun x => (c : ℂ) * ((recV d L e ς x : ℂ) * g x) := by
    funext x
    simp only [Pi.smul_apply, Complex.real_smul]
    ring
  rw [h, integral_const_mul, Complex.re_ofReal_mul]

theorem recFunctional_zero (d L e : ℕ) (ς : ℝ) : recFunctional d L e ς 0 = 0 := by
  unfold recFunctional
  simp

include hd hς in
theorem recFunctional_sub {g h : ℝ → ℂ} (hg : FinNorm (tau d) g) (hh : FinNorm (tau d) h) :
    recFunctional d L e ς (g - h) = recFunctional d L e ς g - recFunctional d L e ς h := by
  have h1 := recFunctional_add hd L e hς (hg.sub hh) hh
  rw [sub_add_cancel] at h1
  linarith

include hd hς in
theorem recFunctional_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i, FinNorm (tau d) (g i)) :
    recFunctional d L e ς (∑ i ∈ s, g i) = ∑ i ∈ s, recFunctional d L e ς (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using recFunctional_zero d L e ς
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, recFunctional_add hd L e hς (hg a) (FinNorm.sum s hg), ih]

include hd hς in
theorem recFunctional_abs_le {g : ℝ → ℂ} (hg : FinNorm (tau d) g) :
    |recFunctional d L e ς g| ≤ testNorm (tau d) g := by
  unfold recFunctional testNorm
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hg.2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (recV_bound hd L e hς hx) (norm_nonneg _)

end Functional

theorem ELin.zero {D : Data} (hE : ELin D) (x : ℝ) : D.E 0 x = 0 := by
  have h := hE.smul 0 0 (finNorm_zero _) x
  rwa [zero_smul, zero_smul] at h

theorem ELin.sub {D : Data} (hE : ELin D) {g h : ℝ → ℂ} (hg : FinNorm constructionVarpi g)
    (hh : FinNorm constructionVarpi h) (x : ℝ) : D.E (g - h) x = D.E g x - D.E h x := by
  have h1 := hE.add (g - h) h (hg.sub hh) hh x
  rw [sub_add_cancel] at h1
  rw [h1]
  ring

theorem ELin.sum {D : Data} (hE : ELin D) {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i, FinNorm constructionVarpi (g i)) (x : ℝ) :
    D.E (∑ i ∈ s, g i) x = ∑ i ∈ s, D.E (g i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hE.zero x
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, hE.add _ _ (hg a) (FinNorm.sum s hg), ih]

theorem elin_exists {d : ℕ} (hd : 3 ≤ d) {ε C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∀ D : Data, D.d = d → P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 → ELin D := by
  obtain ⟨P₀, hP₀, KE, -, hE⟩ := E_hyp hd hC1 hC2 hC3 hε0 hε
  refine ⟨P₀, hP₀, fun D hdD hL hadm hH => ⟨fun g g' hg hg' x => ?_, fun c g hg x => ?_⟩⟩
  · have hL1 : 1 ≤ D.L := by
      have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL
      exact_mod_cast this
    exact D.E_add (hdD ▸ hd) hL1 hg.2 hg.1 hg'.2 hg'.1 (hE D hdD hL hadm hH g hg.2 hg.1).1
      (hE D hdD hL hadm hH g' hg'.2 hg'.1).1 x
  · have hL1 : 1 ≤ D.L := by
      have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL
      exact_mod_cast this
    exact D.E_smul (hdD ▸ hd) hL1 hg.2 hg.1 (hE D hdD hL hadm hH g hg.2 hg.1).1 c x

theorem ebound_exists {d : ℕ} (hd : 3 ≤ d) {ε C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∃ CE : ℝ, 0 ≤ CE ∧ ∀ D : Data, D.d = d → P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 → EBound D CE := by
  obtain ⟨P₀, hP₀, hsup⟩ := manyerror_sup hC1 hC2 hC3 hε0 hε
  obtain ⟨K, hK, hone⟩ := manyerror_one hd (C1 := C1) hC2 hC3 hε0 hε
  have hG : 0 ≤ geomS := tsum_nonneg fun j => by positivity
  have hE0 : 0 ≤ errK C1 C2 C3 := by
    have hWin := kapWindowBound_nonneg
    unfold errK gramK
    positivity
  refine ⟨P₀, hP₀, max K (errK C1 C2 C3 * geomS), le_max_of_le_left hK,
    fun D hdD hL hadm h => ⟨fun g hg => ?_, fun g hg I hI x hx => ?_⟩⟩
  · have hL1 : 1 ≤ D.L := by
      have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL
      exact_mod_cast this
    exact (hone D hdD hL1 h g hg.2 hg.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tn_nonneg _ _))
  · refine (hsup D (hdD ▸ hd) hL hadm h g hg.2 hg.1 I hI x hx).trans ?_
    have hX : 0 ≤ D.X I ^ (-lam I.2.1 - 4 / 1000) := by
      have hL0 : (0 : ℝ) ≤ D.L := Nat.cast_nonneg _
      have hP0 : 0 < D.bigP I.1 := by
        unfold Data.bigP
        have : (0 : ℝ) < D.L := by linarith
        positivity
      exact rpow_nonneg ((mainLevels.left_ge hP0 _ _).trans' hP0.le) _
    have := tn_nonneg constructionVarpi g
    gcongr
    exact le_max_right _ _

def linOf {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : (Fin 2 → ℂ) → G) :
    (Fin 2 → ℂ) →L[ℝ] G :=
  if h : IsLinearMap ℝ f then LinearMap.toContinuousLinearMap (IsLinearMap.mk' f h) else 0

theorem linOf_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : (Fin 2 → ℂ) → G} (h : IsLinearMap ℝ f) (z : Fin 2 → ℂ) : linOf f z = f z := by
  unfold linOf
  rw [dite_eq_left h]
  rfl

def wgt (D : Data) (CK : ℝ) (I : Idx) : ℝ :=
  if D.Retained I then CK * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) else 0

def Kc (D : Data) (CK : ℝ) (I : Idx) : (Fin 2 → ℂ) →L[ℝ] Ell1 Idx (Fin 2 → ℂ) :=
  weightedSingle I (wgt D CK I)

def Vc (D : Data) (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (CK ς : ℝ) :
    Ell1 Idx (Fin 2 → ℂ) →L[ℝ] ℝ :=
  sumMapOf fun I => linOf fun z => (wgt D CK I)⁻¹ * recFunctional D.d D.L D.e ς (k I z)

def Evc (D : Data) (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (CK : ℝ) (n : ℕ) :
    Ell1 Idx (Fin 2 → ℂ) →L[ℝ] ℂ :=
  sumMapOf fun I => linOf fun z => ((wgt D CK I)⁻¹ : ℝ) • D.E (k I z) n

theorem X_ge_one {D : Data} (hL : 1 ≤ D.L) (I : Idx) : 1 ≤ D.X I := by
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hP : (D.L : ℝ) ≤ D.bigP I.1 := D.bigP_ge hL I.1
  have hP0 : 0 < D.bigP I.1 := by linarith
  exact (hL1.trans hP).trans (mainLevels.left_ge hP0 _ _)

theorem wgt_nonneg {D : Data} (hL : 1 ≤ D.L) {CK : ℝ} (hCK : 0 ≤ CK) (I : Idx) :
    0 ≤ wgt D CK I := by
  unfold wgt
  split_ifs
  · have hX := X_ge_one hL I
    have := Real.log_nonneg hX
    positivity
  · exact le_rfl

theorem wgt_pos {D : Data} (hL : 2 ≤ D.L) {CK : ℝ} (hCK : 0 < CK) {I : Idx} (hI : D.Retained I) :
    0 < wgt D CK I := by
  unfold wgt
  rw [ite_eq_left hI]
  have hL2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hP : (D.L : ℝ) ≤ D.bigP I.1 := D.bigP_ge (by omega) I.1
  have hP0 : 0 < D.bigP I.1 := by linarith
  have hX' : D.bigP I.1 ≤ D.X I := mainLevels.left_ge hP0 _ _
  have hX : 1 < D.X I := by linarith
  have := Real.log_pos hX
  have : 0 < D.X I := by linarith
  positivity

theorem inv_mul_abs_le {w a b : ℝ} (hw : 0 ≤ w) (ha : |a| ≤ w * b) (hb : 0 ≤ b) :
    |w⁻¹ * a| ≤ b := by
  rcases hw.eq_or_lt with h | h
  · rw [← h, inv_zero, zero_mul, abs_zero]
    exact hb
  · rw [abs_mul, abs_inv, abs_of_pos h, inv_mul_le_iff₀ h]
    exact ha

theorem inv_smul_norm_le {w b : ℝ} {a : ℂ} (hw : 0 ≤ w) (ha : ‖a‖ ≤ w * b) (hb : 0 ≤ b) :
    ‖(w⁻¹ : ℝ) • a‖ ≤ b := by
  rw [norm_smul, Real.norm_eq_abs, ← abs_norm, ← abs_mul]
  exact inv_mul_abs_le hw (by rwa [abs_norm]) hb

section Ops

variable {D : Data} {k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)} {CK : ℝ}

theorem vlin (hd : 3 ≤ D.d) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (hk : KHyp D k CK) (I : Idx) :
    IsLinearMap ℝ fun z => (wgt D CK I)⁻¹ * recFunctional D.d D.L D.e ς (k I z) := by
  refine ⟨fun z z' => ?_, fun c z => ?_⟩
  · rw [map_add, recFunctional_add hd D.L D.e hς (hk.fint I z) (hk.fint I z'), mul_add]
  · rw [map_smul, recFunctional_smul, smul_eq_mul]
    ring

theorem elin (hE : ELin D) (hk : KHyp D k CK) (n : ℕ) (I : Idx) :
    IsLinearMap ℝ fun z => ((wgt D CK I)⁻¹ : ℝ) • D.E (k I z) n := by
  refine ⟨fun z z' => ?_, fun c z => ?_⟩
  · rw [map_add, hE.add _ _ (hk.finv I z) (hk.finv I z'), smul_add]
  · rw [map_smul, hE.smul c _ (hk.finv I z), smul_comm]

theorem vphi_bound (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK) (I : Idx) (z : Fin 2 → ℂ) :
    ‖linOf (fun z => (wgt D CK I)⁻¹ * recFunctional D.d D.L D.e ς (k I z)) z‖ ≤ 1 * ‖z‖ := by
  rw [linOf_apply (vlin hd hς hk I), one_mul, Real.norm_eq_abs]
  by_cases hI : D.Retained I
  · refine inv_mul_abs_le (wgt_nonneg hL hCK I) ?_ (norm_nonneg _)
    refine (recFunctional_abs_le hd D.L D.e hς (hk.fint I z)).trans ?_
    refine (hk.ket I hI z).trans (le_of_eq ?_)
    unfold wgt
    rw [ite_eq_left hI]
  · rw [hk.ret I hI, LinearMap.zero_apply, recFunctional_zero, mul_zero, abs_zero]
    exact norm_nonneg _

theorem tau_le_varpi {d : ℕ} (hd : 4 ≤ d) : tau d ≤ constructionVarpi := by
  unfold tau constructionVarpi
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

theorem ephi_bound (hd : 4 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) (hE : ELin D) (hk : KHyp D k CK)
    (n : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ g, FinNorm constructionVarpi g → ‖D.E g n‖ ≤ B * testNorm constructionVarpi g)
    (I : Idx) (z : Fin 2 → ℂ) :
    ‖linOf (fun z => ((wgt D CK I)⁻¹ : ℝ) • D.E (k I z) n) z‖ ≤ B * ‖z‖ := by
  rw [linOf_apply (elin hE hk n I)]
  by_cases hI : D.Retained I
  · refine inv_smul_norm_le (wgt_nonneg hL hCK I) ?_ (by positivity)
    refine (hB _ (hk.finv I z)).trans ?_
    have hX := X_ge_one hL I
    have hpow : D.X I ^ (-(3 * constructionVarpi / 16)) ≤ D.X I ^ (-(3 * tau D.d / 16)) :=
      rpow_le_rpow_of_exponent_le hX (by linarith [tau_le_varpi hd])
    have hlog := Real.log_nonneg hX
    calc B * testNorm constructionVarpi (k I z)
        ≤ B * (CK * D.X I ^ (-(3 * constructionVarpi / 16)) * Real.log (D.X I) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hk.kev I hI z) hB0
      _ ≤ B * (CK * D.X I ^ (-(3 * tau D.d / 16)) * Real.log (D.X I) * ‖z‖) := by
          gcongr
      _ = wgt D CK I * (B * ‖z‖) := by
          unfold wgt
          rw [ite_eq_left hI]
          ring
  · rw [hk.ret I hI, LinearMap.zero_apply, hE.zero, smul_zero, norm_zero]
    positivity

theorem ebound_at (hL : 1 ≤ D.L) {CE : ℝ} (hCE : 0 ≤ CE) (hEB : EBound D CE) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ g, FinNorm constructionVarpi g → ‖D.E g n‖ ≤ B * testNorm constructionVarpi g := by
  by_cases h1 : n = 1
  · subst h1
    exact ⟨CE, hCE, fun g hg => by simpa using hEB.one g hg⟩
  by_cases hn : D.L ≤ n
  · obtain ⟨I, hI⟩ := exists_piece hL hn
    have hR := retained_of_retI rfl hI.1
    have hx := ((inPiece_iff rfl).mp hI).2
    refine ⟨CE * D.X I ^ (-lam I.2.1 - 4 / 1000), ?_, fun g hg => hEB.piece g hg I hR _ hx⟩
    have := X_ge_one hL I
    have : 0 ≤ D.X I ^ (-lam I.2.1 - 4 / 1000) := rpow_nonneg (by linarith) _
    positivity
  · refine ⟨0, le_rfl, fun g _ => ?_⟩
    have hn' : (n : ℝ) < D.L := by exact_mod_cast not_le.mp hn
    have hn1 : (n : ℝ) ≠ 1 := by exact_mod_cast h1
    unfold Data.E Data.pieceSum
    rw [ite_eq_right hn1, ite_eq_left hn', norm_zero, zero_mul]

theorem Vc_apply (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK) (ζ : Ell1 Idx (Fin 2 → ℂ)) :
    Vc D k CK ς ζ = ∑' I, (wgt D CK I)⁻¹ * recFunctional D.d D.L D.e ς (k I (ζ I)) := by
  unfold Vc
  rw [sumMapOf_apply _ (vphi_bound hd hL hCK hς hk)]
  exact tsum_congr fun I => linOf_apply (vlin hd hς hk I) _

theorem Vc_norm (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK) (ζ : Ell1 Idx (Fin 2 → ℂ)) : |Vc D k CK ς ζ| ≤ ‖ζ‖ := by
  have h := sumMapOf_norm_le _ (vphi_bound hd hL hCK hς hk) ζ
  rw [one_mul, Real.norm_eq_abs] at h
  exact h

theorem Evc_norm (hd : 4 ≤ D.d) (hL : 1 ≤ D.L) (hCK : 0 ≤ CK) (hE : ELin D) (hk : KHyp D k CK)
    (n : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ g, FinNorm constructionVarpi g → ‖D.E g n‖ ≤ B * testNorm constructionVarpi g)
    (ζ : Ell1 Idx (Fin 2 → ℂ)) : ‖Evc D k CK n ζ‖ ≤ B * ‖ζ‖ :=
  sumMapOf_norm_le _ (ephi_bound hd hL hCK hE hk n hB0 hB) ζ

theorem Vc_Kc (hd : 3 ≤ D.d) (hL : 2 ≤ D.L) (hCK : 0 < CK) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hk : KHyp D k CK) (I : Idx) (z : Fin 2 → ℂ) :
    Vc D k CK ς (Kc D CK I z) = recFunctional D.d D.L D.e ς (k I z) := by
  unfold Vc Kc
  rw [weightedSingle_apply, sumMapOf_single _ (vphi_bound hd (by omega) hCK.le hς hk),
    linOf_apply (vlin hd hς hk I), map_smul, recFunctional_smul]
  by_cases hI : D.Retained I
  · have hw := wgt_pos hL hCK hI
    field_simp
  · rw [hk.ret I hI, LinearMap.zero_apply, recFunctional_zero, mul_zero, mul_zero]

theorem Evc_Kc (hd : 4 ≤ D.d) (hL : 2 ≤ D.L) (hCK : 0 < CK) {CE : ℝ} (hCE : 0 ≤ CE)
    (hEB : EBound D CE) (hE : ELin D) (hk : KHyp D k CK) (n : ℕ) (I : Idx) (z : Fin 2 → ℂ) :
    Evc D k CK n (Kc D CK I z) = D.E (k I z) n := by
  obtain ⟨B, hB0, hB⟩ := ebound_at (by omega) hCE hEB n
  unfold Evc Kc
  rw [weightedSingle_apply, sumMapOf_single _ (ephi_bound hd (by omega) hCK.le hE hk n hB0 hB),
    linOf_apply (elin hE hk n I), map_smul, hE.smul _ _ (hk.finv I z)]
  by_cases hI : D.Retained I
  · have hw := wgt_pos hL hCK hI
    rw [smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  · rw [hk.ret I hI, LinearMap.zero_apply, hE.zero, smul_zero, smul_zero]

end Ops

end Selberg.FixedPoint
