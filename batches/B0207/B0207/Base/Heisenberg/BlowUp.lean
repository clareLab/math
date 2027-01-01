module

public import B0207.Base.Heisenberg.Localisation

@[expose] public section

namespace B0207

open MeasureTheory Set Function Filter Topology ComplexConjugate
open scoped ContDiff ComplexOrder

noncomputable def rescaledTest (p : ℝ × ℝ × ℝ) (r : ℝ) (ψ : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) :
    ℝ :=
  (r ^ 4)⁻¹ * ψ (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y))

theorem contDiff_rescaledTest (p : ℝ × ℝ × ℝ) (r : ℝ) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (rescaledTest p r ψ) :=
  contDiff_const.mul (hψ.comp ((contDiff_heisenbergDilation r⁻¹).comp
    (contDiff_realHeisenbergMul_left (-p))))

theorem hasCompactSupport_rescaledTest (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : r ≠ 0)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (rescaledTest p r ψ) := by
  refine HasCompactSupport.intro ((hψc.isCompact.image (continuous_heisenbergDilation r)).image
    (contDiff_realHeisenbergMul_left p (n := 0)).continuous) fun y hy => ?_
  by_contra h0
  have h1 : ψ (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y)) ≠ 0 := fun h =>
    h0 (by rw [rescaledTest, h, mul_zero])
  refine hy ⟨realHeisenbergMul (-p) y, ⟨heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y),
    subset_tsupport ψ h1, heisenbergDilation_inv_cancel hr _⟩, ?_⟩
  have := realHeisenbergMul_neg_left (-p) y
  rwa [neg_neg] at this

theorem integral_rescaledTest (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) (ψ : ℝ × ℝ × ℝ → ℝ) :
    ∫ y, rescaledTest p r ψ y = ∫ y, ψ y := by
  simp only [rescaledTest]
  rw [integral_const_mul, integral_realHeisenbergMul_left (-p)
    (fun y => ψ (heisenbergDilation r⁻¹ y)), integral_comp_heisenbergDilation (inv_pos.2 hr),
    smul_eq_mul, ← mul_assoc, inv_pow, inv_inv, inv_mul_cancel₀ (by positivity), one_mul]

theorem rescaledTest_eq_zero (p : ℝ × ℝ × ℝ) {r a b : ℝ} (hr : 0 < r) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ∀ x, x ∉ heisenbergBox a b → ψ x = 0) {y : ℝ × ℝ × ℝ}
    (hy : y ∉ realHeisenbergMul p '' heisenbergBox (r * a) (r ^ 2 * b)) :
    rescaledTest p r ψ y = 0 := by
  rw [rescaledTest]
  by_cases h : heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y) ∈ heisenbergBox a b
  · exfalso
    refine hy ⟨realHeisenbergMul (-p) y, ?_, ?_⟩
    · have := heisenbergDilation_mem_heisenbergBox hr.le h
      rwa [heisenbergDilation_inv_cancel hr.ne'] at this
    · have := realHeisenbergMul_neg_left (-p) y
      rwa [neg_neg] at this
  · rw [hψ _ h, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem distributionalDerivative_comp_dilation (v : ℝ × ℝ) {g : ℝ × ℝ × ℝ → E}
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    distributionalDerivative v (fun x => g (realHeisenbergMul p (heisenbergDilation r x))) ψ =
      r • distributionalDerivative v g (rescaledTest p r ψ) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hX : ∀ y, leftInvariantField v (rescaledTest p r ψ) y =
      ((r ^ 4)⁻¹ * r⁻¹) • leftInvariantField v ψ
        (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y)) := fun y => by
    have hd : Differentiable ℝ fun y => ψ (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y)) :=
      hψd.comp (((contDiff_heisenbergDilation r⁻¹ (n := 1)).comp
        (contDiff_realHeisenbergMul_left (-p))).differentiable one_ne_zero)
    have e : rescaledTest p r ψ =
        (r ^ 4)⁻¹ • fun y => ψ (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y)) := by
      funext y
      rfl
    rw [e, leftInvariantField_smul _ hd, leftInvariantField_comp_dilation hψd, smul_smul]
  simp only [distributionalDerivative, hX, smul_assoc, smul_neg]
  congr 1
  have h1 := integral_comp_heisenbergDilation hr (fun z => leftInvariantField v ψ
    (heisenbergDilation r⁻¹ z) • g (realHeisenbergMul p z))
  simp only [heisenbergDilation_inv_cancel_left hr.ne'] at h1
  have h2 := integral_realHeisenbergMul_left p (fun y => leftInvariantField v ψ
    (heisenbergDilation r⁻¹ (realHeisenbergMul (-p) y)) • g y)
  simp only [realHeisenbergMul_neg_left] at h2
  rw [h1, h2, ← integral_smul, ← integral_smul]
  congr 1
  funext y
  simp only [smul_smul]
  congr 1
  field_simp

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {g : ℝ × ℝ × ℝ → StrongDual ℂ B}

noncomputable def blowUp (g : ℝ × ℝ × ℝ → StrongDual ℂ B) (p : ℝ × ℝ × ℝ) (r : ℝ)
    (x : ℝ × ℝ × ℝ) : StrongDual ℂ B :=
  r⁻¹ • (g (realHeisenbergMul p (heisenbergDilation r x)) - g p)

omit [PartialOrder B] [StarOrderedRing B] in
theorem continuous_blowUp (hg : Continuous g) (p : ℝ × ℝ × ℝ) (r : ℝ) :
    Continuous (blowUp g p r) := by
  have hG : Continuous fun x => g (realHeisenbergMul p (heisenbergDilation r x)) :=
    hg.comp ((contDiff_realHeisenbergMul_left p (n := 0)).continuous.comp
      (continuous_heisenbergDilation r))
  show Continuous fun x => r⁻¹ • (g (realHeisenbergMul p (heisenbergDilation r x)) - g p)
  exact (hG.sub (continuous_const (y := g p))).const_smul r⁻¹

omit [PartialOrder B] [StarOrderedRing B] in
theorem distributionalDerivative_blowUp (hg : Continuous g) (v : ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    distributionalDerivative v (blowUp g p r) ψ =
      distributionalDerivative v g (rescaledTest p r ψ) := by
  have hG : Continuous fun x => g (realHeisenbergMul p (heisenbergDilation r x)) :=
    hg.comp ((contDiff_realHeisenbergMul_left p (n := 0)).continuous.comp
      (continuous_heisenbergDilation r))
  have hGc : Continuous fun x => g (realHeisenbergMul p (heisenbergDilation r x)) - g p :=
    hG.sub (continuous_const (y := g p))
  have e := map_distributionalDerivative (r⁻¹ • ContinuousLinearMap.id ℝ (StrongDual ℂ B))
    hGc hψ hψc v
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at e
  change r⁻¹ • distributionalDerivative v (fun x => g (realHeisenbergMul p
    (heisenbergDilation r x)) - g p) ψ = distributionalDerivative v (blowUp g p r) ψ at e
  rw [← e, distributionalDerivative_sub hG continuous_const hψ hψc,
    distributionalDerivative_const hψ hψc, sub_zero,
    distributionalDerivative_comp_dilation v p hr hψ, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

omit [PartialOrder B] [StarOrderedRing B] in
theorem horizontalGradient_blowUp (hg : Continuous g) (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    horizontalGradient (blowUp g p r) ψ = horizontalGradient g (rescaledTest p r ψ) :=
  funext fun _ => distributionalDerivative_blowUp hg _ p hr hψ hψc

omit [PartialOrder B] [StarOrderedRing B] in
theorem blowUp_sub (p : ℝ × ℝ × ℝ) (r : ℝ) (x y : ℝ × ℝ × ℝ) :
    blowUp g p r x - blowUp g p r y = r⁻¹ • (g (realHeisenbergMul p (heisenbergDilation r x)) -
      g (realHeisenbergMul p (heisenbergDilation r y))) := by
  rw [blowUp, blowUp, smul_sub, smul_sub, smul_sub]
  abel

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_blowUp_sub_le {L : ℝ} (hup : ∀ a b, ‖g a - g b‖ ≤ L * heisenbergDistance a b)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ × ℝ × ℝ) :
    ‖blowUp g p r x - blowUp g p r y‖ ≤ L * heisenbergDistance x y := by
  rw [blowUp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  calc r⁻¹ * ‖g (realHeisenbergMul p (heisenbergDilation r x)) -
        g (realHeisenbergMul p (heisenbergDilation r y))‖ ≤
        r⁻¹ * (L * heisenbergDistance (realHeisenbergMul p (heisenbergDilation r x))
          (realHeisenbergMul p (heisenbergDilation r y))) :=
        mul_le_mul_of_nonneg_left (hup _ _) (inv_nonneg.2 hr.le)
    _ = L * heisenbergDistance x y := by
        rw [heisenbergDistance_mul_left, heisenbergDistance_dilation hr]
        field_simp

omit [PartialOrder B] [StarOrderedRing B] in
theorem le_norm_blowUp_sub {ℓ : ℝ} (hlow : ∀ a b, ℓ * heisenbergDistance a b ≤ ‖g a - g b‖)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ × ℝ × ℝ) :
    ℓ * heisenbergDistance x y ≤ ‖blowUp g p r x - blowUp g p r y‖ := by
  rw [blowUp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  calc ℓ * heisenbergDistance x y = r⁻¹ * (ℓ * heisenbergDistance
        (realHeisenbergMul p (heisenbergDilation r x))
          (realHeisenbergMul p (heisenbergDilation r y))) := by
        rw [heisenbergDistance_mul_left, heisenbergDistance_dilation hr]
        field_simp
    _ ≤ r⁻¹ * ‖g (realHeisenbergMul p (heisenbergDilation r x)) -
        g (realHeisenbergMul p (heisenbergDilation r y))‖ :=
        mul_le_mul_of_nonneg_left (hlow _ _) (inv_nonneg.2 hr.le)

omit [PartialOrder B] [StarOrderedRing B] in
theorem blowUp_zero (p : ℝ × ℝ × ℝ) (r : ℝ) : blowUp g p r 0 = 0 := by
  have h0 : heisenbergDilation r 0 = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [heisenbergDilation]
  rw [blowUp, h0, realHeisenbergMul_zero, sub_self, smul_zero]

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_blowUp_le {L : ℝ} (hup : ∀ a b, ‖g a - g b‖ ≤ L * heisenbergDistance a b)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ) :
    ‖blowUp g p r x‖ ≤ L * heisenbergDistance 0 x := by
  have h := norm_blowUp_sub_le hup p hr x 0
  rwa [blowUp_zero, sub_zero, heisenbergDistance_comm] at h

omit [PartialOrder B] [StarOrderedRing B] in
theorem blowUp_apply_star (hsa : ∀ x b, g x (star b) = conj (g x b)) (p : ℝ × ℝ × ℝ) (r : ℝ)
    (x : ℝ × ℝ × ℝ) (b : B) : blowUp g p r x (star b) = conj (blowUp g p r x b) := by
  simp only [blowUp, _root_.smul_apply, _root_.sub_apply, hsa,
    Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal]

omit [PartialOrder B] [StarOrderedRing B] in
theorem isColumnBound_blowUp (hg : Continuous g) {κ : ℝ} (hκ : IsColumnBound g κ)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) : IsColumnBound (blowUp g p r) κ := by
  intro ψ hψ hψc hψ0 b
  rw [horizontalGradient_blowUp hg p hr (hψ.of_le (by exact_mod_cast le_top)) hψc,
    ← integral_rescaledTest p hr ψ]
  exact hκ _ (contDiff_rescaledTest p r hψ) (hasCompactSupport_rescaledTest p hr.ne' hψc)
    (fun x => mul_nonneg (inv_nonneg.2 (by positivity)) (hψ0 _)) b

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDefect_blowUp (hg : Continuous g) (κ : ℝ) (u : Fin 2 → B) (p : ℝ × ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    columnDefect (blowUp g p r) κ u ψ = columnDefect g κ u (rescaledTest p r ψ) := by
  rw [columnDefect, columnDefect, horizontalGradient_blowUp hg p hr hψ hψc,
    integral_rescaledTest p hr ψ]

theorem exists_blowUp {L : ℝ} (hg : Continuous g) (hL0 : 0 ≤ L)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) (n : ℕ) :
    ∃ (p : ℝ × ℝ × ℝ) (r : ℝ) (u : Fin 2 → B), 0 < r ∧ ∑ i, star (u i) * u i ≤ 1 ∧
      ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
        ∀ M : ℝ, (∀ x, ψ x ≤ M) →
          (∀ x, x ∉ heisenbergBox ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2) → ψ x = 0) →
            columnDefect (blowUp g p r) (columnSupremum g) u ψ ≤ M / ((n : ℝ) + 1) ^ 2 := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨p, s, u, hs, -, hu, hloc⟩ := exists_localisation hg hL0 hL
    (ε := (N ^ 6)⁻¹) (by positivity)
  set r := s / N with hr
  have hr0 : 0 < r := div_pos hs hN0
  refine ⟨p, r, u, hr0, hu, fun ψ hψ hψc hψ0 M hM hsupp => ?_⟩
  rw [columnDefect_blowUp hg _ u p hr0 (hψ.of_le (by exact_mod_cast le_top)) hψc]
  have hrN : r * N = s := by rw [hr]; field_simp
  have hsupp' : ∀ x, x ∉ realHeisenbergMul p '' heisenbergBox s (s ^ 2) →
      rescaledTest p r ψ x = 0 := fun x hx => by
    refine rescaledTest_eq_zero p hr0 hsupp ?_
    rwa [hrN, show r ^ 2 * N ^ 2 = s ^ 2 by rw [← hrN]; ring]
  have h := hloc (rescaledTest p r ψ) (contDiff_rescaledTest p r hψ)
    (hasCompactSupport_rescaledTest p hr0.ne' hψc)
    (fun x => mul_nonneg (inv_nonneg.2 (by positivity)) (hψ0 _)) ((r ^ 4)⁻¹ * M)
    (fun x => mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (by positivity))) hsupp'
  refine h.trans (le_of_eq ?_)
  rw [hr]
  field_simp

end B0207
