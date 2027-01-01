module

public import B0207.Base.Heisenberg.DistributionalDerivative
public import B0207.Base.Heisenberg.LeftInvariantCommutator
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace B0207

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_leftInvariantField_infty {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    (v : ℝ × ℝ) : ContDiff ℝ ∞ (leftInvariantField v φ) :=
  (contDiff_infty_iff_fderiv.1 hφ).2.clm_apply (contDiff_horizontalDirection v)

theorem contDiff_comp_realHeisenbergMul_right {φ : ℝ × ℝ × ℝ → E} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (h : ℝ × ℝ × ℝ) : ContDiff ℝ n fun y => φ (realHeisenbergMul y h) :=
  hφ.comp (contDiff_realHeisenbergMul_right h)

omit [NormedSpace ℝ E] in
theorem hasCompactSupport_comp_realHeisenbergMul_right {φ : ℝ × ℝ × ℝ → E}
    (hφ : HasCompactSupport φ) (h : ℝ × ℝ × ℝ) :
    HasCompactSupport fun y => φ (realHeisenbergMul y h) := by
  refine HasCompactSupport.intro (hφ.isCompact.image (continuous_realHeisenbergMul_right (-h)))
    fun y hy => ?_
  by_contra h0
  exact hy ⟨realHeisenbergMul y h, subset_tsupport φ h0, realHeisenbergMul_neg_right h y⟩

theorem norm_horizontalLine_sub_sub_le {φ : ℝ × ℝ × ℝ → E} (hφ : ContDiff ℝ 2 φ) {v : ℝ × ℝ}
    {M : ℝ} (hM : ∀ x, ‖leftInvariantField v (leftInvariantField v φ) x‖ ≤ M)
    (x : ℝ × ℝ × ℝ) (t : ℝ) :
    ‖φ (realHeisenbergMul x (horizontalPoint (t • v))) - φ x - t • leftInvariantField v φ x‖ ≤
      M * t ^ 2 := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hX : Differentiable ℝ (leftInvariantField v φ) :=
    (contDiff_leftInvariantField_of_le hφ (m := 1) (by norm_num) v).differentiable one_ne_zero
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hk : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => φ (realHeisenbergMul x (horizontalPoint (s • v))) -
        s • leftInvariantField v φ x)
      (leftInvariantField v φ (realHeisenbergMul x (horizontalPoint (s • v))) -
        leftInvariantField v φ x) s := by
    intro s
    have h := (hasDerivAt_horizontalLine hφd x v s).sub
      ((hasDerivAt_id s).smul_const (leftInvariantField v φ x))
    rwa [one_smul] at h
  have hb : ∀ s ∈ uIcc 0 t,
      ‖leftInvariantField v φ (realHeisenbergMul x (horizontalPoint (s • v))) -
      leftInvariantField v φ x‖ ≤ M * |t| := by
    intro s hs
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    exact (norm_horizontalLine_sub_le hX hM x s).trans (mul_le_mul_of_nonneg_left hst hM0)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hk s).hasDerivWithinAt) hb (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  rw [realHeisenbergMul_horizontalPoint_zero] at key
  simp only [zero_smul, sub_zero, Real.norm_eq_abs]
    at key
  rw [sub_right_comm]
  calc _ ≤ M * |t| * |t| := key
    _ = M * t ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

theorem hasDerivAt_map_horizontalTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : (ℝ × ℝ × ℝ → ℝ) → F)
    (hℓ : ∀ (c : ℝ) (φ ψ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ℓ (c • φ + ψ) = c • ℓ φ + ℓ ψ)
    {K : Set (ℝ × ℝ × ℝ)} {C : ℝ}
    (hK : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ M,
      (∀ x, x ∉ K → ψ x = 0) →
      (∀ x, |ψ x| ≤ M) → ‖ℓ ψ‖ ≤ C * M)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : ℝ × ℝ) (t : ℝ)
    (hsweep : ∀ y (s : ℝ), |s - t| ≤ 1 →
      realHeisenbergMul y (horizontalPoint (s • v)) ∈ tsupport φ → y ∈ K) :
    HasDerivAt (fun s : ℝ => ℓ fun y => φ (realHeisenbergMul y (horizontalPoint (s • v))))
      (ℓ fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (t • v)))) t := by
  have hφ2 : ContDiff ℝ 2 φ := by
    have h := contDiff_infty.1 hφ 2
    rwa [Nat.cast_ofNat] at h
  have hX := contDiff_leftInvariantField_infty hφ v
  have hX1 : ContDiff ℝ 1 (leftInvariantField v φ) := by
    have h := contDiff_infty.1 hX 1
    rwa [Nat.cast_one] at h
  obtain ⟨M, hM⟩ := exists_bound_leftInvariantField hX1
    (hasCompactSupport_leftInvariantField hφc v) v
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set Φ : ℝ → ℝ × ℝ × ℝ → ℝ := fun s y => φ (realHeisenbergMul y (horizontalPoint (s • v)))
    with hΦ
  set X : ℝ × ℝ × ℝ → ℝ := fun y => leftInvariantField v φ (realHeisenbergMul y
    (horizontalPoint (t • v))) with hXdef
  have hΦs : ∀ s, ContDiff ℝ ∞ (Φ s) ∧ HasCompactSupport (Φ s) := fun s =>
    ⟨contDiff_comp_realHeisenbergMul_right hφ _,
      hasCompactSupport_comp_realHeisenbergMul_right hφc _⟩
  have hXs : ContDiff ℝ ∞ X ∧ HasCompactSupport X :=
    ⟨contDiff_comp_realHeisenbergMul_right hX _, hasCompactSupport_comp_realHeisenbergMul_right
      (hasCompactSupport_leftInvariantField hφc v) _⟩
  have h0 : ℓ 0 = 0 := by
    simpa using hℓ 1 0 0 contDiff_const HasCompactSupport.zero contDiff_const HasCompactSupport.zero
  have hsmul : ∀ (c : ℝ) (ψ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ →
      ℓ (c • ψ) = c • ℓ ψ :=
    fun c ψ hψ => by simpa [h0] using hℓ c ψ 0 hψ.1 hψ.2 contDiff_const HasCompactSupport.zero
  have hadd : ∀ ψ χ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ →
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ → ℓ (ψ + χ) = ℓ ψ + ℓ χ :=
    fun ψ χ hψ hχ => by simpa using hℓ 1 ψ χ hψ.1 hψ.2 hχ.1 hχ.2
  have hsm : ∀ (c : ℝ) (ψ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ →
      ContDiff ℝ ∞ (c • ψ) ∧ HasCompactSupport (c • ψ) :=
    fun c ψ hψ => ⟨hψ.1.const_smul c, hψ.2.mono (Function.support_const_smul_subset c ψ)⟩
  have had : ∀ ψ χ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ →
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ → ContDiff ℝ ∞ (ψ + χ) ∧ HasCompactSupport (ψ + χ) :=
    fun ψ χ hψ hχ => ⟨hψ.1.add hχ.1, hψ.2.add hχ.2⟩
  have hexp : ∀ h : ℝ, ℓ (h⁻¹ • Φ (t + h) + ((-h⁻¹) • Φ t + (-1 : ℝ) • X)) =
      h⁻¹ • (ℓ (Φ (t + h)) - ℓ (Φ t)) - ℓ X := by
    intro h
    rw [hadd _ _ (hsm _ _ (hΦs _)) (had _ _ (hsm _ _ (hΦs t)) (hsm _ _ hXs)),
      hadd _ _ (hsm _ _ (hΦs t)) (hsm _ _ hXs), hsmul _ _ (hΦs _), hsmul _ _ (hΦs t),
      hsmul _ _ hXs, smul_sub, neg_smul, neg_one_smul]
    abel
  have hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ‖ℓ (h⁻¹ • Φ (t + h) + ((-h⁻¹) • Φ t + (-1 : ℝ) • X))‖ ≤ C * (M * |h|) := by
    intro h hh0 hh1
    have hT := had _ _ (hsm h⁻¹ _ (hΦs (t + h)))
      (had _ _ (hsm (-h⁻¹) _ (hΦs t)) (hsm (-1) _ hXs))
    refine hK _ hT.1 hT.2 _ (fun y hy => ?_) (fun y => ?_)
    · have e1 : Φ (t + h) y = 0 := by
        by_contra h1
        exact hy (hsweep y (t + h) (by simpa using hh1) (subset_tsupport φ h1))
      have e2 : Φ t y = 0 := by
        by_contra h1
        exact hy (hsweep y t (by simp) (subset_tsupport φ h1))
      have e3 : X y = 0 := by
        by_contra h1
        exact hy (hsweep y t (by simp) (support_leftInvariantField_subset φ v h1))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2, e3, mul_zero, add_zero]
    · have ht := norm_horizontalLine_sub_sub_le hφ2 hM (realHeisenbergMul y
        (horizontalPoint (t • v))) h
      rw [realHeisenbergMul_horizontalPoint_add, Real.norm_eq_abs] at ht
      have e : (h⁻¹ • Φ (t + h) + ((-h⁻¹) • Φ t + (-1 : ℝ) • X)) y =
          h⁻¹ * (φ (realHeisenbergMul y (horizontalPoint ((t + h) • v))) -
            φ (realHeisenbergMul y (horizontalPoint (t • v))) -
            h * leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (t • v)))) := by
        simp only [hΦ, hXdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (leftInvariantField v φ (realHeisenbergMul y
          (horizontalPoint (t • v)))) * inv_mul_cancel₀ hh0
      rw [e, abs_mul, abs_inv]
      have hpos : 0 < |h| := abs_pos.2 hh0
      calc |h|⁻¹ * |φ (realHeisenbergMul y (horizontalPoint ((t + h) • v))) -
            φ (realHeisenbergMul y (horizontalPoint (t • v))) -
            h * leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (t • v)))|
          ≤ |h|⁻¹ * (M * h ^ 2) := mul_le_mul_of_nonneg_left (by simpa using ht)
            (inv_nonneg.2 hpos.le)
        _ = M * |h| := by
          have hne : |h| ≠ 0 := hpos.ne'
          rw [← sq_abs h]
          field_simp
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ 1 := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 :=
      nhdsWithin_le_nhds (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
        fun h hh => by simpa using hh)
    exact (eventually_mem_nhdsWithin.and h1).mono fun h hh => ⟨hh.1, hh.2⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun h : ℝ => C * (M * |h|))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hev] with h hh
    have hb := hbound h hh.1 hh.2
    rw [hexp h] at hb
    exact hb
  · have hc : Continuous fun h : ℝ => C * (M * |h|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem hasDerivAt_map_horizontalTranslate_of_local {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ℓ : (ℝ × ℝ × ℝ → ℝ) → F)
    (hℓ : ∀ (c : ℝ) (φ ψ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ℓ (c • φ + ψ) = c • ℓ φ + ℓ ψ)
    (hloc : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → ∃ C, ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      ∀ M, (∀ x, x ∉ K → ψ x = 0) → (∀ x, |ψ x| ≤ M) → ‖ℓ ψ‖ ≤ C * M)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : ℝ × ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ℓ fun y => φ (realHeisenbergMul y (horizontalPoint (s • v))))
      (ℓ fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (t • v)))) t := by
  set K := (fun p : (ℝ × ℝ × ℝ) × ℝ => realHeisenbergMul p.1 (horizontalPoint (p.2 • v))) ''
    (tsupport φ ×ˢ Icc (-t - 1) (-t + 1)) with hK
  have hKc : IsCompact K := (hφc.isCompact.prod isCompact_Icc).image
    (continuous_horizontalSweep v)
  obtain ⟨C, hC⟩ := hloc K hKc
  refine hasDerivAt_map_horizontalTranslate ℓ hℓ hC hφ hφc v t fun y s hs hy => ?_
  have hs' : -s ∈ Icc (-t - 1) (-t + 1) := by
    rw [abs_le] at hs
    exact ⟨by linarith, by linarith⟩
  exact mem_horizontalSweep hs' (by rwa [neg_neg])

theorem leftInvariantField_comp_horizontalPoint_fun {φ : ℝ × ℝ × ℝ → E}
    (hφ : Differentiable ℝ φ) (v : ℝ × ℝ) (s : ℝ) :
    leftInvariantField v (fun y => φ (realHeisenbergMul y (horizontalPoint (s • v)))) =
      fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (s • v))) :=
  funext (leftInvariantField_comp_horizontalPoint hφ v s)

theorem map_horizontalTranslate_eq_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : (ℝ × ℝ × ℝ → ℝ) → F)
    (hℓ : ∀ (c : ℝ) (φ ψ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ℓ (c • φ + ψ) = c • ℓ φ + ℓ ψ)
    (hloc : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → ∃ C, ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      ∀ M, (∀ x, x ∉ K → ψ x = 0) → (∀ x, |ψ x| ≤ M) → ‖ℓ ψ‖ ≤ C * M)
    (v : ℝ × ℝ)
    (h2 : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ℓ (leftInvariantField v (leftInvariantField v ψ)) = 0)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    (ℓ fun y => φ (realHeisenbergMul y (horizontalPoint (t • v)))) =
      ℓ φ + t • ℓ (leftInvariantField v φ) := by
  have hX := contDiff_leftInvariantField_infty hφ v
  have hXc := hasCompactSupport_leftInvariantField hφc v
  have hd1 := hasDerivAt_map_horizontalTranslate_of_local ℓ hℓ hloc hφ hφc v
  have hd2 := hasDerivAt_map_horizontalTranslate_of_local ℓ hℓ hloc hX hXc v
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hXd : Differentiable ℝ (leftInvariantField v φ) := hX.differentiable (by simp)
  have hzero : ∀ s : ℝ, (ℓ fun y => leftInvariantField v (leftInvariantField v φ)
      (realHeisenbergMul y (horizontalPoint (s • v)))) = 0 := by
    intro s
    rw [← leftInvariantField_comp_horizontalPoint_fun hXd,
      ← leftInvariantField_comp_horizontalPoint_fun hφd]
    exact h2 _ (contDiff_comp_realHeisenbergMul_right hφ _)
      (hasCompactSupport_comp_realHeisenbergMul_right hφc _)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd2 s).differentiableAt)
    (fun s => by rw [(hd2 s).deriv, hzero s])
  have hk : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => (ℓ fun y => φ (realHeisenbergMul y (horizontalPoint (s • v)))) -
        s • ℓ fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint ((0 : ℝ) • v))))
      0 s := by
    intro s
    have h := (hd1 s).sub ((hasDerivAt_id s).smul_const
      (ℓ fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint ((0 : ℝ) • v)))))
    rw [one_smul, hconst s 0, sub_self] at h
    exact h
  have hk' := is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt)
    (fun s => (hk s).deriv) t 0
  simp only [realHeisenbergMul_horizontalPoint_zero] at hk'
  simp only [zero_smul, sub_zero] at hk'
  rw [sub_eq_iff_eq_add] at hk'
  exact hk'

end B0207
