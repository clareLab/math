module

public import B0206.Interpolation.Couple.Norm
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section HahnBanach

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {N : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem exists_dual_eq (hN : IsNormFun N) (x : E) :
    ∃ φ : Module.Dual ℝ E, φ x = N x ∧ ∀ y, φ y ≤ N y := by
  let _ : Norm E := ⟨N⟩
  have core : NormedSpace.Core ℝ E :=
    { norm_nonneg := hN.nonneg
      norm_smul := fun c y => by rw [Real.norm_eq_abs]; exact hN.smul c y
      norm_triangle := hN.add_le
      norm_eq_zero_iff := fun y => ⟨hN.eq_zero y, fun h => h ▸ normFun_zero hN⟩ }
  let _ : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℝ E := NormedSpace.ofCore core
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
  refine ⟨g.toLinearMap, hgx, fun y => ?_⟩
  calc g y ≤ ‖g y‖ := Real.le_norm_self _
    _ ≤ ‖g‖ * ‖y‖ := g.le_opNorm y
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg y)
    _ = N y := one_mul _

theorem exists_abs_apply_le (hN : IsNormFun N) (μ : Module.Dual ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ y, |μ y| ≤ C * N y := by
  let _ : Norm E := ⟨N⟩
  have core : NormedSpace.Core ℝ E :=
    { norm_nonneg := hN.nonneg
      norm_smul := fun c y => by rw [Real.norm_eq_abs]; exact hN.smul c y
      norm_triangle := hN.add_le
      norm_eq_zero_iff := fun y => ⟨hN.eq_zero y, fun h => h ▸ normFun_zero hN⟩ }
  let _ : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℝ E := NormedSpace.ofCore core
  let μ' : StrongDual ℝ E := LinearMap.toContinuousLinearMap μ
  exact ⟨‖μ'‖, norm_nonneg _, fun y => μ'.le_opNorm y⟩

end HahnBanach

section DualNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {N : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem dualOf_set_nonempty (hN : IsNormFun N) (μ : Module.Dual ℝ E) :
    ((fun f => μ f) '' {f | N f ≤ 1}).Nonempty :=
  ⟨μ 0, 0, by simp [normFun_zero hN], rfl⟩

theorem dualOf_set_bddAbove (hN : IsNormFun N) (μ : Module.Dual ℝ E) :
    BddAbove ((fun f => μ f) '' {f | N f ≤ 1}) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_apply_le hN μ
  refine ⟨C, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc μ f ≤ |μ f| := le_abs_self _
    _ ≤ C * N f := hC f
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hf hC0
    _ = C := mul_one C

theorem le_dualOf (hN : IsNormFun N) {μ : Module.Dual ℝ E} {f : E} (hf : N f ≤ 1) :
    μ f ≤ dualOf N μ :=
  le_csSup (dualOf_set_bddAbove hN μ) ⟨f, hf, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem dualOf_le (hN : IsNormFun N) {μ : Module.Dual ℝ E} {c : ℝ}
    (h : ∀ f, N f ≤ 1 → μ f ≤ c) : dualOf N μ ≤ c :=
  csSup_le (dualOf_set_nonempty hN μ) (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

theorem dualOf_nonneg (hN : IsNormFun N) (μ : Module.Dual ℝ E) : 0 ≤ dualOf N μ := by
  have h := le_dualOf hN (μ := μ) (f := 0) (by rw [normFun_zero hN]; exact zero_le_one)
  simpa using h

theorem apply_le_dualOf_mul (hN : IsNormFun N) (μ : Module.Dual ℝ E) (f : E) :
    μ f ≤ dualOf N μ * N f := by
  rcases (hN.nonneg f).lt_or_eq with hpos | h0
  · have hg : N ((N f)⁻¹ • f) ≤ 1 := by
      rw [hN.smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have h1 := le_dualOf hN (μ := μ) hg
    rw [map_smul, smul_eq_mul] at h1
    calc μ f = N f * ((N f)⁻¹ * μ f) := by field_simp
      _ ≤ N f * dualOf N μ := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = dualOf N μ * N f := mul_comm _ _
  · have hf : f = 0 := hN.eq_zero f h0.symm
    subst hf
    simp [normFun_zero hN]

theorem isNormFun_dualOf (hN : IsNormFun N) : IsNormFun (dualOf N) where
  nonneg := dualOf_nonneg hN
  add_le μ ν := dualOf_le hN fun f hf => by
    rw [LinearMap.add_apply]
    exact add_le_add (le_dualOf hN hf) (le_dualOf hN hf)
  smul c μ := by
    have key : ∀ (c : ℝ) (μ : Module.Dual ℝ E), dualOf N (c • μ) ≤ |c| * dualOf N μ := by
      intro c μ
      refine dualOf_le hN fun f hf => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
      refine (apply_le_dualOf_mul hN μ (c • f)).trans ?_
      rw [hN.smul]
      calc dualOf N μ * (|c| * N f) ≤ dualOf N μ * (|c| * 1) := by
            gcongr
            · exact dualOf_nonneg hN μ
        _ = |c| * dualOf N μ := by ring
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, abs_zero, zero_mul]
      refine le_antisymm (dualOf_le hN fun f _ => by simp) (dualOf_nonneg hN 0)
    · refine le_antisymm (key c μ) ?_
      have h := key c⁻¹ (c • μ)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
      have hpos : 0 < |c| := abs_pos.2 hc
      calc |c| * dualOf N μ ≤ |c| * (|c|⁻¹ * dualOf N (c • μ)) := by gcongr
        _ = dualOf N (c • μ) := by field_simp
  eq_zero μ h := by
    have h1 : ∀ f, μ f ≤ 0 := fun f => by
      have := apply_le_dualOf_mul hN μ f
      rw [h, zero_mul] at this
      exact this
    ext f
    have h2 := h1 (-f)
    rw [map_neg] at h2
    simp only [LinearMap.zero_apply]
    linarith [h1 f]

omit [FiniteDimensional ℝ E] in
theorem exists_dualOf_eq (hN : IsNormFun N) (x : E) :
    ∃ μ : Module.Dual ℝ E, dualOf N μ ≤ 1 ∧ μ x = N x := by
  obtain ⟨φ, hφx, hφ⟩ := exists_dual_eq hN x
  exact ⟨φ, dualOf_le hN fun f hf => (hφ f).trans hf, hφx⟩

end DualNorm

section KDual

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {A B : E → ℝ}

theorem apply_le_kFun_dual (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (μ : Module.Dual ℝ E)
    {f : E} (hAf : A f ≤ 1) (hBf : B f ≤ t) : μ f ≤ kFun (dualOf A) (dualOf B) t μ := by
  refine le_kFun fun ν => ?_
  have h1 := apply_le_dualOf_mul hA ν f
  have h2 := apply_le_dualOf_mul hB (μ - ν) f
  have h3 := dualOf_nonneg hA ν
  have h4 := dualOf_nonneg hB (μ - ν)
  have e : μ f = ν f + (μ - ν) f := by simp
  have h5 : dualOf A ν * A f ≤ dualOf A ν := by nlinarith
  have h6 : dualOf B (μ - ν) * B f ≤ t * dualOf B (μ - ν) := by nlinarith
  linarith

theorem exists_kFun_dual_eq (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t)
    (μ : Module.Dual ℝ E) :
    ∃ f, A f ≤ 1 ∧ B f ≤ t ∧ μ f = kFun (dualOf A) (dualOf B) t μ := by
  have hK := isNormFun_kFun (isNormFun_dualOf hA) (isNormFun_dualOf hB) ht
  obtain ⟨Φ, hΦμ, hΦ⟩ := exists_dual_eq hK μ
  set f := (Module.evalEquiv ℝ E).symm Φ
  have hf : ∀ ν : Module.Dual ℝ E, ν f = Φ ν := fun ν => Module.apply_evalEquiv_symm_apply ℝ E ν Φ
  refine ⟨f, ?_, ?_, by rw [hf, hΦμ]⟩
  · obtain ⟨ν, hν1, hνf⟩ := exists_dualOf_eq hA f
    rw [← hνf, hf]
    exact (hΦ ν).trans ((kFun_le_left (isNormFun_dualOf hA) (isNormFun_dualOf hB) ht.le ν).trans
      hν1)
  · obtain ⟨ν, hν1, hνf⟩ := exists_dualOf_eq hB f
    rw [← hνf, hf]
    refine (hΦ ν).trans ((kFun_le_right (isNormFun_dualOf hA) (isNormFun_dualOf hB) ht.le ν).trans
      ?_)
    calc t * dualOf B ν ≤ t * 1 := mul_le_mul_of_nonneg_left hν1 ht.le
      _ = t := mul_one t

theorem kFun_dual_eq_sSup (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t)
    (μ : Module.Dual ℝ E) :
    kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}) := by
  have hne : ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}).Nonempty :=
    ⟨μ 0, 0, ⟨by rw [normFun_zero hA]; exact zero_le_one, by rw [normFun_zero hB]; exact ht.le⟩,
      rfl⟩
  have hbdd : BddAbove ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}) := by
    refine ⟨kFun (dualOf A) (dualOf B) t μ, ?_⟩
    rintro _ ⟨f, ⟨hAf, hBf⟩, rfl⟩
    exact apply_le_kFun_dual hA hB μ hAf hBf
  refine le_antisymm ?_ (csSup_le hne ?_)
  · obtain ⟨f, hAf, hBf, hf⟩ := exists_kFun_dual_eq hA hB ht μ
    rw [← hf]
    exact le_csSup hbdd ⟨f, ⟨hAf, hBf⟩, rfl⟩
  · rintro _ ⟨f, ⟨hAf, hBf⟩, rfl⟩
    exact apply_le_kFun_dual hA hB μ hAf hBf

end KDual

end B0206.Interpolation
