module

public import B0206.Defs.Couple
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section NormFun

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}

theorem normFun_zero (hN : IsNormFun N) : N 0 = 0 := by
  simpa using hN.smul 0 0

theorem normFun_neg (hN : IsNormFun N) (f : E) : N (-f) = N f := by
  simpa using hN.smul (-1) f

theorem normFun_sub_comm (hN : IsNormFun N) (f g : E) : N (f - g) = N (g - f) := by
  rw [← neg_sub, normFun_neg hN]

theorem normFun_sub_le (hN : IsNormFun N) (f g : E) : N (f - g) ≤ N f + N g := by
  calc N (f - g) = N (f + -g) := by rw [sub_eq_add_neg]
    _ ≤ N f + N (-g) := hN.add_le _ _
    _ = N f + N g := by rw [normFun_neg hN]

theorem normFun_le_add_sub (hN : IsNormFun N) (f g : E) : N f ≤ N g + N (f - g) := by
  simpa using hN.add_le g (f - g)

theorem normFun_sum_le (hN : IsNormFun N) {ι : Type*} (s : Finset ι) (g : ι → E) :
    N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) :=
  Finset.le_sum_of_subadditive N (normFun_zero hN).le hN.add_le s g

end NormFun

section Coordinates

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {N : E → ℝ}

theorem normFun_le_coords (hN : IsNormFun N) :
    ∃ C, 0 ≤ C ∧ ∀ f, N f ≤ C * ‖(Module.finBasis ℝ E).equivFun f‖ := by
  set b := Module.finBasis ℝ E
  refine ⟨∑ i, N (b i), sum_nonneg fun i _ => hN.nonneg _, fun f => ?_⟩
  calc N f = N (∑ i, b.equivFun f i • b i) := by rw [b.sum_equivFun]
    _ ≤ ∑ i, N (b.equivFun f i • b i) := normFun_sum_le hN _ _
    _ = ∑ i, |b.equivFun f i| * N (b i) := by simp_rw [hN.smul]
    _ ≤ ∑ i, ‖b.equivFun f‖ * N (b i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hN.nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (b.equivFun f) i
    _ = (∑ i, N (b i)) * ‖b.equivFun f‖ := by rw [mul_comm, mul_sum]

theorem continuous_normFun_coords (hN : IsNormFun N) :
    Continuous fun x => N ((Module.finBasis ℝ E).equivFun.symm x) := by
  obtain ⟨C, hC0, hC⟩ := normFun_le_coords hN
  set e := (Module.finBasis ℝ E).equivFun
  refine LipschitzWith.continuous (K := Real.toNNReal C)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC0]
  have h1 := normFun_le_add_sub hN (e.symm x) (e.symm y)
  have h2 := normFun_le_add_sub hN (e.symm y) (e.symm x)
  have h3 : N (e.symm x - e.symm y) ≤ C * ‖x - y‖ := by simpa using hC (e.symm x - e.symm y)
  have h4 : N (e.symm y - e.symm x) ≤ C * ‖x - y‖ := by
    simpa [norm_sub_rev] using hC (e.symm y - e.symm x)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem coords_le_normFun (hN : IsNormFun N) :
    ∃ c, 0 < c ∧ ∀ f, c * ‖(Module.finBasis ℝ E).equivFun f‖ ≤ N f := by
  have hM := continuous_normFun_coords hN
  set e := (Module.finBasis ℝ E).equivFun
  rcases (Metric.sphere (0 : Fin (Module.finrank ℝ E) → ℝ) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun f => ?_⟩
    have he : e f = 0 := by
      by_contra hx
      have hs : ‖e f‖⁻¹ • e f ∈ Metric.sphere (0 : Fin (Module.finrank ℝ E) → ℝ) 1 :=
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)
      rw [h] at hs
      exact hs
    rw [he, norm_zero, mul_zero]
    exact hN.nonneg f
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn h hM.continuousOn
    have hx0n : ‖x0‖ = 1 := by simpa using hx0
    refine ⟨N (e.symm x0), ?_, fun f => ?_⟩
    · rcases (hN.nonneg (e.symm x0)).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have h0 : e.symm x0 = 0 := hN.eq_zero _ heq.symm
        have : x0 = 0 := by simpa using h0
        rw [this, norm_zero] at hx0n
        exact zero_ne_one hx0n
    · by_cases hx : e f = 0
      · rw [hx, norm_zero, mul_zero]
        exact hN.nonneg f
      · have hy : ‖e f‖⁻¹ • e f ∈ Metric.sphere (0 : Fin (Module.finrank ℝ E) → ℝ) 1 :=
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)
        have h1 := isMinOn_iff.1 hmin _ hy
        simp only [map_smul, hN.smul, LinearEquiv.symm_apply_apply, abs_inv, abs_norm] at h1
        have hpos : 0 < ‖e f‖ := norm_pos_iff.2 hx
        calc N (e.symm x0) * ‖e f‖ ≤ (‖e f‖⁻¹ * N f) * ‖e f‖ := by gcongr
          _ = N f := by field_simp

theorem normFun_le_mul {A B : E → ℝ} (hA : IsNormFun A) (hB : IsNormFun B) :
    ∃ c, 0 < c ∧ ∀ f, A f ≤ c * B f := by
  obtain ⟨C, hC0, hC⟩ := normFun_le_coords hA
  obtain ⟨c, hc, hc'⟩ := coords_le_normFun hB
  set e := (Module.finBasis ℝ E).equivFun
  refine ⟨(C + 1) / c, by positivity, fun f => ?_⟩
  calc A f ≤ C * ‖e f‖ := hC f
    _ ≤ (C + 1) * ‖e f‖ := by gcongr; linarith
    _ = (C + 1) / c * (c * ‖e f‖) := by field_simp
    _ ≤ (C + 1) / c * B f := by gcongr; exact hc' f

end Coordinates

section KFunction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → ℝ}

omit [Module ℝ E] in
theorem kFun_def (t : ℝ) (f : E) : kFun A B t f = ⨅ g : E, (A g + t * B (f - g)) := rfl

theorem kFun_bddBelow (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    BddBelow (Set.range fun g => A g + t * B (f - g)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact add_nonneg (hA.nonneg g) (mul_nonneg ht (hB.nonneg _))⟩

theorem kFun_le (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f g : E) :
    kFun A B t f ≤ A g + t * B (f - g) :=
  ciInf_le (kFun_bddBelow hA hB ht f) g

omit [Module ℝ E] in
theorem le_kFun {t c : ℝ} {f : E} (h : ∀ g, c ≤ A g + t * B (f - g)) : c ≤ kFun A B t f :=
  le_ciInf h

theorem kFun_nonneg (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    0 ≤ kFun A B t f :=
  le_kFun fun g => add_nonneg (hA.nonneg g) (mul_nonneg ht (hB.nonneg _))

theorem kFun_le_left (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    kFun A B t f ≤ A f := by
  simpa [normFun_zero hB] using kFun_le hA hB ht f f

theorem kFun_le_right (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    kFun A B t f ≤ t * B f := by
  simpa [normFun_zero hA] using kFun_le hA hB ht f 0

theorem kFun_mono (hA : IsNormFun A) (hB : IsNormFun B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (f : E) : kFun A B s f ≤ kFun A B t f :=
  le_kFun fun g => (kFun_le hA hB hs f g).trans (by gcongr; exact hB.nonneg _)

theorem kFun_le_jFun (hA : IsNormFun A) (hB : IsNormFun B) {s t : ℝ} (ht : 0 ≤ t)
    (f : E) : kFun A B t f ≤ jFun A B s f :=
  (kFun_le_left hA hB ht f).trans (le_max_left _ _)

theorem kFun_le_div_jFun (hA : IsNormFun A) (hB : IsNormFun B) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (f : E) : kFun A B t f ≤ t / s * jFun A B s f := by
  refine (kFun_le_right hA hB ht f).trans ?_
  calc t * B f = t / s * (s * B f) := by field_simp
    _ ≤ t / s * jFun A B s f := by gcongr; exact le_max_right _ _

theorem kFun_eq_right (hA : IsNormFun A) (hB : IsNormFun B) {c t : ℝ}
    (hc : ∀ f, B f ≤ c * A f) (ht : 0 ≤ t) (htc : t * c ≤ 1) (f : E) :
    kFun A B t f = t * B f := by
  refine le_antisymm (kFun_le_right hA hB ht f) (le_kFun fun g => ?_)
  have h1 := normFun_le_add_sub hB f g
  have h2 := hc g
  have h3 := hA.nonneg g
  have h4 : B f - B g ≤ B (f - g) := by linarith
  have h5 : t * (B f - B g) ≤ t * B (f - g) := mul_le_mul_of_nonneg_left h4 ht
  have h6 : t * B g ≤ A g := by
    calc t * B g ≤ t * (c * A g) := mul_le_mul_of_nonneg_left h2 ht
      _ = (t * c) * A g := by ring
      _ ≤ 1 * A g := mul_le_mul_of_nonneg_right htc h3
      _ = A g := one_mul _
  nlinarith

theorem kFun_eq_left (hA : IsNormFun A) (hB : IsNormFun B) {c t : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ f, A f ≤ c * B f) (hct : c ≤ t) (f : E) : kFun A B t f = A f := by
  have ht : 0 ≤ t := hc0.trans hct
  refine le_antisymm (kFun_le_left hA hB ht f) (le_kFun fun g => ?_)
  have h1 := normFun_le_add_sub hA f g
  have h2 := hc (f - g)
  have h3 : c * B (f - g) ≤ t * B (f - g) := mul_le_mul_of_nonneg_right hct (hB.nonneg _)
  linarith

end KFunction

section Attained

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {A B : E → ℝ}

theorem kFun_attained (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    ∃ g, kFun A B t f = A g + t * B (f - g) := by
  obtain ⟨c, hc, hc'⟩ := coords_le_normFun hA
  set e := (Module.finBasis ℝ E).equivFun
  let φ : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun x => A (e.symm x) + t * B (f - e.symm x)
  have hφ : Continuous φ := by
    have h1 := continuous_normFun_coords hA
    have h2 := continuous_normFun_coords hB
    have h3 : Continuous fun x => B (f - e.symm x) := by
      have : (fun x => B (f - e.symm x)) = fun x => B (e.symm (e f - x)) := by
        funext x; simp
      rw [this]
      exact h2.comp (continuous_const.sub continuous_id)
    exact h1.add (continuous_const.mul h3)
  set R := φ 0 / c
  have hR : 0 ≤ R := div_nonneg (add_nonneg (hA.nonneg _) (mul_nonneg ht (hB.nonneg _))) hc.le
  obtain ⟨x0, -, hmin⟩ := (isCompact_closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hφ.continuousOn
  have hglob : ∀ x, φ x0 ≤ φ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R
    · exact isMinOn_iff.1 hmin x hx
    · have hx' : R < ‖x‖ := by simpa using hx
      have h0 := isMinOn_iff.1 hmin 0 (Metric.mem_closedBall_self hR)
      have h1 : c * ‖x‖ ≤ A (e.symm x) := by simpa using hc' (e.symm x)
      have h2 : 0 ≤ t * B (f - e.symm x) := mul_nonneg ht (hB.nonneg _)
      have h3 : c * R = φ 0 := by
        simp only [R]
        field_simp
      have h4 : c * R < c * ‖x‖ := mul_lt_mul_of_pos_left hx' hc
      show φ x0 ≤ A (e.symm x) + t * B (f - e.symm x)
      linarith
  refine ⟨e.symm x0, le_antisymm (kFun_le hA hB ht f _) (le_kFun fun g => ?_)⟩
  simpa [φ] using hglob (e g)

theorem kFun_add_le (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f₁ f₂ : E) :
    kFun A B t (f₁ + f₂) ≤ kFun A B t f₁ + kFun A B t f₂ := by
  obtain ⟨g₁, h₁⟩ := kFun_attained hA hB ht f₁
  obtain ⟨g₂, h₂⟩ := kFun_attained hA hB ht f₂
  rw [h₁, h₂]
  refine (kFun_le hA hB ht _ (g₁ + g₂)).trans ?_
  have e1 : f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by abel
  rw [e1]
  have a1 := hA.add_le g₁ g₂
  have b1 := hB.add_le (f₁ - g₁) (f₂ - g₂)
  have b2 := mul_le_mul_of_nonneg_left b1 ht
  linarith

theorem kFun_smul (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (f : E) :
    kFun A B t (c • f) = |c| * kFun A B t f := by
  have key : ∀ (c : ℝ) (f : E), kFun A B t (c • f) ≤ |c| * kFun A B t f := by
    intro c f
    obtain ⟨g, hg⟩ := kFun_attained hA hB ht f
    rw [hg]
    refine (kFun_le hA hB ht _ (c • g)).trans ?_
    rw [← smul_sub, hA.smul, hB.smul]
    nlinarith [abs_nonneg c]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (by simpa [normFun_zero hA] using kFun_le_left hA hB ht (0 : E))
      (kFun_nonneg hA hB ht 0)
  · refine le_antisymm (key c f) ?_
    have h := key c⁻¹ (c • f)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hpos : 0 < |c| := abs_pos.2 hc
    calc |c| * kFun A B t f ≤ |c| * (|c|⁻¹ * kFun A B t (c • f)) := by gcongr
      _ = kFun A B t (c • f) := by field_simp

theorem kFun_eq_zero (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t) (f : E)
    (h : kFun A B t f = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := kFun_attained hA hB ht.le f
  have h1 := hA.nonneg g
  have h2 := mul_nonneg ht.le (hB.nonneg (f - g))
  have hAg : A g = 0 := by linarith
  have hBg : t * B (f - g) = 0 := by linarith
  have hg0 : g = 0 := hA.eq_zero g hAg
  have hfg : f - g = 0 := hB.eq_zero _ ((mul_eq_zero.1 hBg).resolve_left ht.ne')
  rw [hg0, sub_zero] at hfg
  exact hfg

theorem isNormFun_kFun (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t) :
    IsNormFun (kFun A B t) where
  nonneg := kFun_nonneg hA hB ht.le
  add_le := kFun_add_le hA hB ht.le
  smul := kFun_smul hA hB ht.le
  eq_zero := kFun_eq_zero hA hB ht

end Attained

end B0206.Interpolation
