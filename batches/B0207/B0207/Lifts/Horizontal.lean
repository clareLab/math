module

public import B0207.Averaging.Similarity
public import B0207.Block.ScaleFunctional

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

theorem eq_of_norm_add_eq {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {p q : P}
    (h : ‖p + q‖ = ‖p‖ + ‖q‖) (hn : ‖p‖ = ‖q‖) : p = q := by
  have h2 := norm_add_eq_iff_real.mp h
  rw [hn] at h2
  by_cases hq : ‖q‖ = 0
  · rw [hq, norm_eq_zero] at hn
    rw [norm_eq_zero] at hq
    rw [hn, hq]
  · exact smul_right_injective P hq h2

theorem norm_sum_subset_eq {Y : Type*} [NormedAddCommGroup Y] {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (y : ι → Y) (h : ‖∑ k ∈ s, y k‖ = ∑ k ∈ s, ‖y k‖) (ht : t ⊆ s) :
    ‖∑ k ∈ t, y k‖ = ∑ k ∈ t, ‖y k‖ := by
  have hs := Finset.sum_sdiff ht (f := y)
  have hs' := Finset.sum_sdiff ht (f := fun k => ‖y k‖)
  have h1 := norm_sum_le t y
  have h2 := norm_sum_le (s \ t) y
  have h3 : ‖∑ k ∈ s, y k‖ ≤ ‖∑ k ∈ s \ t, y k‖ + ‖∑ k ∈ t, y k‖ := by
    rw [← hs]
    exact norm_add_le _ _
  linarith

structure EquivariantMapData (Y P : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] where
  b : ℝ × ℝ × ℝ → Y
  R : Y → P
  T : Similarity → Y → Y
  T' : Similarity → P → P
  L : ℝ
  lipschitz : ∀ g ∈ dyadicPoints, ∀ h ∈ dyadicPoints, ‖b g - b h‖ ≤ L * heisenbergDist g h
  equivariant : ∀ σ : Similarity, σ.1 ∈ dyadicPoints → ∀ g ∈ dyadicPoints, ∀ h ∈ dyadicPoints,
    b (similarityAct σ g) - b (similarityAct σ h) = (2 : ℝ) ^ σ.2 • T σ (b g - b h)
  norm_T : ∀ σ y, ‖T σ y‖ = ‖y‖
  norm_R : ∀ y, ‖R y‖ = ‖y‖
  R_add : ∀ y y', ‖y + y'‖ = ‖y‖ + ‖y'‖ → R (y + y') = R y + R y'
  R_smul : ∀ c : ℝ, 0 < c → ∀ y, R (c • y) = c • R y
  R_T : ∀ σ y, R (T σ y) = T' σ (R y)
  T'_smul : ∀ σ (c : ℝ) p, T' σ (c • p) = c • T' σ p
  norm_T'_sub : ∀ σ p q, ‖T' σ p - T' σ q‖ = ‖p - q‖
  R_continuous : Continuous R

namespace EquivariantMapData

variable {Y P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] (D : EquivariantMapData Y P)

def increment (g : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ) : Y :=
  D.b (heisenbergMul g (horizontalStep i t)) - D.b g

theorem one_mem_dyadicRationals : (1 : ℝ) ∈ dyadicRationals := by
  exact_mod_cast intCast_mem_dyadicRationals 1

theorem norm_increment_two_zpow {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) (e : ℤ) :
    ‖D.increment g i ((2 : ℝ) ^ e)‖ = 2 ^ e * ‖D.increment 0 i 1‖ := by
  have h := D.equivariant (g, e) hg (horizontalStep i 1)
    (horizontalStep_mem_dyadicPoints i one_mem_dyadicRationals) 0 zero_mem_dyadicPoints
  simp only [similarityAct, dilation_horizontalStep, mul_one, dilation_zero_point,
    heisenbergMul_zero] at h
  rw [increment, h, norm_smul, D.norm_T, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos e)]
  simp [increment]

theorem sum_increment (g : ℝ × ℝ × ℝ) (i : Fin 2) (h : ℝ) (a : ℕ) :
    ∑ k ∈ Finset.range a, D.increment (heisenbergMul g (horizontalStep i (k * h))) i h =
      D.increment g i (a * h) := by
  induction a with
  | zero => simp [increment, horizontalStep_zero]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, increment, increment, increment, heisenbergMul_assoc,
      ← horizontalStep_add]
    push_cast
    rw [show (a : ℝ) * h + h = (a + 1) * h by ring]
    abel

theorem heisenbergMul_horizontalStep_mem_dyadicPoints {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints)
    (i : Fin 2) (k : ℕ) (m : ℕ) :
    heisenbergMul g (horizontalStep i (k * (2 : ℝ) ^ (-(m : ℤ)))) ∈ dyadicPoints :=
  heisenbergMul_mem_dyadicPoints hg (horizontalStep_mem_dyadicPoints i
    (mul_mem_dyadicRationals (by exact_mod_cast intCast_mem_dyadicRationals k)
      (two_zpow_mem_dyadicRationals _)))

theorem R_increment_mul {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) (m q : ℕ) (a : ℕ)
    (ha : a ≤ 2 ^ (m + q)) :
    D.R (D.increment g i (a * (2 : ℝ) ^ (-(m : ℤ)))) =
      (a : ℝ) • D.R (D.increment g i ((2 : ℝ) ^ (-(m : ℤ)))) := by
  classical
  set h : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  set J : ℕ := 2 ^ (m + q)
  set y : ℕ → Y := fun k => D.increment (heisenbergMul g (horizontalStep i (k * h))) i h
  have hy : ∀ k, ‖y k‖ = h * ‖D.increment 0 i 1‖ :=
    fun k => D.norm_increment_two_zpow (heisenbergMul_horizontalStep_mem_dyadicPoints hg i k m) i _
  have hJh : (J : ℝ) * h = 2 ^ (q : ℤ) := by
    simp only [J, h]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 1
    push_cast
    ring
  have htot : ‖∑ k ∈ Finset.range J, y k‖ = ∑ k ∈ Finset.range J, ‖y k‖ := by
    rw [D.sum_increment g i h J, hJh, D.norm_increment_two_zpow hg, Finset.sum_congr rfl
      fun k _ => hy k, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hJh]
  have hsub : ∀ t ⊆ Finset.range J, ‖∑ k ∈ t, y k‖ = ∑ k ∈ t, ‖y k‖ :=
    fun t ht => norm_sum_subset_eq y htot ht
  have hR0 : ∀ k < J, D.R (y k) = D.R (y 0) := by
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0]
    have hpair := hsub {k, 0} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_range.mpr hk
      · exact Finset.mem_range.mpr (by omega))
    rw [Finset.sum_pair hk0, Finset.sum_pair hk0] at hpair
    refine eq_of_norm_add_eq ?_ ?_
    · rw [← D.R_add _ _ hpair, D.norm_R, D.norm_R, D.norm_R, hpair]
    · rw [D.norm_R, D.norm_R, hy, hy]
  have hind : ∀ a' ≤ J, D.R (∑ k ∈ Finset.range a', y k) = (a' : ℝ) • D.R (y 0) := by
    intro a' ha'
    induction a' with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_smul]
      have := D.norm_R 0
      rw [norm_zero, norm_eq_zero] at this
      exact this
    | succ a' ih =>
      have hadd := hsub (Finset.range (a' + 1)) (Finset.range_subset_range.mpr ha')
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ← norm_sum_subset_eq y htot (Finset.range_subset_range.mpr (by omega : a' ≤ J))] at hadd
      rw [Finset.sum_range_succ, D.R_add _ _ hadd, ih (by omega), hR0 a' (by omega)]
      push_cast
      rw [add_smul, one_smul]
  have := hind a ha
  rw [D.sum_increment g i h a] at this
  rw [this]
  congr 1
  simp only [y, Nat.cast_zero, zero_mul, horizontalStep_zero, heisenbergMul_zero]

theorem R_increment_dyadic {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) {t : ℝ}
    (ht : t ∈ dyadicRationals) (htpos : 0 < t) :
    D.R (D.increment g i t) = t • D.R (D.increment g i 1) := by
  obtain ⟨m, p, rfl⟩ := ht
  have hp : 0 < p := by
    have : (0 : ℝ) < p := by
      have h2 : (0 : ℝ) < 2 ^ m := by positivity
      rwa [div_pos_iff_of_pos_right h2] at htpos
    exact_mod_cast this
  have hzm : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hpt : (p.toNat : ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg hp.le
  have ha1 : p.toNat ≤ 2 ^ (m + p.toNat) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have ha2 : 2 ^ m ≤ 2 ^ (m + p.toNat) := Nat.pow_le_pow_right two_pos (by omega)
  have e1 := D.R_increment_mul hg i m p.toNat p.toNat ha1
  have e2 := D.R_increment_mul hg i m p.toNat (2 ^ m) ha2
  rw [hzm, hpt] at e1
  rw [hzm] at e2
  push_cast at e2
  rw [mul_inv_cancel₀ (by positivity)] at e2
  rw [div_eq_mul_inv, e1, e2, smul_smul]
  congr 1
  field_simp

theorem tendsto_dilation_mul (g : ℝ × ℝ × ℝ) (i : Fin 2) :
    Tendsto (fun q : ℕ => heisenbergDist (heisenbergMul (dilation (((2 : ℝ) ^ q)⁻¹) g)
      (horizontalStep i 1)) (horizontalStep i 1)) atTop (𝓝 0) := by
  have hc : Continuous fun r : ℝ => heisenbergMul (dilation r g) (horizontalStep i 1) := by
    unfold heisenbergMul dilation
    fun_prop
  have hr : Tendsto (fun q : ℕ => ((2 : ℝ) ^ q)⁻¹) atTop (𝓝 0) := by
    simp only [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := (hc.tendsto 0).comp hr
  simp only [dilation, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  have h0 : heisenbergMul ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (horizontalStep i 1) = horizontalStep i 1 :=
    zero_heisenbergMul _
  rw [h0] at h1
  have h2 := (tendsto_heisenbergDist (horizontalStep i 1)).comp h1
  refine h2.congr fun q => ?_
  simp only [Function.comp_apply, dilation]
  exact heisenbergDist_comm _ _

theorem R_increment_eq {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) :
    D.R (D.increment g i 1) = D.R (D.increment 0 i 1) := by
  have hstep : ∀ x ∈ dyadicPoints, ∀ q : ℕ,
      D.R (D.increment (dilation (((2 : ℝ) ^ q)⁻¹) x) i 1) =
        D.T' (0, -(q : ℤ)) (D.R (D.increment x i 1)) := by
    intro x hx q
    have h := D.equivariant (0, -(q : ℤ)) zero_mem_dyadicPoints
      (heisenbergMul x (horizontalStep i ((2 : ℝ) ^ q)))
      (heisenbergMul_mem_dyadicPoints hx (horizontalStep_mem_dyadicPoints i
        (by exact_mod_cast two_zpow_mem_dyadicRationals (q : ℤ)))) x hx
    have hz : (2 : ℝ) ^ (-(q : ℤ)) = ((2 : ℝ) ^ q)⁻¹ := by rw [zpow_neg, zpow_natCast]
    simp only [similarityAct, zero_heisenbergMul, hz, dilation_heisenbergMul,
      dilation_horizontalStep] at h
    rw [inv_mul_cancel₀ (by positivity)] at h
    have hR := D.R_increment_dyadic hx i (t := (2 : ℝ) ^ q)
      (by exact_mod_cast two_zpow_mem_dyadicRationals (q : ℤ)) (by positivity)
    rw [increment, h, D.R_smul _ (by positivity), D.R_T, ← increment, hR, D.T'_smul, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hconst : ∀ q : ℕ, ‖D.R (D.increment (dilation (((2 : ℝ) ^ q)⁻¹) g) i 1) -
      D.R (D.increment 0 i 1)‖ = ‖D.R (D.increment g i 1) - D.R (D.increment 0 i 1)‖ := by
    intro q
    have h0 := hstep 0 zero_mem_dyadicPoints q
    rw [dilation_zero_point] at h0
    conv_lhs => rw [hstep g hg q]
    conv_lhs => rw [h0]
    exact D.norm_T'_sub _ _ _
  have hlim : Tendsto (fun q : ℕ => D.increment (dilation (((2 : ℝ) ^ q)⁻¹) g) i 1) atTop
      (𝓝 (D.increment 0 i 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hd1 := (tendsto_dilation_mul g i).const_mul D.L
    have hr : Tendsto (fun q : ℕ => ((2 : ℝ) ^ q)⁻¹) atTop (𝓝 0) := by
      simp only [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hd2 := (hr.mul_const (heisenbergDist g 0)).const_mul D.L
    rw [mul_zero] at hd1
    rw [zero_mul, mul_zero] at hd2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by simpa using hd1.add hd2)
    have hgq : dilation (((2 : ℝ) ^ q)⁻¹) g ∈ dyadicPoints := by
      have := dilation_mem_dyadicPoints hg (-(q : ℤ))
      rwa [zpow_neg, zpow_natCast] at this
    have e1 := D.lipschitz _ (heisenbergMul_mem_dyadicPoints hgq
      (horizontalStep_mem_dyadicPoints i one_mem_dyadicRationals)) _
      (horizontalStep_mem_dyadicPoints i one_mem_dyadicRationals)
    have e2 := D.lipschitz _ hgq 0 zero_mem_dyadicPoints
    have hdd : heisenbergDist (dilation (((2 : ℝ) ^ q)⁻¹) g) 0 =
        ((2 : ℝ) ^ q)⁻¹ * heisenbergDist g 0 := by
      rw [← dilation_zero_point (((2 : ℝ) ^ q)⁻¹), heisenbergDist_dilation (by positivity)]
      simp
    rw [hdd] at e2
    have : D.increment (dilation (((2 : ℝ) ^ q)⁻¹) g) i 1 - D.increment 0 i 1 =
        (D.b (heisenbergMul (dilation (((2 : ℝ) ^ q)⁻¹) g) (horizontalStep i 1)) -
          D.b (horizontalStep i 1)) - (D.b (dilation (((2 : ℝ) ^ q)⁻¹) g) - D.b 0) := by
      simp only [increment, zero_heisenbergMul]
      abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hlimR := ((D.R_continuous.tendsto _).comp hlim).sub_const (D.R (D.increment 0 i 1))
  rw [sub_self] at hlimR
  have hn := hlimR.norm
  rw [norm_zero] at hn
  have hc := tendsto_nhds_unique (tendsto_const_nhds (x := ‖D.R (D.increment g i 1) -
    D.R (D.increment 0 i 1)‖)) (hn.congr fun q => hconst q)
  exact sub_eq_zero.mp (norm_eq_zero.mp hc)

theorem R_increment {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) {t : ℝ}
    (ht : t ∈ dyadicRationals) (htpos : 0 < t) :
    D.R (D.increment g i t) = t • D.R (D.increment 0 i 1) := by
  rw [D.R_increment_dyadic hg i ht htpos, D.R_increment_eq hg i]

end EquivariantMapData

end

end B0207
