module

public import B0207.Base.Heisenberg.UltraproductLimit

@[expose] public section

namespace B0207

open MeasureTheory Set Function Filter Topology ComplexConjugate
open scoped ContDiff ComplexOrder ENNReal

theorem horizontalPoint_lipschitz {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ × ℝ → E} {L : ℝ}
    (hL0 : 0 ≤ L) (hup : ∀ a b, ‖g a - g b‖ ≤ L * heisenbergDistance a b) (i : Fin 2)
    (x : ℝ × ℝ × ℝ) (t : ℝ) :
    ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤ L * |t| := by
  refine (hup _ _).trans ?_
  rw [heisenbergDistance_comm]
  refine (mul_le_mul_of_nonneg_left (heisenbergDistance_horizontalPoint_le x t _) hL0).trans
    (le_of_eq ?_)
  fin_cases i <;> simp [standardBasis]

theorem subset_heisenbergBox_of_isCompact {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ⊆ heisenbergBox ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨⌈R⌉₊, fun n hn x hx => ?_⟩
  have hx' := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  have hRn : R ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil R
    have : (⌈R⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  rw [mem_heisenbergBox]
  refine ⟨(norm_fst_le x).trans (hx'.trans hRn), ?_, ?_⟩
  · exact (norm_fst_le x.2).trans ((norm_snd_le x).trans (hx'.trans hRn))
  · exact (norm_snd_le x.2).trans ((norm_snd_le x).trans (hx'.trans (hRn.trans h1)))

theorem eq_of_norm_le_of_le_re {z : ℂ} {a : ℝ} (h1 : ‖z‖ ≤ a) (h2 : a ≤ z.re) : z = a := by
  have hre : z.re = a := le_antisymm ((Complex.re_le_norm z).trans h1) h2
  have hsq := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at hsq
  have ha : 0 ≤ a := (norm_nonneg z).trans h1
  have him : z.im * z.im ≤ 0 := by nlinarith [norm_nonneg z]
  have him0 : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
  exact Complex.ext (by simp [hre]) (by simp [him0])

variable {B : Type*} [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]

theorem exists_columnNormAttained {g : ℝ × ℝ × ℝ → StrongDual ℂ B} {ℓ L : ℝ} (hL0 : 0 ≤ L)
    (hup : ∀ a b, ‖g a - g b‖ ≤ L * heisenbergDistance a b)
    (hlow : ∀ a b, ℓ * heisenbergDistance a b ≤ ‖g a - g b‖)
    (hsa : ∀ x b, g x (star b) = conj (g x b)) :
    ∃ (F : ℝ × ℝ × ℝ → StrongDual ℂ (lp (fun _ : ℕ => B) ∞))
      (u : Fin 2 → lp (fun _ : ℕ => B) ∞) (κ : ℝ),
      Continuous F ∧ (∀ x b, F x (star b) = conj (F x b)) ∧
        (∀ x y, ℓ * heisenbergDistance x y ≤ ‖F x - F y‖) ∧
        @ColumnNormAttained _ _ (CStarAlgebra.spectralOrder _) F u κ := by
  have hg : Continuous g := continuous_of_norm_sub_le_heisenbergDistance hup
  have hLh := horizontalPoint_lipschitz hL0 hup
  set κ := columnSupremum g with hκdef
  have hκ0 : 0 ≤ κ := columnSupremum_nonneg hg hL0 hLh
  have hκ : IsColumnBound g κ := isColumnBound_columnSupremum hg hL0 hLh
  choose p r u hr hu hdef using exists_blowUp hg hL0 hLh
  set Fn : ℕ → ℝ × ℝ × ℝ → StrongDual ℂ B := fun n => blowUp g (p n) (r n) with hFn
  have hFnb : ∀ x n, ‖Fn n x‖ ≤ L * heisenbergDistance 0 x := fun x n =>
    norm_blowUp_le hup (p n) (hr n) x
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  set F : ℝ × ℝ × ℝ → StrongDual ℂ (lp (fun _ : ℕ => B) ∞) := fun x =>
    ultraproductFunctional U (fun n => Fn n x) _ (hFnb x) with hFdef
  have hu1 : ∀ n i, ‖u n i‖ ≤ 1 := fun n i => norm_le_one_of_sum_star_mul_le_one (hu n) i
  set u' : Fin 2 → lp (fun _ : ℕ => B) ∞ := fun i =>
    ⟨fun n => u n i, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact hu1 n i⟩⟩ with hu'
  have hFsub : ∀ x y, F x - F y = ultraproductFunctional U (fun n => Fn n x - Fn n y) _
      (fun n => (norm_sub_le _ _).trans (add_le_add (hFnb x n) (hFnb y n))) := fun x y =>
    ultraproductFunctional_sub U (hFnb x) (hFnb y)
  have hFup : ∀ x y, ‖F x - F y‖ ≤ L * heisenbergDistance x y := fun x y => by
    rw [hFsub]
    exact norm_ultraproductFunctional_le U _ (mul_nonneg hL0 (heisenbergDistance_nonneg _ _))
      (Eventually.of_forall fun n => norm_blowUp_sub_le hup (p n) (hr n) x y)
  have hFlow : ∀ x y, ℓ * heisenbergDistance x y ≤ ‖F x - F y‖ := fun x y => by
    by_contra hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hlt)
    have := le_norm_ultraproductFunctional U (r := c) (fun n => (norm_sub_le _ _).trans
      (add_le_add (hFnb x n) (hFnb y n))) (Eventually.of_forall fun n =>
        hc2.trans_le (le_norm_blowUp_sub hlow (p n) (hr n) x y))
    rw [← hFsub] at this
    linarith
  have hFc : Continuous F := continuous_of_norm_sub_le_heisenbergDistance hFup
  have hFsa : ∀ x b, F x (star b) = conj (F x b) := fun x b => by
    refine tendsto_nhds_unique (tendsto_ultraproductFunctional U (hFnb x) (star b)) ?_
    have h := (Complex.continuous_conj.tendsto _).comp
      (tendsto_ultraproductFunctional U (hFnb x) b)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, lp.star_apply]
    exact (blowUp_apply_star hsa (p n) (r n) x (b n)).symm
  have hpass : ∀ (v : ℝ × ℝ) {ψ : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∀ b : lp (fun _ : ℕ => B) ∞, Tendsto (fun n => distributionalDerivative v (Fn n) ψ (b n))
        U (𝓝 (distributionalDerivative v F ψ b)) := fun v ψ hψ hψc b => by
    have hw := continuous_leftInvariantField hψ v
    have hwc := hasCompactSupport_leftInvariantField hψc v
    have hint : ∀ G : ℝ × ℝ × ℝ → StrongDual ℂ (lp (fun _ : ℕ => B) ∞), Continuous G →
        distributionalDerivative v G ψ b = -∫ x, leftInvariantField v ψ x • G x b := fun G hG => by
      rw [distributionalDerivative, _root_.neg_apply,
        ContinuousLinearMap.integral_apply (integrable_smul_of_hasCompactSupport hG hw hwc)]
      rfl
    have hint' : ∀ n, distributionalDerivative v (Fn n) ψ (b n) =
        -∫ x, leftInvariantField v ψ x • Fn n x (b n) := fun n => by
      rw [distributionalDerivative, _root_.neg_apply,
        ContinuousLinearMap.integral_apply (integrable_smul_of_hasCompactSupport
          (continuous_blowUp hg (p n) (r n)) hw hwc)]
      rfl
    simp only [hint', hint F hFc]
    refine Tendsto.neg (tendsto_integral_smul_of_lipschitz (K := L * ‖b‖) (fun n x y => ?_)
      (fun x y => ?_) (fun x => tendsto_ultraproductFunctional U (hFnb x) b) hw hwc)
    · rw [← _root_.sub_apply]
      refine ((Fn n x - Fn n y).le_opNorm _).trans ?_
      calc ‖Fn n x - Fn n y‖ * ‖b n‖ ≤ (L * heisenbergDistance x y) * ‖b‖ :=
            mul_le_mul (norm_blowUp_sub_le hup (p n) (hr n) x y)
              (lp.norm_apply_le_norm ENNReal.top_ne_zero b n) (norm_nonneg _)
              (mul_nonneg hL0 (heisenbergDistance_nonneg _ _))
        _ = L * ‖b‖ * heisenbergDistance x y := by ring
    · rw [← _root_.sub_apply]
      refine ((F x - F y).le_opNorm _).trans ?_
      calc ‖F x - F y‖ * ‖b‖ ≤ (L * heisenbergDistance x y) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (hFup x y) (norm_nonneg _)
        _ = L * ‖b‖ * heisenbergDistance x y := by ring
  let _ : PartialOrder (lp (fun _ : ℕ => B) ∞) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (lp (fun _ : ℕ => B) ∞) := CStarAlgebra.spectralOrderedRing _
  have hcoord : ∀ (b : Fin 2 → lp (fun _ : ℕ => B) ∞) (n : ℕ),
      (∑ i, b i * star (b i)) n = ∑ i, b i n * star (b i n) := fun b n => by
    simp only [Fin.sum_univ_two, lp.coeFn_add, lp.infty_coeFn_mul, lp.coeFn_star, Pi.add_apply,
      Pi.mul_apply, Pi.star_apply]
  have hsumle : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, 0 ≤ ψ x) → ∀ b : Fin 2 → lp (fun _ : ℕ => B) ∞,
        ‖∑ i, horizontalGradient F ψ i (b i)‖ ≤
          (κ * ∫ x, ψ x) * Real.sqrt ‖∑ i, b i * star (b i)‖ := fun ψ hψ hψc hψ0 b => by
    have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hlim : Tendsto (fun n => ∑ i, horizontalGradient (Fn n) ψ i (b i n)) U
        (𝓝 (∑ i, horizontalGradient F ψ i (b i))) :=
      tendsto_finsetSum _ fun i _ => hpass (standardBasis i) h1 hψc (b i)
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n => ?_)
    refine (isColumnBound_blowUp hg hκ (p n) (hr n) ψ hψ hψc hψ0 (fun i => b i n)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (mul_nonneg hκ0 (integral_nonneg hψ0))
    rw [← hcoord]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ n
  have hnn : 0 ≤ ∑ i, star (u' i) * u' i := Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have hnorm1 : ‖∑ i, star (u' i) * u' i‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
    have e : (∑ i, star (u' i) * u' i) n = ∑ i, star (u n i) * u n i := by
      simp only [Fin.sum_univ_two, lp.coeFn_add, lp.infty_coeFn_mul, lp.coeFn_star, Pi.add_apply,
        Pi.mul_apply, Pi.star_apply, hu']
    rw [e]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Finset.sum_nonneg fun i _ => star_mul_self_nonneg _)).2 (hu n)
  refine ⟨F, u', κ, hFc, hFsa, hFlow, ?_, hsumle, ?_⟩
  · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).1 hnorm1
  · intro ψ hψ hψc hψ0
    have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    set z := ∑ i, horizontalGradient F ψ i (star (u' i)) with hz
    have hzlim : Tendsto (fun n => ∑ i, horizontalGradient (Fn n) ψ i (star (u n i))) U (𝓝 z) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have := hpass (standardBasis i) h1 hψc (star (u' i))
      simp only [lp.star_apply, hu'] at this
      exact this
    have hnorm : ‖z‖ ≤ κ * ∫ x, ψ x := by
      have h := hsumle ψ hψ hψc hψ0 (fun i => star (u' i))
      simp only [star_star] at h
      have hn := hnorm1
      exact h.trans (mul_le_of_le_one_right (mul_nonneg hκ0 (integral_nonneg hψ0))
        (Real.sqrt_le_one.mpr hn))
    obtain ⟨N, hN⟩ := subset_heisenbergBox_of_isCompact hψc.isCompact
    obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hMψ : ∀ x, ψ x ≤ M := fun x => (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact hM x)
    have hev : ∀ᶠ n in (U : Filter ℕ), κ * ∫ x, ψ x ≤
        (∑ i, horizontalGradient (Fn n) ψ i (star (u n i))).re + M / ((n : ℝ) + 1) ^ 2 := by
      have hfin : ∀ᶠ n in (U : Filter ℕ), N ≤ n := by
        refine (hyperfilter_le_cofinite (α := ℕ)) ?_
        rw [Nat.cofinite_eq_atTop]
        exact eventually_ge_atTop N
      filter_upwards [hfin] with n hn
      have hd := hdef n ψ hψ hψc hψ0 M hMψ fun x hx => by
        by_contra h0
        exact hx (hN n hn (subset_tsupport ψ h0))
      rw [columnDefect] at hd
      linarith
    have hM0 : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1) ^ 2) (U : Filter ℕ) (𝓝 0) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul M
      rw [zero_pow two_ne_zero, mul_zero] at h
      refine (h.congr fun n => by rw [div_pow, one_pow, mul_one_div]).mono_left ?_
      exact (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
    have hre : κ * ∫ x, ψ x ≤ z.re := by
      have h := ((Complex.continuous_re.tendsto _).comp hzlim).add hM0
      rw [add_zero] at h
      exact ge_of_tendsto h hev
    exact eq_of_norm_le_of_le_re hnorm hre

end B0207
