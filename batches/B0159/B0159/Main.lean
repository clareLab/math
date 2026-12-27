module

public import B0159.MovingInstance
public import B0159.Statements.Main
public import SelbergOrthogonality.Artin.MovingAvoid
public import B0072.Main
public import B0095.ZeroCount
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter Set MeasureTheory Selberg Selberg.Explicit B0072
open scoped ComplexConjugate ArithmeticFunction.zeta

theorem ae_mem_cube {ι : Type*} [Countable ι] :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ cube ι := by
  rw [ae_iff]
  have e : {y : ι → ℝ | ¬ y ∈ cube ι} = ⋃ i, Function.eval i ⁻¹' {t : ℝ | 1 < |t|} := by
    ext y
    simp [cube]
  rw [e]
  refine measure_iUnion_null fun i => ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ι => unif) i).measure_preimage
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet, unif_apply]
  have hs : Icc (-1 : ℝ) 1 ∩ {t : ℝ | 1 < |t|} = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro h1
    exact abs_le.mpr h1
  rw [hs, measure_empty, mul_zero]

theorem exists_avoid {ι : Type*} [Countable ι] [DecidableEq ι] (H : Moving ι) {Z : Set ℝ}
    (hZ : Z.Countable) : ∃ R : ℝ, ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif),
      y ∈ cube ι → ∀ n, R < H.γ y n → H.γ y n ∉ Z := by
  have hev : ∀ᶠ T : ℕ in atTop, 1 ≤ T ∧ (T : ℝ) ^ (-H.ρ) ≤ 1 / 2 ∧
      (∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
        y + dirSum (fun k => H.v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
        (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) →
        ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
          |H.Φ (y + dirSum (fun k => H.v T (Y k)) σ) t - H.Φ y t -
            ∑ k, σ k * H.φ ((t - Y k) * Real.log T)| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k|) ∧
      (∀ y ∈ cube ι, ∀ a : ℤ, H.γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - H.γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, H.γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |H.φ ((H.γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ H.ε₀) := by
    have hlim : Tendsto (fun T : ℕ => (T : ℝ) ^ (-H.ρ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop H.ρ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), H.response, H.two]
      with T h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  set R : ℝ := 2 * T₀ + 2
  have hR2 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    simp only [R]
    linarith
  refine ⟨R, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ z ∈ Z ∩ Ioi R, ⋃ n : ℤ, {y | y ∈ cube ι ∧ H.γ y n = z})
    ?_ ((measure_biUnion_null_iff (hZ.mono inter_subset_left)).2 fun z hz =>
      measure_iUnion_null fun n => ?_)
  · intro y hy
    simp only [mem_ofPred_eq, not_imp, not_forall, not_not] at hy
    obtain ⟨hyc, n, hn, hnZ⟩ := hy
    exact mem_biUnion (x := H.γ y n) ⟨hnZ, hn⟩ (mem_iUnion.mpr ⟨n, hyc, rfl⟩)
  · set T := ⌈z / 2⌉₊
    have hzR : R < z := hz.2
    have hTz1 : z / 2 ≤ T := Nat.le_ceil _
    have hTz2 : (T : ℝ) < z / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hTT₀ : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith
      exact_mod_cast this
    obtain ⟨h1, h2, h3, h4⟩ := hT₀ T hTT₀
    exact H.null_hit h1 h3 h4 h2 ⟨by linarith, by linarith⟩ n

theorem riemannXi_eq_zero {ρ : ℂ} (h0 : riemannZeta ρ = 0) (hre : 0 < ρ.re) (hre1 : ρ.re < 1) :
    riemannXi ρ = 0 := by
  have hρ0 : ρ ≠ 0 := fun e => by rw [e] at hre; simp at hre
  have hρ1 : ρ ≠ 1 := ne_one_of_re_ne hre1.ne
  have e := two_mul_riemannXi hρ0 hρ1
  rw [← riemannZeta_mul_Gammaℝ hre, h0, mul_zero, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

theorem zetaOrdinates_countable :
    (Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}).Countable := by
  have hc := Moving.zeros_countable differentiable_riemannXi (x := 0)
    (by rw [riemannXi_zero]; norm_num)
  refine (hc.mono fun ρ hρ => ?_).image _
  exact riemannXi_eq_zero hρ.1 hρ.2.1 hρ.2.2

theorem exists_primitive_auxiliary {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hirr : Irrational lam)
    (h3 : 3 < n * lam) :
    ∀ᶠ L : ℕ in atTop, ∃ X : AuxiliaryLFunction n lam, X.L = L ∧ IsPrimitive X.function ∧
      ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T₀ ≤ |ρ.im| →
        X.Λ ρ ≠ 0 := by
  have hlam : 0 < lam := by
    by_contra h
    push Not at h
    have : (n : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h
    linarith
  set D : ℝ := 2 * n * lam - 2 with hD
  have hD4 : 4 < D := by rw [hD]; linarith
  obtain ⟨δ, Cφ, κ₀, ε₀, r₁, hδ, hδm, hCφ, hκ₀, hκ₀m, htwo, hε₀, hr0, hr1, hrκ, hrδ⟩ :=
    exists_profile (m := D) (by linarith)
  set r : ℝ := min r₁ ((D - 4) / 4) with hr
  have hr0' : 0 < r := lt_min hr0 (by linarith)
  have hrr : r ≤ r₁ := min_le_left _ _
  have hrD : r ≤ (D - 4) / 4 := min_le_right _ _
  have hDr : 4 < D - 2 * r := by linarith
  set θ : ℝ := (1 / 4 + 1 / (D - 2 * r)) / 2 with hθ
  have hinv : 1 / (D - 2 * r) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hinv0 : 0 < 1 / (D - 2 * r) := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 / 4 := by rw [hθ]; linarith
  have h1 : 1 < (D - 2 * r) * θ := by
    have e : (D - 2 * r) * θ = (D - 2 * r) / 8 + 1 / 2 := by
      rw [hθ]
      field_simp
      ring
    rw [e]
    linarith
  filter_upwards [exists_setup hn hlam hθ0 hθ1 hr0' (by linarith) h1] with L hL
  obtain ⟨S, hSθ, hSr, hSL⟩ := hL
  obtain ⟨H, hF, -, hγ⟩ := exists_moving S hirr h3 hδ hδm hCφ hκ₀ hκ₀m htwo hε₀
    (by rw [hSr]; linarith) (by rw [hSr]; linarith)
  obtain ⟨R, hR⟩ := exists_avoid H zetaOrdinates_countable
  obtain ⟨y, hyP, hyR, hyc⟩ := ((Moving.ae_primitive H).and (hR.and ae_mem_cube)).exists
  refine ⟨S.aux y, hSL, (isPrimitive_iff _).mpr (by rw [← hF y]; exact hyP), R + 1,
    fun ρ h0 hre hre1 hT => ?_⟩
  have key : ∀ σ : ℂ, riemannZeta σ = 0 → 0 < σ.re → σ.re < 1 → R < σ.im →
      (S.aux y).Λ σ ≠ 0 := by
    intro σ hσ0 hσ1 hσ2 hσR hΛ
    rw [Setup.aux_Λ, Reflection.Sol.Lam_zero_iff] at hΛ
    obtain ⟨k, hk⟩ := hΛ
    have him : σ.im = (S.sol y).zeroOrd () k := by rw [hk]; simp
    have hmem : H.γ y k ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
      ⟨σ, ⟨hσ0, hσ1, hσ2⟩, by rw [hγ, him]⟩
    exact hyR hyc k (by rw [hγ, ← him]; exact hσR) hmem
  rcases le_or_gt 0 ρ.im with hpos | hneg
  · rw [abs_of_nonneg hpos] at hT
    exact key ρ h0 hre hre1 (by linarith)
  · rw [abs_of_neg hneg] at hT
    intro hΛ
    have hc : (S.aux y).Λ (conj ρ) = 0 := by rw [(S.aux y).real, hΛ, map_zero]
    refine key (conj ρ) (by rw [riemannZeta_conj, h0, map_zero]) (by simpa using hre)
      (by simpa using hre1) (by simp; linarith) hc

theorem analyticOrderNatAt_eq_zero_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (h : f z ≠ 0) :
    analyticOrderNatAt f z = 0 := by
  rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h)]
  rfl

theorem sum_zeta_eq (T : ℝ) :
    (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) = B0095.zeroCount T := by
  change ∑ᶠ ρ ∈ zetaZeros T, (analyticOrderNatAt riemannZeta ρ : ℝ) = _
  rw [← (zetaZeros_finite T).coe_toFinset, finsum_mem_coe_finset]
  rfl

theorem primitive_functions_with_double_zeta_divisor :
    Statements.PrimitiveFunctionsWithDoubleZetaDivisor := by
  intro n lam hn hirr h3
  filter_upwards [exists_primitive_auxiliary hn hirr h3] with Q hQ
  obtain ⟨X, hXL, hP, T₀, hT₀⟩ := hQ
  have hstrip : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → 0 < ρ.re ∧ ρ.re < 1 :=
    fun ρ h0 him => re_pos_of_riemannZeta_eq_zero h0 him.ne'
  have hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im →
      analyticOrderNatAt X.continuation ρ =
        2 * analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt X.Λ ρ := fun ρ h0 him =>
    X.analyticOrderNatAt_continuation (hstrip ρ h0 him).1
      (ne_one_of_re_ne (hstrip ρ h0 him).2.ne)
  have hge : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im →
      2 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt X.continuation ρ :=
    fun ρ h0 him => by rw [hord ρ h0 him]; omega
  have htwo : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im →
      2 ≤ analyticOrderNatAt X.continuation ρ := fun ρ h0 him => by
    have := one_le_analyticOrderNatAt_riemannZeta (ne_one_of_im_ne him.ne') h0
    have := hge ρ h0 him
    omega
  have hS : ∀ T : ℝ, (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      2 ≤ analyticOrderNatAt X.continuation ρ), (analyticOrderNatAt X.continuation ρ : ℝ)) =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt X.continuation ρ : ℝ) := by
    intro T
    rw [finsum_order_eq]
    congr 1
    refine Finset.filter_true_of_mem fun ρ hρ => ?_
    have h := (Set.Finite.mem_toFinset _).mp hρ
    exact htwo ρ h.1 h.2.1
  have hN : ∀ T : ℝ, B0095.zeroCount T =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
    fun T => rfl
  have hlow : ∀ T : ℝ, 2 * B0095.zeroCount T ≤
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt X.continuation ρ : ℝ) := by
    intro T
    rw [hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have h := (Set.Finite.mem_toFinset _).mp hρ
    exact_mod_cast hge ρ h.1 h.2.1
  set C : ℝ := ((zetaZeros_finite T₀).toFinset.card : ℝ) with hC
  have hup : ∀ T : ℝ,
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt X.continuation ρ : ℝ) ≤
        2 * B0095.zeroCount T + C := by
    intro T
    classical
    have hterm : ∀ ρ ∈ (zetaZeros_finite T).toFinset,
        (analyticOrderNatAt X.continuation ρ : ℝ) ≤
          2 * (analyticOrderNatAt riemannZeta ρ : ℝ) +
            if ρ ∈ (zetaZeros_finite T₀).toFinset then 1 else 0 := by
      intro ρ hρ
      have h := (Set.Finite.mem_toFinset _).mp hρ
      have hΛ := X.order_le_one ρ
      rw [hord ρ h.1 h.2.1]
      split_ifs with hm
      · push_cast
        have : (analyticOrderNatAt X.Λ ρ : ℝ) ≤ 1 := by exact_mod_cast hΛ
        linarith
      · have hT0 : T₀ ≤ |ρ.im| := by
          rw [abs_of_pos h.2.1]
          by_contra hlt
          push Not at hlt
          exact hm ((Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1, hlt.le⟩)
        rw [analyticOrderNatAt_eq_zero_of_ne_zero (hT₀ ρ h.1 (hstrip ρ h.1 h.2.1).1
          (hstrip ρ h.1 h.2.1).2 hT0)]
        push_cast
        linarith
    calc ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt X.continuation ρ : ℝ)
        ≤ ∑ ρ ∈ (zetaZeros_finite T).toFinset, (2 * (analyticOrderNatAt riemannZeta ρ : ℝ) +
            if ρ ∈ (zetaZeros_finite T₀).toFinset then 1 else 0) := Finset.sum_le_sum hterm
      _ = 2 * B0095.zeroCount T + ((zetaZeros_finite T).toFinset.filter
            fun ρ => ρ ∈ (zetaZeros_finite T₀).toFinset).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hN]
      _ ≤ 2 * B0095.zeroCount T + C := by
          have : ((zetaZeros_finite T).toFinset.filter
              fun ρ => ρ ∈ (zetaZeros_finite T₀).toFinset).card ≤
              (zetaZeros_finite T₀).toFinset.card :=
            Finset.card_le_card fun ρ hρ => (Finset.mem_filter.mp hρ).2
          have : (((zetaZeros_finite T).toFinset.filter
              fun ρ => ρ ∈ (zetaZeros_finite T₀).toFinset).card : ℝ) ≤ C := by
            rw [hC]
            exact_mod_cast this
          linarith
  have hexact : ∀ T : ℝ, T₀ ≤ T →
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt X.continuation ρ : ℝ) =
        2 * B0095.zeroCount T +
          ((∑ ρ ∈ (zetaZeros_finite T₀).toFinset, analyticOrderNatAt X.Λ ρ : ℕ) : ℝ) := by
    intro T hT
    have hsub : (zetaZeros_finite T₀).toFinset ⊆ (zetaZeros_finite T).toFinset := by
      intro ρ hρ
      have h := (Set.Finite.mem_toFinset _).mp hρ
      exact (Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1, h.2.2.trans hT⟩
    have hΛsum : ∑ ρ ∈ (zetaZeros_finite T₀).toFinset, analyticOrderNatAt X.Λ ρ =
        ∑ ρ ∈ (zetaZeros_finite T).toFinset, analyticOrderNatAt X.Λ ρ := by
      refine Finset.sum_subset hsub fun ρ hρ hn => ?_
      have h := (Set.Finite.mem_toFinset _).mp hρ
      have hT0 : T₀ ≤ |ρ.im| := by
        rw [abs_of_pos h.2.1]
        by_contra hlt
        push Not at hlt
        exact hn ((Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1, hlt.le⟩)
      exact analyticOrderNatAt_eq_zero_of_ne_zero (hT₀ ρ h.1 (hstrip ρ h.1 h.2.1).1
        (hstrip ρ h.1 h.2.1).2 hT0)
    rw [hN, hΛsum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h := (Set.Finite.mem_toFinset _).mp hρ
    exact_mod_cast hord ρ h.1 h.2.1
  refine ⟨X.function, X.gammaFactor, X.continuation, hP, X.function_ne_zeta (by linarith),
    X.function_im, X.hasFunctionalEquation, X.continuation_one_ne_zero, rfl,
    fun _ => ⟨rfl, rfl⟩, by subst hXL; rfl, rfl, fun ρ _ h0 h1 => ?_,
    ⟨T₀, fun ρ hz h0 h1 hT => ?_⟩, fun s h0 h1 => ?_,
    fun s h0 h1 hs => X.re_eq_half_of_continuation_eq_zero h0 h1 hs,
    fun s hs => X.continuation_eq_zero_iff hs, ⟨C, fun T => ?_⟩,
    ⟨∑ ρ ∈ (zetaZeros_finite T₀).toFinset, analyticOrderNatAt X.Λ ρ, ?_⟩, fun c hc => ?_⟩
  · rw [X.analyticOrderNatAt_continuation h0 (ne_one_of_re_ne h1.ne)]
    have := X.order_le_one ρ
    omega
  · rw [X.analyticOrderNatAt_continuation h0 (ne_one_of_re_ne h1.ne),
      analyticOrderNatAt_eq_zero_of_ne_zero (hT₀ ρ hz h0 h1 hT), add_zero]
  · rw [X.analyticOrderNatAt_continuation h0 (ne_one_of_re_ne h1.ne)]
    have hΛ := X.order_le_one s
    constructor
    · intro h2
      by_contra hz
      rw [analyticOrderNatAt_eq_zero_of_ne_zero hz] at h2
      omega
    · intro hz
      have := one_le_analyticOrderNatAt_riemannZeta (ne_one_of_re_ne h1.ne) hz
      omega
  · rw [hS, sum_zeta_eq]
    exact ⟨hlow T, hup T⟩
  · filter_upwards [eventually_ge_atTop T₀] with T hT
    rw [hS, sum_zeta_eq]
    exact hexact T hT
  · rcases le_or_gt c 0 with hc0 | hc0
    · filter_upwards [eventually_ge_atTop 1] with T hT
      rw [hS]
      have h1 : c * T * Real.log T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith))
          (Real.log_nonneg hT)
      have h2 : 0 ≤ ∑ ρ ∈ (zetaZeros_finite T).toFinset,
          (analyticOrderNatAt X.continuation ρ : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    · have hπ := Real.pi_pos
      have hcπ : c * Real.pi < 1 := (lt_div_iff₀ hπ).mp hc
      have hε : 0 < 1 - c * Real.pi := by linarith
      filter_upwards [B0095.eventually_zeroCount_ge hε, eventually_ge_atTop 1] with T hT hT1
      rw [hS]
      have e : (1 - (1 - c * Real.pi)) * (T / (2 * Real.pi)) * Real.log T =
          c * T * Real.log T / 2 := by
        field_simp
        ring
      rw [e] at hT
      have := hlow T
      linarith

end B0159
