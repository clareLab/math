module

public import B0072.Construction
public import B0072.FactorDegree
public import B0072.ZetaZeros

@[expose] public section

noncomputable section

namespace B0072

open Complex Filter Finset
open scoped ArithmeticFunction.zeta

theorem finsum_order_eq (g : ℂ → ℂ) (T : ℝ) :
    (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
      (analyticOrderNatAt g ρ : ℝ)) =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt g ρ,
        (analyticOrderNatAt g ρ : ℝ) := by
  have hs : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ} =
      ↑((zetaZeros_finite T).toFinset.filter fun ρ => 2 ≤ analyticOrderNatAt g ρ) := by
    ext ρ
    simp [zetaZeros, and_assoc]
  change ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ},
    (analyticOrderNatAt g ρ : ℝ) = _
  rw [hs, finsum_mem_coe_finset]

theorem degree_finset_prod {ι : Type*} (s : Finset ι) {P : ι → ArithmeticFunction ℂ}
    (hP : ∀ i, SelbergClass (P i)) :
    Selberg.degree (∏ i ∈ s, P i) = ∑ i ∈ s, Selberg.degree (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_one
  | insert i s hi ih =>
    have hs : SelbergClass (∏ j ∈ s, P j) :=
      (selbergClass_iff _).mpr (Selberg.SelbergClass.prod s fun j => (selbergClass_iff _).mp (hP j))
    rw [prod_insert hi, sum_insert hi, Selberg.degree_add _ _ (hP i).member hs.member, ih]

theorem multiple_zeros_of_primitive_function : Statements.MultipleZerosOfPrimitiveFunction := by
  obtain ⟨F, G, g, hF, hr, hl, -, hFE, hord, htriv⟩ := selberg_function_with_zeta_zeros
  obtain ⟨r, P, hP, hprod⟩ := Selberg.Member.factors hF.member
  have hPS : ∀ i, SelbergClass (P i) := fun i =>
    (selbergClass_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i)).1
  have hPP : ∀ i, IsPrimitive (P i) := fun i =>
    (isPrimitive_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i))
  choose GP mP gP hFEP using fun i => (hPS i).2.2.2
  have hfs : ∀ z : ℂ, 1 < z.re →
      LSeriesHasSum (fun n => (∏ i, P i) n) z (g z / (z - 1) ^ 128) := by
    rw [hprod]
    exact hFE.2.2.1
  have hz : ∀ s : ℂ, s.re < 0 → g s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ) :=
    fun s hs h0 => by
      obtain ⟨n, -, hn⟩ := (htriv s hs).mp h0
      exact ⟨n, hn⟩
  have hdeg : ∀ i, 2 < (GP i).degree := by
    intro i
    have hc : SelbergClass (∏ l ∈ univ.erase i, P l) :=
      (selbergClass_iff _).mpr
        (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
    have hFi : F = P i * ∏ l ∈ univ.erase i, P l := by
      rw [mul_prod_erase univ P (mem_univ i), hprod]
    exact two_lt_degree_of_factor F (P i) _ 128 g hFE.1 hFE.2.2.1 hz (hPS i) hc hFi
      ((Selberg.primitive_iff_selbergClass _).mp (hP i)).2.1 (GP i) (mP i) (gP i) (hFEP i)
  have hGdeg : G.degree < 256 := by
    have hs : 1 < √2 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hsum : ∑ j, G.lambda j = G.r * (1 / √2) := by
      rw [sum_congr rfl fun j _ => (hl j).1, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    unfold GammaFactor.degree
    rw [hsum, hr]
    have : 1 / √2 < 1 := by rw [div_lt_one (by positivity)]; exact hs
    push_cast
    linarith
  have hsumdeg : ∑ i, (GP i).degree = G.degree := by
    rw [← degree_eq hF hFE, ← hprod, degree_finset_prod univ hPS]
    exact sum_congr rfl fun i _ => (degree_eq (hPS i) (hFEP i)).symm
  have hrlt : r < 128 := by
    have h2 : ∑ _i : Fin r, (2 : ℝ) ≤ ∑ i, (GP i).degree :=
      sum_le_sum fun i _ => (hdeg i).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsumdeg] at h2
    have : (r : ℝ) < 128 := by linarith
    exact_mod_cast this
  have hρ : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      analyticOrderNatAt riemannZeta ρ ≤
        ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, analyticOrderNatAt (gP i) ρ := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := ne_one_of_im_ne h3.ne'
    have hsum : analyticOrderNatAt g ρ = ∑ i, analyticOrderNatAt (gP i) ρ := by
      have h₁ := analyticOrderAt_eq_sum univ (fun i _ => hFEP i) hFE.1 hfs hρ1
      have h₂ : ∀ i, analyticOrderAt (gP i) ρ = (analyticOrderNatAt (gP i) ρ : ℕ∞) :=
        fun i => (ENat.natCast_toNat (analyticOrderAt_ne_top (hPS i) (hFEP i) ρ)).symm
      simp only [h₂] at h₁
      rw [analyticOrderNatAt, h₁, ← Nat.cast_sum, ENat.toNat_natCast]
    have hm := one_le_analyticOrderNatAt_riemannZeta hρ1 h0
    have h128 := hord ρ h0 h1 h2
    have hsplit := sum_filter_add_sum_filter_not univ (fun i => 2 ≤ analyticOrderNatAt (gP i) ρ)
      fun i => analyticOrderNatAt (gP i) ρ
    have hsmall : ∑ i ∈ univ with ¬2 ≤ analyticOrderNatAt (gP i) ρ,
        analyticOrderNatAt (gP i) ρ ≤ r := by
      calc _ ≤ ∑ i ∈ univ with ¬2 ≤ analyticOrderNatAt (gP i) ρ, 1 :=
            sum_le_sum fun i hi => by
              have := (mem_filter.mp hi).2
              omega
        _ ≤ ∑ _i : Fin r, 1 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => zero_le_one
        _ = r := by simp
    omega
  have hN : ∀ T : ℝ,
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro T
    calc _ ≤ ∑ ρ ∈ (zetaZeros_finite T).toFinset,
          ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, (analyticOrderNatAt (gP i) ρ : ℝ) :=
          sum_le_sum fun ρ hρT => by
            obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
            obtain ⟨h1, h2⟩ := re_pos_of_riemannZeta_eq_zero h0 h3.ne'
            exact_mod_cast hρ ρ h0 h1 h2 h3
      _ = _ := by
          simp only [sum_filter]
          exact sum_comm
  obtain ⟨T₀, hT₀, hT⟩ := eventually_sum_order_ge
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have h1 := (hT (max T₀ 3) (le_max_left _ _)).trans (hN (max T₀ 3))
    simp only [univ_eq_empty, sum_empty] at h1
    have h3 : (3 : ℝ) ≤ max T₀ 3 := le_max_right _ _
    have hlog : 0 < Real.log (max T₀ 3) := Real.log_pos (by linarith)
    have : 0 < max T₀ 3 * Real.log (max T₀ 3) / (8 * Real.pi) := by positivity
    linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hchoice : ∀ n : ℕ, ∃ i : Fin r, T₀ ≤ n →
      (n : ℝ) * Real.log n / (8 * Real.pi) / r ≤
        ∑ ρ ∈ (zetaZeros_finite n).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro n
    by_cases hn : T₀ ≤ (n : ℝ)
    · by_contra hcon
      push Not at hcon
      have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hcon i).2
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hrR.ne'] at hlt
      linarith [(hT n hn).trans (hN n)]
    · exact ⟨⟨0, hrpos⟩, fun h => absurd h hn⟩
  choose f hf using hchoice
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, ?_, (hFEP i₀).1, (hFEP i₀).2.2.1,
    1 / (8 * Real.pi * r), by positivity, ?_⟩
  · intro hζ
    have he := eq_mul_pow_of_lSeriesHasSum (a := (ζ : ArithmeticFunction ℂ)) (hFEP i₀).1
      differentiable_zetaMulSubOne (by rw [← hζ]; exact (hFEP i₀).2.2.1)
      (fun z hz => lSeriesHasSum_zeta hz)
    have h2 : zetaMulSubOne (-2) = 0 := by
      rw [zetaMulSubOne_eq (by norm_num)]
      have := riemannZeta_neg_two_mul_nat_add_one 0
      norm_num at this
      rw [this, mul_zero]
    have hg2 : gP i₀ (-2) = 0 := by
      have := congrFun he (-2)
      simp only [h2, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_right (by norm_num)
    have hg : g (-2) = 0 :=
      eq_zero_of_finset_prod univ (fun i _ => hFEP i) hFE.1 hfs (by norm_num) (mem_univ i₀) hg2
    obtain ⟨n, hn0, hn⟩ := (htriv (-2) (by norm_num)).mp hg
    have := congrArg Complex.re hn
    simp only [neg_re, re_ofNat, ofReal_re] at this
    exact (irrational_sqrt_two.natCast_mul hn0.ne').ne_nat 2 (by rw [Nat.cast_ofNat]; linarith)
  · rw [frequently_atTop]
    intro a
    obtain ⟨b, hb, hab⟩ := hset.exists_gt ⌈max a T₀⌉₊
    have hb' : max a T₀ ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hab.le)
    refine ⟨b, (le_max_left _ _).trans hb', ?_⟩
    rw [finsum_order_eq]
    have hfb := hf b ((le_max_right _ _).trans hb')
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
    rw [hb] at hfb
    calc 1 / (8 * Real.pi * r) * b * Real.log b = b * Real.log b / (8 * Real.pi) / r := by
          field_simp
      _ ≤ _ := hfb

end B0072
