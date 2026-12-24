module

public import B0095.Statements.Main
public import B0072.Main

@[expose] public section

noncomputable section

namespace B0095

open Complex Filter Finset B0072
open scoped ArithmeticFunction.zeta

def ProportionOfSimpleZetaZeros : Prop :=
  ∀ κ : ℝ, κ < 2 / 3 → ∀ᶠ T in atTop,
    κ * (T / (2 * Real.pi)) * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1}.ncard : ℝ)

theorem ncard_simple_eq (T : ℝ) :
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1}.ncard : ℝ) =
      (((zetaZeros_finite T).toFinset.filter
        fun ρ => analyticOrderNatAt riemannZeta ρ = 1).card : ℝ) := by
  have hs : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1} =
      ↑((zetaZeros_finite T).toFinset.filter
        fun ρ => analyticOrderNatAt riemannZeta ρ = 1) := by
    ext ρ
    simp [zetaZeros, and_assoc]
  rw [hs, Set.ncard_coe_finset]

theorem ncard_simple_multiple_eq (g : ℂ → ℂ) (T : ℝ) :
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ) =
      (((zetaZeros_finite T).toFinset.filter fun ρ =>
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ).card : ℝ) := by
  have hs : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ} =
      ↑((zetaZeros_finite T).toFinset.filter fun ρ =>
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ) := by
    ext ρ
    simp [zetaZeros, and_assoc]
  rw [hs, Set.ncard_coe_finset]

theorem multipleZerosAtSimpleZetaZeros_of_proportion
    (hA : B0072.Statements.SelbergFunctionWithZetaZeros)
    (hS : ProportionOfSimpleZetaZeros) :
    Statements.MultipleZerosAtSimpleZetaZeros := by
  classical
  obtain ⟨F, G, g, hF, hr, hl, -, hFE, hord, htriv⟩ := hA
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
  have hGdeg : G.degree < 182 := by
    have hs : (141 / 100 : ℝ) < √2 := by
      have h := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ (141 / 100) ^ 2)
        (by norm_num : ((141 : ℝ) / 100) ^ 2 < 2)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsum : ∑ j, G.lambda j = G.r * (1 / √2) := by
      rw [sum_congr rfl fun j _ => (hl j).1, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    unfold GammaFactor.degree
    rw [hsum, hr]
    have : 1 / √2 < 100 / 141 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    push_cast
    linarith
  have hsumdeg : ∑ i, (GP i).degree = G.degree := by
    rw [← degree_eq hF hFE, ← hprod, degree_finset_prod univ hPS]
    exact sum_congr rfl fun i _ => (degree_eq (hPS i) (hFEP i)).symm
  have hrlt : r < 91 := by
    have h2 : ∑ _i : Fin r, (2 : ℝ) ≤ ∑ i, (GP i).degree :=
      sum_le_sum fun i _ => (hdeg i).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsumdeg] at h2
    have : (r : ℝ) < 91 := by linarith
    exact_mod_cast this
  have hex : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      ∃ i, 2 ≤ analyticOrderNatAt (gP i) ρ := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := fun e => by rw [e, one_im] at h3; exact lt_irrefl _ h3
    have hsum : analyticOrderNatAt g ρ = ∑ i, analyticOrderNatAt (gP i) ρ := by
      have h₁ := analyticOrderAt_eq_sum univ (fun i _ => hFEP i) hFE.1 hfs hρ1
      have h₂ : ∀ i, analyticOrderAt (gP i) ρ = (analyticOrderNatAt (gP i) ρ : ℕ∞) :=
        fun i => (ENat.natCast_toNat (analyticOrderAt_ne_top (hPS i) (hFEP i) ρ)).symm
      simp only [h₂] at h₁
      rw [analyticOrderNatAt, h₁, ← Nat.cast_sum, ENat.toNat_natCast]
    have hm := one_le_analyticOrderNatAt_riemannZeta hρ1 h0
    have h128 := hord ρ h0 h1 h2
    by_contra hcon
    push Not at hcon
    have hle : ∑ i, analyticOrderNatAt (gP i) ρ ≤ ∑ _i : Fin r, 1 :=
      sum_le_sum fun i _ => by have := hcon i; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  have hcover : ∀ T : ℝ, (((zetaZeros_finite T).toFinset.filter
        fun ρ => analyticOrderNatAt riemannZeta ρ = 1).card : ℝ) ≤
      ∑ i, (((zetaZeros_finite T).toFinset.filter fun ρ =>
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt (gP i) ρ).card : ℝ) := by
    intro T
    have hsub : (zetaZeros_finite T).toFinset.filter
        (fun ρ => analyticOrderNatAt riemannZeta ρ = 1) ⊆
        univ.biUnion fun i => (zetaZeros_finite T).toFinset.filter fun ρ =>
          analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt (gP i) ρ := by
      intro ρ hρ
      obtain ⟨hρT, h1⟩ := mem_filter.mp hρ
      obtain ⟨h0, hi, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
      obtain ⟨hr1, hr2⟩ := re_pos_of_riemannZeta_eq_zero h0 hi.ne'
      obtain ⟨i, hi2⟩ := hex ρ h0 hr1 hr2 hi
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hρT, h1, hi2⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (hS (3 / 5) (by norm_num))
  simp only [ncard_simple_eq] at hT
  have hπ := Real.pi_pos
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have h1 := (hT (max T₀ 3) (le_max_left _ _)).trans (hcover (max T₀ 3))
    simp only [univ_eq_empty, sum_empty] at h1
    have h3 : (3 : ℝ) ≤ max T₀ 3 := le_max_right _ _
    have hlog : 0 < Real.log (max T₀ 3) := Real.log_pos (by linarith)
    have : 0 < 3 / 5 * (max T₀ 3 / (2 * Real.pi)) * Real.log (max T₀ 3) := by positivity
    linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hκ : ∀ k : ℕ, 2 / 3 - 1 / ((k : ℝ) + 2) < 2 / 3 := fun k => by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  choose T₁ hT₁ using fun k : ℕ => eventually_atTop.mp (hS _ (hκ k))
  simp only [ncard_simple_eq] at hT₁
  have hN : ∀ k : ℕ, ∃ n : ℕ, T₁ k ≤ n ∧ (k : ℝ) ≤ n := fun k =>
    ⟨⌈max (T₁ k) k⌉₊, (le_max_left _ _).trans (Nat.le_ceil _),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  choose N hN1 hN2 using hN
  have hchoice : ∀ k : ℕ, ∃ i : Fin r,
      (2 / 3 - 1 / ((k : ℝ) + 2)) * ((N k : ℝ) / (2 * Real.pi)) * Real.log (N k) / r ≤
        (((zetaZeros_finite (N k)).toFinset.filter fun ρ =>
          analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt (gP i) ρ).card : ℝ) := by
    intro k
    by_contra hcon
    push Not at hcon
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hrR.ne'] at hlt
    linarith [(hT₁ k (N k) (hN1 k)).trans (hcover (N k))]
  choose f hf using hchoice
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, ?_, (hFEP i₀).1, (hFEP i₀).2.2.1, ?_⟩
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
  · intro c hc
    rw [frequently_atTop]
    intro a
    have hc1 : c * (270 * Real.pi) < 1 := (lt_div_iff₀ (by positivity)).mp hc
    have hpos : 0 < 2 / 3 - 180 * Real.pi * c := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / 3 - 180 * Real.pi * c)⁻¹
    obtain ⟨k, hk, hkK⟩ := hset.exists_gt (max K ⌈a⌉₊)
    have hka : (⌈a⌉₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hkK.le
    refine ⟨N k, (Nat.le_ceil a).trans (hka.trans (hN2 k)), ?_⟩
    rw [ncard_simple_multiple_eq]
    have hfk := hf k
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hk
    rw [hk] at hfk
    have hr90 : (r : ℝ) ≤ 90 := by exact_mod_cast (by omega : r ≤ 90)
    have hkR : (K : ℝ) < k := by exact_mod_cast (le_max_left _ _).trans_lt hkK
    have hsmall : 1 / ((k : ℝ) + 2) < 2 / 3 - 180 * Real.pi * c := by
      rw [div_lt_iff₀ (by positivity)]
      have h := mul_lt_mul_of_pos_left
        (by linarith : (2 / 3 - 180 * Real.pi * c)⁻¹ < (k : ℝ) + 2) hpos
      rwa [mul_inv_cancel₀ hpos.ne'] at h
    have hhalf : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hX : 0 ≤ (N k : ℝ) * Real.log (N k) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hcκ : c ≤ (2 / 3 - 1 / ((k : ℝ) + 2)) / (180 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hnum : 0 ≤ (2 / 3 - 1 / ((k : ℝ) + 2)) * ((N k : ℝ) / (2 * Real.pi)) *
        Real.log (N k) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.log_natCast_nonneg _)
    calc c * (N k : ℝ) * Real.log (N k) = c * ((N k : ℝ) * Real.log (N k)) := by ring
      _ ≤ (2 / 3 - 1 / ((k : ℝ) + 2)) / (180 * Real.pi) * ((N k : ℝ) * Real.log (N k)) :=
          mul_le_mul_of_nonneg_right hcκ hX
      _ = (2 / 3 - 1 / ((k : ℝ) + 2)) * ((N k : ℝ) / (2 * Real.pi)) * Real.log (N k) / 90 := by
          ring
      _ ≤ (2 / 3 - 1 / ((k : ℝ) + 2)) * ((N k : ℝ) / (2 * Real.pi)) * Real.log (N k) / r :=
          div_le_div_of_nonneg_left hnum hrR hr90
      _ ≤ _ := hfk

end B0095
