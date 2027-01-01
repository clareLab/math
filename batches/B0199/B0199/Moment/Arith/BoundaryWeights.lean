module

public import B0199.Moment.Arith.CellWeights

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open scoped Classical

theorem exp_mul_pow_mul_exp_neg_le {b K m : ℝ} (M : ℕ) (hK : 0 < K)
    (hb : 6 * K * (M + 1) + 6 ≤ b) (hm : 0 < m) (hmK : m ≤ K * b) :
    Real.exp b * b ^ M * Real.exp (-((Real.exp b - 1) / m)) ≤ 1 := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hb1 : 1 ≤ b := by nlinarith
  have hb0 : 0 ≤ b := by linarith
  have h3 : b ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp b := Real.pow_div_factorial_le_exp b hb0 3
  norm_num [Nat.factorial] at h3
  have hkey : ((M : ℝ) + 1) * b * m ≤ Real.exp b - 1 := by
    have h1 : ((M : ℝ) + 1) * b * m ≤ K * (M + 1) * b ^ 2 := by
      have : ((M : ℝ) + 1) * b * m ≤ ((M : ℝ) + 1) * b * (K * b) :=
        mul_le_mul_of_nonneg_left hmK (by positivity)
      nlinarith
    have h2 : K * (M + 1) * b ^ 2 + 1 ≤ b ^ 3 / 6 := by
      have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
      have : b ^ 3 / 6 = b ^ 2 * (b / 6) := by ring
      rw [this]
      have hb6 : K * (M + 1) + 1 ≤ b / 6 := by linarith
      nlinarith
    linarith
  have hdiv : ((M : ℝ) + 1) * b ≤ (Real.exp b - 1) / m := by
    rw [le_div_iff₀ hm]
    exact hkey
  have hpow : b ^ M ≤ Real.exp (M * b) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hb0 (by linarith [Real.add_one_le_exp b]) M
  calc Real.exp b * b ^ M * Real.exp (-((Real.exp b - 1) / m))
      ≤ Real.exp b * Real.exp (M * b) * Real.exp (-((Real.exp b - 1) / m)) := by
        gcongr
    _ = Real.exp (b + M * b - (Real.exp b - 1) / m) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

variable {F : Type} [Field F] [NumberField F]

variable (F) in
theorem card_primes_interval_le : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (P : Finset (PrimeIdeal F)) (Y Y' : ℝ), 1 ≤ Y → Y ≤ Y' →
      (∀ q ∈ P, Y < primeNorm q ∧ primeNorm q ≤ Y') →
      (P.card : ℝ) ≤ κ * (Y' - Y) + 2 * C * (Y' * Y' ^ (-1 / (Module.finrank ℚ F : ℝ))) := by
  obtain ⟨κ, C, hκ, hC, h⟩ := B0198.Moment.Arith.card_idealsUpTo_sub_le F
  refine ⟨κ, C, hκ, hC, fun P Y Y' hY hYY hP => ?_⟩
  have hY'0 : 0 < Y' := by linarith
  have hinj : Set.InjOn (fun q : PrimeIdeal F => supportIdeal {q}) (↑P : Set (PrimeIdeal F)) :=
    fun q _ q' _ hqq => Finset.singleton_inj.mp (supportIdeal_injective hqq)
  have hnorm : ∀ q : PrimeIdeal F, idealNorm (supportIdeal {q}) = primeNorm q := fun q => by
    rw [norm_supportIdeal, Finset.prod_singleton]
  have himg : P.image (fun q => supportIdeal {q}) ⊆ idealsUpTo F Y' \ idealsUpTo F Y := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hI
    rw [Finset.mem_sdiff, mem_idealsUpTo hY'0.le, mem_idealsUpTo (by linarith), hnorm]
    exact ⟨(hP q hq).2, not_le.mpr (hP q hq).1⟩
  have hsub : idealsUpTo F Y ⊆ idealsUpTo F Y' := by
    intro I hI
    rw [mem_idealsUpTo (by linarith)] at hI
    rw [mem_idealsUpTo hY'0.le]
    linarith
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hsub] at h1
  have h2 := h Y Y' hY hYY
  have h4 : (P.card : ℝ) ≤ ((idealsUpTo F Y').card : ℝ) - (idealsUpTo F Y).card := by
    rw [← Nat.cast_sub (Finset.card_le_card hsub)]
    exact_mod_cast h1
  have e : Y' ^ (1 - 1 / (Module.finrank ℚ F : ℝ)) =
      Y' * Y' ^ (-1 / (Module.finrank ℚ F : ℝ)) := by
    rw [show (1 : ℝ) - 1 / (Module.finrank ℚ F : ℝ) = 1 + -1 / (Module.finrank ℚ F : ℝ) by ring,
      Real.rpow_add hY'0, Real.rpow_one]
  rw [e] at h2
  linarith

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra F L] [IsAlgClosure F L]

omit [Fact p.Prime] in
theorem sum_weight_div_eq_prod (S P : Finset (PrimeIdeal F)) :
    ∑ h ∈ P.powerset, supportWeight p S h / setNorm h =
      ∏ q ∈ P, (1 + allowedWeight p S q / primeNorm q) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [supportWeight_eq_prod, setNorm, Finset.prod_div_distrib]

theorem weight_erase_le (S P : Finset (PrimeIdeal F)) (q : PrimeIdeal F) (U V : ℝ) :
    ∑ h ∈ P.powerset with q ∈ h ∧ U < setNorm h ∧ setNorm h ≤ V, supportWeight p S h ≤
      ((p : ℝ) - 1) * ∑ h ∈ P.powerset with U / primeNorm q < setNorm h ∧
        setNorm h ≤ V / primeNorm q, supportWeight p S h := by
  set A := P.powerset.filter fun h => q ∈ h ∧ U < setNorm h ∧ setNorm h ≤ V with hA
  set B := P.powerset.filter fun h => U / primeNorm q < setNorm h ∧ setNorm h ≤ V / primeNorm q
    with hB
  have hq0 := primeNorm_pos q
  have hp0 := p_sub_one_nonneg p
  have hinj : Set.InjOn (fun h : Finset (PrimeIdeal F) => h.erase q)
      (↑A : Set (Finset (PrimeIdeal F))) := by
    intro h₁ h₁A h₂ h₂A he
    have e1 := Finset.insert_erase (Finset.mem_filter.mp h₁A).2.1
    have e2 := Finset.insert_erase (Finset.mem_filter.mp h₂A).2.1
    rw [← e1, ← e2]
    exact congrArg (insert q) he
  have himg : A.image (fun h => h.erase q) ⊆ B := by
    intro h' hh'
    obtain ⟨h, hA', rfl⟩ := Finset.mem_image.mp hh'
    obtain ⟨hP, hq, hU, hV⟩ := Finset.mem_filter.mp hA'
    have hN := setNorm_erase hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset q h).trans (Finset.mem_powerset.mp hP)), ?_, ?_⟩
    · rw [div_lt_iff₀ hq0]
      nlinarith
    · rw [le_div_iff₀ hq0]
      nlinarith
  calc ∑ h ∈ A, supportWeight p S h ≤ ∑ h ∈ A, ((p : ℝ) - 1) * supportWeight p S (h.erase q) := by
        refine Finset.sum_le_sum fun h hA' => ?_
        have hq := (Finset.mem_filter.mp hA').2.1
        rw [supportWeight_eq_prod, supportWeight_eq_prod, ← Finset.mul_prod_erase h _ hq]
        exact mul_le_mul_of_nonneg_right (allowedWeight_le p S q)
          (Finset.prod_nonneg fun r _ => allowedWeight_nonneg p S r)
    _ = ((p : ℝ) - 1) * ∑ h' ∈ A.image (fun h => h.erase q), supportWeight p S h' := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ ((p : ℝ) - 1) * ∑ h' ∈ B, supportWeight p S h' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg
          fun h _ _ => supportWeight_nonneg p S h) hp0

theorem weight_boundary (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
          (h.card : ℝ) ≤ 12 * (p : ℝ) * Real.log (Real.log H) ∧
          H < (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ h.card * setNorm h},
        supportWeight p S h) * Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨κ, C, hκ, hC, hcount⟩ := card_primes_interval_le F
  obtain ⟨C₀, hC₀, hprod⟩ := prod_allowed_le p L S hS
  intro M
  set n := (Module.finrank ℚ F : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 := p_sub_one_nonneg p
  set K := 13 * (p : ℝ) * n with hK
  have hK0 : 0 < K := by positivity
  set G := ((p : ℝ) - 1) * Real.exp (((p : ℝ) - 1) * C₀) with hG
  have hG0 : 0 ≤ G := mul_nonneg hp0 (Real.exp_pos _).le
  refine ⟨G * (13 * κ * p * (M + 1).factorial + 2 * C), ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop 2,
    hb.eventually_ge_atTop (12 * (p : ℝ)), hb.eventually_ge_atTop (6 * K * (M + 1) + 6)]
    with H hH3 hb2 hb12 hbK
  have hsc : 0 ≤ scale p F L H := scale_nonneg p L (by linarith)
  set b := Real.log (Real.log H) with hbdef
  set ε := Real.exp (-b ^ 2) with hεdef
  set θ := 1 + ε with hθdef
  have hb0 : 0 ≤ b := by linarith
  have hbb : 2 * b ≤ b ^ 2 := by nlinarith
  have hε0 : 0 < ε := Real.exp_pos _
  have hθ1 : 1 ≤ θ := by linarith
  have hH0 : 0 < H := by linarith
  have hlogH0 : 0 < Real.log H := Real.log_pos (by linarith)
  have hexpb : Real.exp b = Real.log H := Real.exp_log hlogH0
  have hlogH1 : 1 ≤ Real.log H := by
    rw [← hexpb]
    linarith [Real.add_one_le_exp b]
  set m₀ := ⌈12 * (p : ℝ) * b⌉₊ with hm₀
  have hm₀lo : 12 * (p : ℝ) * b ≤ m₀ := Nat.le_ceil _
  have hm₀hi : (m₀ : ℝ) < 12 * (p : ℝ) * b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀pos : (0 : ℝ) < m₀ := by nlinarith
  have hm₀K : (m₀ : ℝ) ≤ 13 * (p : ℝ) * b := by nlinarith
  have hmε : (m₀ : ℝ) * ε ≤ 1 := by
    rw [hεdef, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (b ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hb12 hb0]
  have hθmx : θ ^ m₀ ≤ Real.exp (m₀ * ε) := by
    calc θ ^ m₀ ≤ Real.exp ε ^ m₀ :=
          pow_le_pow_left₀ (by linarith) (by rw [hθdef]; linarith [Real.add_one_le_exp ε]) m₀
      _ = Real.exp (m₀ * ε) := (Real.exp_nat_mul ε m₀).symm
  have hθm : θ ^ m₀ ≤ Real.exp 1 := hθmx.trans (Real.exp_le_exp.mpr hmε)
  have hθm1 : 1 ≤ θ ^ m₀ := one_le_pow₀ hθ1
  have hθm0 : 0 < θ ^ m₀ := lt_of_lt_of_le one_pos hθm1
  set H₁ := H / θ ^ m₀ with hH₁
  have hH₁H : H₁ ≤ H := div_le_self hH0.le hθm1
  have hH₁e : H / Real.exp 1 ≤ H₁ := div_le_div_of_nonneg_left hH0.le hθm0 hθm
  have hgap : H - H₁ ≤ H * (m₀ * ε) := by
    have h1 : H / Real.exp (m₀ * ε) ≤ H₁ := div_le_div_of_nonneg_left hH0.le hθm0 hθmx
    have h2 : H / Real.exp (m₀ * ε) = H * Real.exp (-(m₀ * ε)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(m₀ * ε))) hH0.le
    linarith
  set Y := Real.exp ((Real.log H - 1) / m₀) with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_exp (div_nonneg (by linarith) hm₀pos.le)
  have hY0 : 0 < Y := by linarith
  have hYm : Y ^ m₀ = H / Real.exp 1 := by
    rw [hYdef, ← Real.exp_nat_mul,
      show (m₀ : ℝ) * ((Real.log H - 1) / m₀) = Real.log H - 1 by field_simp,
      Real.exp_sub, Real.exp_log hH0]
  set P := primesUpTo F H with hP
  set J := P.filter fun q => Y < primeNorm q with hJ
  have hmono := weight_mono p S (H := H) hH0.le
    (R := fun h => (h.card : ℝ) ≤ 12 * (p : ℝ) * b ∧ H < θ ^ h.card * setNorm h)
    (R' := fun h => ∃ q ∈ J, q ∈ h ∧ H₁ < setNorm h)
    (fun h hN hR => by
      obtain ⟨hc, hlt⟩ := hR
      have hcm : h.card ≤ m₀ := by exact_mod_cast hc.trans hm₀lo
      have hθh : θ ^ h.card ≤ θ ^ m₀ := pow_le_pow_right₀ hθ1 hcm
      have hθh0 : 0 < θ ^ h.card := lt_of_lt_of_le one_pos (one_le_pow₀ hθ1)
      have hH₁N : H₁ < setNorm h := by
        calc H₁ ≤ H / θ ^ h.card := div_le_div_of_nonneg_left hH0.le hθh0 hθh
          _ < setNorm h := by
            rw [div_lt_iff₀ hθh0]
            linarith
      by_contra hno
      push Not at hno
      have hall : ∀ q ∈ h, primeNorm q ≤ Y := by
        intro q hq
        by_contra hqY
        push Not at hqY
        have hqJ : q ∈ J := Finset.mem_filter.mpr
          ⟨(mem_primesUpTo hH0.le q).mpr ((primeNorm_le_setNorm hq).trans hN), hqY⟩
        exact absurd (hno q hqJ hq) (not_le.mpr hH₁N)
      have h1 : setNorm h ≤ Y ^ h.card :=
        (Finset.prod_le_prod₀ (fun q _ => (primeNorm_pos q).le) hall).trans_eq (Finset.prod_const Y)
      have h2 : Y ^ h.card ≤ Y ^ m₀ := pow_le_pow_right₀ hY1 hcm
      linarith)
  have hunion := weight_biUnion_le p S (H := H) hH0.le J (fun q h => q ∈ h ∧ H₁ < setNorm h)
  set c : PrimeIdeal F → Finset (PrimeIdeal F) → Prop := fun q h =>
    H₁ / primeNorm q < setNorm h ∧ setNorm h ≤ H / primeNorm q with hc
  have hper : ∀ q ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
      (q ∈ h ∧ H₁ < setNorm h)}, supportWeight p S h ≤
        ((p : ℝ) - 1) * ∑ h ∈ P.powerset with c q h, supportWeight p S h := by
    intro q _
    rw [finsum_eq_sum_filter (fun h => supportWeight p S h)
      (fun h => setNorm h ≤ H ∧ (q ∈ h ∧ H₁ < setNorm h)) hH0.le fun h hh => hh.1]
    have e : (P.powerset.filter fun h => setNorm h ≤ H ∧ (q ∈ h ∧ H₁ < setNorm h)) =
        P.powerset.filter fun h => q ∈ h ∧ H₁ < setNorm h ∧ setNorm h ≤ H := by
      refine Finset.filter_congr fun h _ => ?_
      tauto
    rw [e]
    exact weight_erase_le p S P q H₁ H
  have hswap : ∑ q ∈ J, ((p : ℝ) - 1) * ∑ h ∈ P.powerset with c q h, supportWeight p S h =
      ((p : ℝ) - 1) * ∑ h ∈ P.powerset,
        supportWeight p S h * ((J.filter fun q => c q h).card : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  set D := κ * ((m₀ : ℝ) * ε) + 2 * C * Y ^ (-1 / n) with hD
  have hD0 : 0 ≤ D := add_nonneg (mul_nonneg hκ.le (mul_nonneg hm₀pos.le hε0.le))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hY0.le _))
  have hcnt : ∀ h ∈ P.powerset, ((J.filter fun q => c q h).card : ℝ) ≤ H / setNorm h * D := by
    intro h _
    have hN0 := setNorm_pos h
    set Y' := H / setNorm h with hY'
    rcases (J.filter fun q => c q h).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hH0.le hN0.le) hD0
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨hq₀J, hq₀c⟩ := Finset.mem_filter.mp hq₀
    have hq₀Y : Y < primeNorm q₀ := (Finset.mem_filter.mp hq₀J).2
    have hq₀0 := primeNorm_pos q₀
    have hq₀Y' : primeNorm q₀ ≤ Y' := by
      rw [hY', le_div_iff₀ hN0]
      have := hq₀c.2
      rw [le_div_iff₀ hq₀0] at this
      linarith
    have hYY' : Y < Y' := lt_of_lt_of_le hq₀Y hq₀Y'
    set Y₀ := max (H₁ / setNorm h) 1 with hY₀
    have hY₀Y' : Y₀ ≤ Y' := max_le (div_le_div_of_nonneg_right hH₁H hN0.le) (by linarith)
    have hmem : ∀ q ∈ J.filter (fun q => c q h), Y₀ < primeNorm q ∧ primeNorm q ≤ Y' := by
      intro q hq
      obtain ⟨-, hc1, hc2⟩ := Finset.mem_filter.mp hq
      have hq0 := primeNorm_pos q
      refine ⟨max_lt ?_ ?_, ?_⟩
      · rw [div_lt_iff₀ hN0]
        rw [div_lt_iff₀ hq0] at hc1
        linarith
      · linarith [primeNorm_two_le q]
      · rw [hY', le_div_iff₀ hN0]
        rw [le_div_iff₀ hq0] at hc2
        linarith
    have h1 := hcount (J.filter fun q => c q h) Y₀ Y' (le_max_right _ _) hY₀Y' hmem
    have hY'0 : 0 ≤ Y' := by linarith
    have h2 : Y' - Y₀ ≤ Y' * ((m₀ : ℝ) * ε) := by
      have h4 : Y' - Y₀ ≤ Y' - H₁ / setNorm h := by linarith [le_max_left (H₁ / setNorm h) 1]
      have e : Y' - H₁ / setNorm h = (H - H₁) / setNorm h := by rw [hY']; ring
      rw [e] at h4
      calc Y' - Y₀ ≤ (H - H₁) / setNorm h := h4
        _ ≤ H * (m₀ * ε) / setNorm h := div_le_div_of_nonneg_right hgap hN0.le
        _ = Y' * (m₀ * ε) := by rw [hY']; ring
    have h3 : Y' ^ (-1 / n) ≤ Y ^ (-1 / n) :=
      Real.rpow_le_rpow_of_nonpos hY0 hYY'.le (by
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity))
    calc ((J.filter fun q => c q h).card : ℝ) ≤ κ * (Y' - Y₀) + 2 * C * (Y' * Y' ^ (-1 / n)) :=
          h1
      _ ≤ κ * (Y' * (m₀ * ε)) + 2 * C * (Y' * Y ^ (-1 / n)) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hκ.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hY'0) (by linarith))
      _ = Y' * D := by rw [hD]; ring
  have hsum1 : ∑ h ∈ P.powerset, supportWeight p S h * ((J.filter fun q => c q h).card : ℝ) ≤
      H * D * ∏ q ∈ P, (1 + allowedWeight p S q / primeNorm q) := by
    rw [← sum_weight_div_eq_prod p S P, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hw := supportWeight_nonneg p S h
    calc supportWeight p S h * ((J.filter fun q => c q h).card : ℝ)
        ≤ supportWeight p S h * (H / setNorm h * D) := mul_le_mul_of_nonneg_left (hcnt h hh) hw
      _ = H * D * (supportWeight p S h / setNorm h) := by ring
  have hprodH := hprod H hH3
  have hlast : (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
      ((h.card : ℝ) ≤ 12 * (p : ℝ) * b ∧ H < θ ^ h.card * setNorm h)}, supportWeight p S h) ≤
      ((p : ℝ) - 1) * (H * D * (Real.exp (((p : ℝ) - 1) * C₀) * Real.log H ^ kappa p F L)) := by
    calc _ ≤ ∑ q ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
          (q ∈ h ∧ H₁ < setNorm h)}, supportWeight p S h := hmono.trans hunion
      _ ≤ ∑ q ∈ J, ((p : ℝ) - 1) * ∑ h ∈ P.powerset with c q h, supportWeight p S h :=
          Finset.sum_le_sum hper
      _ = ((p : ℝ) - 1) * ∑ h ∈ P.powerset,
          supportWeight p S h * ((J.filter fun q => c q h).card : ℝ) := hswap
      _ ≤ ((p : ℝ) - 1) * (H * D * ∏ q ∈ P, (1 + allowedWeight p S q / primeNorm q)) :=
          mul_le_mul_of_nonneg_left hsum1 hp0
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprodH (mul_nonneg hH0.le hD0)) hp0
  have hscale : H * Real.log H ^ kappa p F L = scale p F L H * Real.log H := by
    unfold scale
    rw [Real.rpow_sub_one hlogH0.ne', mul_assoc, div_mul_cancel₀ _ hlogH0.ne']
  have hterm1 : Real.log H * (κ * ((m₀ : ℝ) * ε)) * b ^ M ≤ 13 * κ * p * (M + 1).factorial := by
    have he : Real.log H * ε ≤ Real.exp (-b) := by
      rw [← hexpb, hεdef, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hf := B0198.Moment.Arith.pow_mul_exp_neg_le hb0 (M + 1)
    calc Real.log H * (κ * ((m₀ : ℝ) * ε)) * b ^ M = κ * m₀ * (Real.log H * ε) * b ^ M := by ring
      _ ≤ κ * (13 * p * b) * Real.exp (-b) * b ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm₀K hκ.le) he
            (mul_nonneg hlogH0.le hε0.le) (mul_nonneg hκ.le (mul_nonneg (by positivity) hb0)))
            (pow_nonneg hb0 M)
      _ = 13 * κ * p * (b ^ (M + 1) * Real.exp (-b)) := by ring
      _ ≤ 13 * κ * p * (M + 1).factorial := mul_le_mul_of_nonneg_left hf
          (mul_nonneg (mul_nonneg (by norm_num) hκ.le) (by positivity))
  have hterm2 : Real.log H * (2 * C * Y ^ (-1 / n)) * b ^ M ≤ 2 * C := by
    have hYn : Y ^ (-1 / n) = Real.exp (-((Real.exp b - 1) / (m₀ * n))) := by
      rw [hYdef, ← Real.exp_mul, hexpb]
      congr 1
      field_simp
    have hm : 0 < (m₀ : ℝ) * n := mul_pos hm₀pos (by linarith)
    have hmK : (m₀ : ℝ) * n ≤ K * b := by
      rw [hK]
      linarith [mul_le_mul_of_nonneg_right hm₀K (by linarith : (0 : ℝ) ≤ n)]
    have h := exp_mul_pow_mul_exp_neg_le M hK0 hbK hm hmK
    rw [hYn, ← hexpb]
    calc Real.exp b * (2 * C * Real.exp (-((Real.exp b - 1) / (m₀ * n)))) * b ^ M
        = 2 * C * (Real.exp b * b ^ M * Real.exp (-((Real.exp b - 1) / (m₀ * n)))) := by ring
      _ ≤ 2 * C * 1 := mul_le_mul_of_nonneg_left h (by linarith)
      _ = 2 * C := mul_one _
  have hb0M : 0 ≤ b ^ M := pow_nonneg hb0 M
  calc _ ≤ ((p : ℝ) - 1) * (H * D * (Real.exp (((p : ℝ) - 1) * C₀) * Real.log H ^ kappa p F L)) *
        b ^ M := mul_le_mul_of_nonneg_right hlast hb0M
    _ = G * (H * Real.log H ^ kappa p F L) * (D * b ^ M) := by rw [hG]; ring
    _ = G * scale p F L H * (Real.log H * D * b ^ M) := by rw [hscale]; ring
    _ ≤ G * scale p F L H * (13 * κ * p * (M + 1).factorial + 2 * C) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG0 hsc)
        have e : Real.log H * D * b ^ M = Real.log H * (κ * ((m₀ : ℝ) * ε)) * b ^ M +
            Real.log H * (2 * C * Y ^ (-1 / n)) * b ^ M := by rw [hD]; ring
        rw [e]
        exact add_le_add hterm1 hterm2
    _ = G * (13 * κ * p * (M + 1).factorial + 2 * C) * scale p F L H := by ring

end B0199.Moment.Arith
