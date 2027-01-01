module

public import B0199.Moment.Arith.AllowedPrimes
public import B0199.Moment.Arith.WeightedSieve
public import B0198.Moment.Arith.SupportCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField
open scoped Classical

section Weights

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]

def allowedWeight (S : Finset (PrimeIdeal F)) (q : PrimeIdeal F) : ℝ :=
  if IsAllowed p S q then (p : ℝ) - 1 else 0

omit [Fact p.Prime] in
theorem p_sub_one_nonneg [Fact p.Prime] : (0 : ℝ) ≤ (p : ℝ) - 1 := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  linarith

theorem allowedWeight_nonneg (S : Finset (PrimeIdeal F)) (q : PrimeIdeal F) :
    0 ≤ allowedWeight p S q := by
  unfold allowedWeight
  split_ifs
  · exact p_sub_one_nonneg p
  · exact le_rfl

theorem allowedWeight_le (S : Finset (PrimeIdeal F)) (q : PrimeIdeal F) :
    allowedWeight p S q ≤ (p : ℝ) - 1 := by
  unfold allowedWeight
  split_ifs
  · exact le_rfl
  · exact p_sub_one_nonneg p

omit [Fact p.Prime] in
theorem supportWeight_eq_prod (S h : Finset (PrimeIdeal F)) :
    supportWeight p S h = ∏ q ∈ h, allowedWeight p S q := by
  unfold supportWeight
  split_ifs with hall
  · symm
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun q hq => by simp [allowedWeight, hall q hq]
  · simp only [not_forall] at hall
    obtain ⟨q, hq, hn⟩ := hall
    exact (Finset.prod_eq_zero hq (by simp [allowedWeight, hn])).symm

theorem supportWeight_nonneg (S h : Finset (PrimeIdeal F)) : 0 ≤ supportWeight p S h := by
  rw [supportWeight_eq_prod]
  exact Finset.prod_nonneg fun q _ => allowedWeight_nonneg p S q

omit [Fact p.Prime] in
theorem supportWeight_singleton (S : Finset (PrimeIdeal F)) (q : PrimeIdeal F) :
    supportWeight p S {q} = allowedWeight p S q := by
  rw [supportWeight_eq_prod, Finset.prod_singleton]

omit [Fact p.Prime] in
theorem norm_ge_of_allowed {S : Finset (PrimeIdeal F)} {q : PrimeIdeal F}
    (hq : IsAllowed p S q) : (p : ℝ) + 1 ≤ primeNorm q := by
  have h0 : Ideal.absNorm q.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact q.ne_bot
  have h1 : Ideal.absNorm q.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact q.isPrime.ne_top
  have hd : p ∣ Ideal.absNorm q.asIdeal - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr h0)).mp hq.2.symm
  have hle := Nat.le_of_dvd (by omega) hd
  unfold primeNorm
  have : p + 1 ≤ Ideal.absNorm q.asIdeal := by omega
  exact_mod_cast this

end Weights

theorem finsum_eq_sum_filter {F : Type} [Field F] [NumberField F]
    (f : Finset (PrimeIdeal F) → ℝ) (R : Finset (PrimeIdeal F) → Prop) [DecidablePred R]
    {H : ℝ} (hH : 0 ≤ H) (hs : ∀ h, R h → setNorm h ≤ H) :
    ∑ᶠ h ∈ {h | R h}, f h = ∑ h ∈ (primesUpTo F H).powerset with R h, f h := by
  have e : {h | R h} = (↑((primesUpTo F H).powerset.filter R) : Set (Finset (PrimeIdeal F))) := by
    ext h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hh => ⟨fun q hq =>
      (mem_primesUpTo hH q).mpr ((primeNorm_le_setNorm hq).trans (hs h hh)), hh⟩,
      fun hh => hh.2⟩
  rw [e, finsum_mem_coe_finset]

theorem sum_powerset_mono {F : Type} [Field F] [NumberField F]
    (f : Finset (PrimeIdeal F) → ℝ) (hf : ∀ h, 0 ≤ f h) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∑ h ∈ (primesUpTo F y).powerset with setNorm h ≤ y, f h ≤
      ∑ h ∈ (primesUpTo F y').powerset with setNorm h ≤ y', f h := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun h _ _ => hf h
  intro h hh
  rw [Finset.mem_filter, Finset.mem_powerset] at hh ⊢
  refine ⟨fun q hq => ?_, hh.2.trans hyy⟩
  have := (mem_primesUpTo hy q).mp (hh.1 hq)
  exact (mem_primesUpTo (hy.trans hyy) q).mpr (this.trans hyy)

section Counts

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
  [Algebra F L] [IsAlgClosure F L]

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem kappa_eq : kappa p F L = ((p : ℝ) - 1) / Module.finrank F (muField p F L) := rfl

theorem prod_allowed_le (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ y : ℝ, 3 ≤ y →
      ∏ q ∈ primesUpTo F y, (1 + allowedWeight p S q / primeNorm q) ≤
        Real.exp (((p : ℝ) - 1) * C₀) * Real.log y ^ kappa p F L := by
  obtain ⟨C₀, hC₀, h⟩ := allowed_reciprocals p F L S hS
  refine ⟨C₀, hC₀, fun y hy => ?_⟩
  have hp1 := p_sub_one_nonneg p
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hsum : ∑ q ∈ primesUpTo F y, allowedWeight p S q / primeNorm q =
      ((p : ℝ) - 1) * ∑ q ∈ primesUpTo F y with IsAllowed p S q, (primeNorm q)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold allowedWeight
    split_ifs <;> simp [div_eq_mul_inv]
  calc _ ≤ Real.exp (∑ q ∈ primesUpTo F y, allowedWeight p S q / primeNorm q) :=
        Real.prod_one_add_le_exp_sum _ fun q =>
          div_nonneg (allowedWeight_nonneg p S q) (primeNorm_pos q).le
    _ ≤ Real.exp (((p : ℝ) - 1) *
          (Real.log (Real.log y) / Module.finrank F (muField p F L) + C₀)) := by
        rw [hsum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h y hy) hp1)
    _ = _ := by
        rw [Real.rpow_def_of_pos hlog, ← Real.exp_add, kappa_eq]
        congr 1
        ring

theorem sum_prod_le (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w : PrimeIdeal F → ℝ, (∀ q, 0 ≤ w q) →
      (∀ q, w q ≤ allowedWeight p S q) → ∀ y : ℝ, 3 ≤ y →
        ∑ h ∈ (primesUpTo F y).powerset with setNorm h ≤ y, ∏ q ∈ h, w q ≤
          C₁ * y * Real.log y ^ (kappa p F L - 1) *
            ((∏ q ∈ primesUpTo F y, (1 + w q / primeNorm q)) /
              ∏ q ∈ primesUpTo F y, (1 + allowedWeight p S q / primeNorm q)) := by
  obtain ⟨C₀, hC₀, hprod⟩ := prod_allowed_le p L S hS
  have hp1 := p_sub_one_nonneg p
  set K := ((p : ℝ) - 1) * ((Module.finrank ℚ F : ℝ) * Real.log 4) + 1 with hK
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos
    (mul_nonneg hp1 (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))) one_pos
  refine ⟨K * Real.exp (((p : ℝ) - 1) * C₀), by positivity, fun w hw0 hw y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hsieve := sum_filter_powerset_le (primesUpTo F y) w hp1 hw0
    (fun q => (hw q).trans (allowedWeight_le p S q)) (by linarith : 1 < y)
  rw [← hK] at hsieve
  set Pw := ∏ q ∈ primesUpTo F y, (1 + allowedWeight p S q / primeNorm q) with hPwdef
  set Pw' := ∏ q ∈ primesUpTo F y, (1 + w q / primeNorm q) with hPw'def
  have hPw : 0 < Pw := Finset.prod_pos fun q _ => by
    have := allowedWeight_nonneg p S q
    have := primeNorm_pos q
    positivity
  have hPw' : 0 ≤ Pw' := Finset.prod_nonneg fun q _ => by
    have := hw0 q
    have := primeNorm_pos q
    positivity
  have hb := hprod y hy
  have hA : 0 ≤ K * y / Real.log y := div_nonneg (mul_nonneg hK0.le hy0.le) hlog.le
  have hq : 0 ≤ Pw' / Pw := div_nonneg hPw' hPw.le
  calc _ ≤ K * y / Real.log y * Pw' := hsieve
    _ = K * y / Real.log y * Pw * (Pw' / Pw) := by field_simp
    _ ≤ K * y / Real.log y * (Real.exp (((p : ℝ) - 1) * C₀) * Real.log y ^ kappa p F L) *
          (Pw' / Pw) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA) hq
    _ = _ := by
        rw [Real.rpow_sub_one hlog.ne']
        field_simp

theorem prod_half_le (S : Finset (PrimeIdeal F)) (Q : Set (PrimeIdeal F))
    (hQ : ∀ q ∈ Q, IsAllowed p S q) (P : Finset (PrimeIdeal F)) :
    ∏ q ∈ P, (1 + allowedWeight p S q * (if q ∈ Q then 1 / 2 else 1) / primeNorm q) ≤
      (∏ q ∈ P, (1 + allowedWeight p S q / primeNorm q)) *
        Real.exp (-(((p : ℝ) - 1) / 4) * ∑ q ∈ P with q ∈ Q, (primeNorm q)⁻¹) := by
  have e : Real.exp (-(((p : ℝ) - 1) / 4) * ∑ q ∈ P with q ∈ Q, (primeNorm q)⁻¹) =
      ∏ q ∈ P, Real.exp (-(((p : ℝ) - 1) / 4) * (if q ∈ Q then (primeNorm q)⁻¹ else 0)) := by
    rw [← Real.exp_sum, Finset.sum_filter, Finset.mul_sum]
  rw [e, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro q _
    have := allowedWeight_nonneg p S q
    have := primeNorm_pos q
    split_ifs <;> positivity
  · intro q _
    have hN := primeNorm_pos q
    split_ifs with hqQ
    · have ha := hQ q hqQ
      have hw : allowedWeight p S q = (p : ℝ) - 1 := by simp [allowedWeight, ha]
      have hge := norm_ge_of_allowed p ha
      rw [hw]
      set a := ((p : ℝ) - 1) / primeNorm q with ha'
      have ha0 : 0 ≤ a := div_nonneg (p_sub_one_nonneg p) hN.le
      have ha1 : a ≤ 1 := by
        rw [ha', div_le_one hN]
        linarith
      have e1 : ((p : ℝ) - 1) * (1 / 2) / primeNorm q = a / 2 := by
        rw [ha']
        ring
      have e2 : -(((p : ℝ) - 1) / 4) * (primeNorm q)⁻¹ = -(a / 4) := by
        rw [ha']
        ring
      rw [e1, e2]
      have hexp := Real.add_one_le_exp (-(a / 4))
      nlinarith
    · rw [mul_one, mul_zero, Real.exp_zero, mul_one]

theorem weightedSupportCounts : WeightedSupportCounts := by
  intro p _ F L _ _ _ _ _ S hS
  obtain ⟨C₁, hC₁, hmain⟩ := sum_prod_le p L S hS
  have hκ : 0 ≤ kappa p F L - 1 := by linarith [one_le_kappa p F L]
  have hG : ∀ y : ℝ, 3 ≤ y →
      ∑ h ∈ (primesUpTo F y).powerset with setNorm h ≤ y, supportWeight p S h ≤
        C₁ * y * Real.log y ^ (kappa p F L - 1) := by
    intro y hy
    have h := hmain (allowedWeight p S) (allowedWeight_nonneg p S) (fun q => le_rfl) y hy
    have hPw : 0 < ∏ q ∈ primesUpTo F y, (1 + allowedWeight p S q / primeNorm q) :=
      Finset.prod_pos fun q _ => by
        have := allowedWeight_nonneg p S q
        have := primeNorm_pos q
        positivity
    rw [div_self hPw.ne', mul_one] at h
    simpa only [supportWeight_eq_prod] using h
  set G3 := ∑ h ∈ (primesUpTo F 3).powerset with setNorm h ≤ 3, supportWeight p S h with hG3
  have hG30 : 0 ≤ G3 := Finset.sum_nonneg fun h _ => supportWeight_nonneg p S h
  have hlogH : ∀ H : ℝ, 3 ≤ H → 1 ≤ Real.log H := by
    intro H hH
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    exact h3.le.trans (Real.log_le_log (by norm_num) hH)
  have hGy : ∀ y H : ℝ, 0 ≤ y → y ≤ H → 3 ≤ H →
      ∑ h ∈ (primesUpTo F y).powerset with setNorm h ≤ y, supportWeight p S h ≤
        (C₁ + G3) * y * Real.log H ^ (kappa p F L - 1) := by
    intro y H hy hyH hH
    have hL1 : 1 ≤ Real.log H ^ (kappa p F L - 1) := Real.one_le_rpow (hlogH H hH) hκ
    have hL0 : 0 ≤ Real.log H ^ (kappa p F L - 1) := zero_le_one.trans hL1
    by_cases h3 : 3 ≤ y
    · have hly : Real.log y ^ (kappa p F L - 1) ≤ Real.log H ^ (kappa p F L - 1) :=
        Real.rpow_le_rpow (zero_le_one.trans (hlogH y h3)) (Real.log_le_log (by linarith) hyH) hκ
      have h1 := hG y h3
      have h2 : C₁ * y * Real.log y ^ (kappa p F L - 1) ≤
          C₁ * y * Real.log H ^ (kappa p F L - 1) :=
        mul_le_mul_of_nonneg_left hly (by positivity)
      have h4 : 0 ≤ G3 * y * Real.log H ^ (kappa p F L - 1) := by positivity
      nlinarith
    · rw [not_le] at h3
      by_cases h1 : 1 ≤ y
      · have hm := sum_powerset_mono (supportWeight p S) (supportWeight_nonneg p S) hy h3.le
        have h5 : G3 ≤ G3 * (y * Real.log H ^ (kappa p F L - 1)) :=
          le_mul_of_one_le_right hG30 (one_le_mul_of_one_le_of_one_le h1 hL1)
        have h6 : 0 ≤ C₁ * y * Real.log H ^ (kappa p F L - 1) := by positivity
        nlinarith
      · rw [not_le] at h1
        have hempty : ((primesUpTo F y).powerset.filter fun h => setNorm h ≤ y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _ hle
          linarith [one_le_setNorm h]
        rw [hempty, Finset.sum_empty]
        have : 0 ≤ C₁ + G3 := by positivity
        positivity
  have hmult : ∀ (c : Finset (PrimeIdeal F)) (H : ℝ), 3 ≤ H →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | c ⊆ h ∧ setNorm h ≤ H}, supportWeight p S h ≤
        (C₁ + G3) * supportWeight p S c * scale p F L H / setNorm c := by
    intro c H hH
    have hH0 : 0 ≤ H := by linarith
    have hc0 := setNorm_pos c
    rw [finsum_eq_sum_filter _ (fun h => c ⊆ h ∧ setNorm h ≤ H) hH0 fun h hh => hh.2]
    set T := (primesUpTo F H).powerset.filter
      (fun h => c ⊆ h ∧ setNorm h ≤ H) with hT
    have hsplit : ∀ h ∈ T,
        supportWeight p S h = supportWeight p S c * supportWeight p S (h \ c) := by
      intro h hh
      rw [hT, Finset.mem_filter] at hh
      rw [supportWeight_eq_prod, supportWeight_eq_prod, supportWeight_eq_prod, mul_comm,
        Finset.prod_sdiff hh.2.1]
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    have hinj : Set.InjOn (fun h => h \ c) ↑T := by
      intro h₁ hh₁ h₂ hh₂ e
      rw [Finset.mem_coe, hT, Finset.mem_filter] at hh₁ hh₂
      rw [← Finset.sdiff_union_of_subset hh₁.2.1, ← Finset.sdiff_union_of_subset hh₂.2.1]
      exact congrArg (· ∪ c) e
    have himg : T.image (fun h => h \ c) ⊆ (primesUpTo F (H / setNorm c)).powerset.filter
        fun h => setNorm h ≤ H / setNorm c := by
      intro h' hh'
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hh'
      rw [hT, Finset.mem_filter] at hh
      have hn : setNorm (h \ c) ≤ H / setNorm c := by
        rw [le_div_iff₀ hc0, ← setNorm_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hh.2.1]
        exact hh.2.2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun q hq => (mem_primesUpTo (by positivity) q).mpr
        ((primeNorm_le_setNorm hq).trans hn), hn⟩
    have hsum : ∑ h ∈ T, supportWeight p S (h \ c) ≤
        ∑ h ∈ (primesUpTo F (H / setNorm c)).powerset with setNorm h ≤ H / setNorm c,
          supportWeight p S h := by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun h _ _ => supportWeight_nonneg p S h
    have hy := hGy (H / setNorm c) H (by positivity)
      (div_le_self hH0 (one_le_setNorm c)) hH
    have hw := supportWeight_nonneg p S c
    calc supportWeight p S c * ∑ h ∈ T, supportWeight p S (h \ c)
        ≤ supportWeight p S c * ((C₁ + G3) * (H / setNorm c) *
            Real.log H ^ (kappa p F L - 1)) :=
          mul_le_mul_of_nonneg_left (hsum.trans hy) hw
      _ = _ := by
          unfold scale
          field_simp
  refine ⟨C₁ + G3, by positivity, fun H hH => ?_, hmult, fun Q l H hH => ?_,
    fun Q l H hH hQ => ?_⟩
  · have hH0 : 0 ≤ H := by linarith
    rw [finsum_eq_sum_filter _ (fun h => setNorm h ≤ H) hH0 fun h hh => hh]
    have h1 := hGy H H hH0 le_rfl hH
    unfold scale
    linarith
  · have hH0 : 0 ≤ H := by linarith
    rw [finsum_eq_sum_filter _ (fun h => setNorm h ≤ H ∧ l ≤ (h.filter (· ∈ Q)).card) hH0
      fun h hh => hh.1]
    set QH := (primesUpTo F H).filter (· ∈ Q) with hQH
    set T := (primesUpTo F H).powerset.filter (fun h =>
      setNorm h ≤ H ∧ l ≤ (h.filter (· ∈ Q)).card) with hT
    have hcover : ∀ h ∈ T, supportWeight p S h ≤
        ∑ u ∈ QH.powersetCard l, if u ⊆ h then supportWeight p S h else 0 := by
      intro h hh
      rw [hT, Finset.mem_filter, Finset.mem_powerset] at hh
      obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq hh.2.2
      have huQ : u ∈ QH.powersetCard l := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun q hq => ?_, hcard⟩
        have hq' := hu hq
        rw [Finset.mem_filter] at hq'
        rw [hQH, Finset.mem_filter]
        exact ⟨hh.1 hq'.1, hq'.2⟩
      have hle := Finset.single_le_sum (f := fun u => if u ⊆ h then supportWeight p S h else 0)
        (fun u _ => by
          split_ifs
          · exact supportWeight_nonneg p S h
          · exact le_rfl) huQ
      simp only [hu.trans (Finset.filter_subset _ _), ↓reduceIte] at hle
      exact hle
    have hinner : ∀ u ∈ QH.powersetCard l,
        ∑ h ∈ T, (if u ⊆ h then supportWeight p S h else 0) ≤
          (C₁ + G3) * scale p F L H * ∏ q ∈ u, (supportWeight p S {q} / primeNorm q) := by
      intro u _
      rw [← Finset.sum_filter]
      have h1 := hmult u H hH
      rw [finsum_eq_sum_filter _ (fun h => u ⊆ h ∧ setNorm h ≤ H) hH0 fun h hh => hh.2] at h1
      have hsub : T.filter (fun h => u ⊆ h) ⊆ (primesUpTo F H).powerset.filter
          (fun h => u ⊆ h ∧ setNorm h ≤ H) := by
        intro h hh
        rw [Finset.mem_filter, hT, Finset.mem_filter] at hh
        rw [Finset.mem_filter]
        exact ⟨hh.1.1, hh.2, hh.1.2.1⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun h _ _ => supportWeight_nonneg p S h
      have e : (C₁ + G3) * supportWeight p S u * scale p F L H / setNorm u =
          (C₁ + G3) * scale p F L H * ∏ q ∈ u, (supportWeight p S {q} / primeNorm q) := by
        simp only [supportWeight_singleton]
        rw [Finset.prod_div_distrib, ← supportWeight_eq_prod, setNorm]
        ring
      linarith
    have hscale : 0 ≤ scale p F L H := by
      unfold scale
      have := hlogH H hH
      positivity
    have hQsum : ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, supportWeight p S {q} / primeNorm q =
        ∑ q ∈ QH, supportWeight p S {q} / primeNorm q := by
      have e : {q | q ∈ Q ∧ primeNorm q ≤ H} = (↑QH : Set (PrimeIdeal F)) := by
        ext q
        rw [Finset.mem_coe, hQH, Finset.mem_filter, mem_primesUpTo hH0]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [e, finsum_mem_coe_finset]
    rw [hQsum]
    have hsym := B0198.Moment.Arith.sum_powersetCard_prod_le QH
      (fun q => supportWeight p S {q} / primeNorm q)
      (fun q => div_nonneg (supportWeight_nonneg p S {q}) (primeNorm_pos q).le) l
    calc ∑ h ∈ T, supportWeight p S h
        ≤ ∑ h ∈ T, ∑ u ∈ QH.powersetCard l, (if u ⊆ h then supportWeight p S h else 0) :=
          Finset.sum_le_sum hcover
      _ = ∑ u ∈ QH.powersetCard l, ∑ h ∈ T, (if u ⊆ h then supportWeight p S h else 0) :=
          Finset.sum_comm
      _ ≤ ∑ u ∈ QH.powersetCard l,
            (C₁ + G3) * scale p F L H * ∏ q ∈ u, (supportWeight p S {q} / primeNorm q) :=
          Finset.sum_le_sum hinner
      _ = (C₁ + G3) * scale p F L H *
            ∑ u ∈ QH.powersetCard l, ∏ q ∈ u, (supportWeight p S {q} / primeNorm q) := by
          rw [Finset.mul_sum]
      _ ≤ (C₁ + G3) * scale p F L H *
            ((∑ q ∈ QH, supportWeight p S {q} / primeNorm q) ^ l / l.factorial) :=
          mul_le_mul_of_nonneg_left hsym (by positivity)
      _ = _ := by ring
  · have hH0 : 0 ≤ H := by linarith
    rw [finsum_eq_sum_filter _ (fun h => setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l) hH0
      fun h hh => hh.1]
    set w : PrimeIdeal F → ℝ := fun q => allowedWeight p S q * (if q ∈ Q then 1 / 2 else 1)
      with hwdef
    have hw0 : ∀ q, 0 ≤ w q := fun q => mul_nonneg (allowedWeight_nonneg p S q)
      (by split_ifs <;> norm_num)
    have hwle : ∀ q, w q ≤ allowedWeight p S q := fun q => by
      have := allowedWeight_nonneg p S q
      simp only [hwdef]
      split_ifs <;> nlinarith
    have hprodw : ∀ h : Finset (PrimeIdeal F), ∏ q ∈ h, w q =
        (∏ q ∈ h, allowedWeight p S q) * (1 / 2) ^ (h.filter (· ∈ Q)).card := by
      intro h
      rw [hwdef, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
        one_pow, mul_one]
    have hpt : ∀ h ∈ (primesUpTo F H).powerset.filter (fun h =>
        setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l),
        supportWeight p S h ≤ 2 ^ l * ∏ q ∈ h, w q := by
      intro h hh
      rw [Finset.mem_filter] at hh
      rw [hprodw, supportWeight_eq_prod]
      have hm := hh.2.2
      have hW := Finset.prod_nonneg fun q (_ : q ∈ h) => allowedWeight_nonneg p S q
      have h2 : (1 : ℝ) ≤ 2 ^ l * (1 / 2) ^ (h.filter (· ∈ Q)).card := by
        rw [← Nat.sub_add_cancel hm.le, pow_add, one_div_pow, mul_assoc,
          mul_one_div_cancel (by positivity), mul_one]
        exact one_le_pow₀ (by norm_num)
      nlinarith
    have hsub : (primesUpTo F H).powerset.filter (fun h =>
        setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l) ⊆
        (primesUpTo F H).powerset.filter fun h => setNorm h ≤ H := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨hh.1, hh.2.1⟩
    have hb := hmain w hw0 hwle H hH
    have hhalf := prod_half_le p S Q hQ (primesUpTo F H)
    have hPw : 0 < ∏ q ∈ primesUpTo F H, (1 + allowedWeight p S q / primeNorm q) :=
      Finset.prod_pos fun q _ => by
        have := allowedWeight_nonneg p S q
        have := primeNorm_pos q
        positivity
    have hratio : (∏ q ∈ primesUpTo F H, (1 + w q / primeNorm q)) /
        ∏ q ∈ primesUpTo F H, (1 + allowedWeight p S q / primeNorm q) ≤
        Real.exp (-(((p : ℝ) - 1) / 4) *
          ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹) := by
      rw [div_le_iff₀ hPw, mul_comm]
      have e : ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹ =
          ∑ q ∈ primesUpTo F H with q ∈ Q, (primeNorm q)⁻¹ := by
        have e' : {q | q ∈ Q ∧ primeNorm q ≤ H} =
            (↑((primesUpTo F H).filter (· ∈ Q)) : Set (PrimeIdeal F)) := by
          ext q
          rw [Finset.mem_coe, Finset.mem_filter, mem_primesUpTo hH0]
          exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
        rw [e', finsum_mem_coe_finset]
      rw [e]
      exact hhalf
    have hscale : 0 ≤ H * Real.log H ^ (kappa p F L - 1) := by
      have := hlogH H hH
      positivity
    have hexp := Real.exp_pos (-(((p : ℝ) - 1) / 4) *
      ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹)
    have h2l : (0 : ℝ) < 2 ^ l := by positivity
    calc ∑ h ∈ (primesUpTo F H).powerset.filter (fun h =>
          setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l), supportWeight p S h
        ≤ ∑ h ∈ (primesUpTo F H).powerset.filter (fun h =>
          setNorm h ≤ H ∧ (h.filter (· ∈ Q)).card < l), 2 ^ l * ∏ q ∈ h, w q :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ h ∈ (primesUpTo F H).powerset.filter (fun h => setNorm h ≤ H),
            2 ^ l * ∏ q ∈ h, w q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ =>
            mul_nonneg h2l.le (Finset.prod_nonneg fun q _ => hw0 q)
      _ = 2 ^ l * ∑ h ∈ (primesUpTo F H).powerset.filter (fun h => setNorm h ≤ H),
            ∏ q ∈ h, w q := by rw [Finset.mul_sum]
      _ ≤ 2 ^ l * (C₁ * H * Real.log H ^ (kappa p F L - 1) *
            Real.exp (-(((p : ℝ) - 1) / 4) *
              ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ h2l.le
          refine hb.trans ?_
          have hc : 0 ≤ C₁ * H * Real.log H ^ (kappa p F L - 1) := by
            have := hlogH H hH
            positivity
          exact mul_le_mul_of_nonneg_left hratio hc
      _ ≤ (C₁ + G3) * 2 ^ l * Real.exp (-(((p : ℝ) - 1) / 4) *
            ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹) * scale p F L H := by
          unfold scale
          have hx : 0 ≤ 2 ^ l * Real.exp (-(((p : ℝ) - 1) / 4) *
              ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ H}, (primeNorm q)⁻¹) *
                (H * Real.log H ^ (kappa p F L - 1)) := by positivity
          nlinarith

end Counts

end B0199.Moment.Arith
