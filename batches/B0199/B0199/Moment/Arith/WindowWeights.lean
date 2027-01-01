module

public import B0199.Moment.Arith.SupportTails

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open scoped Classical

theorem cell_parameters {b : ℝ} (hb : 2 ≤ b) :
    Real.exp 2 ≤ Real.exp (b ^ 8) ∧ 1 < 1 + Real.exp (-b ^ 2) ∧ 1 + Real.exp (-b ^ 2) ≤ 2 := by
  refine ⟨Real.exp_le_exp.mpr ?_, by linarith [Real.exp_pos (-b ^ 2)], ?_⟩
  · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 8
    norm_num at this
    linarith
  · have : Real.exp (-b ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
  [Algebra F L] [IsAlgClosure F L]

theorem weight_biUnion_le (S : Finset (PrimeIdeal F)) {H : ℝ} (hH : 0 ≤ H) {ι : Type*}
    (J : Finset ι) (R : ι → Finset (PrimeIdeal F) → Prop) :
    ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ ∃ j ∈ J, R j h}, supportWeight p S h ≤
      ∑ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R j h},
        supportWeight p S h := by
  rw [finsum_eq_sum_filter (fun h => supportWeight p S h)
    (fun h => setNorm h ≤ H ∧ ∃ j ∈ J, R j h) hH fun h hh => hh.1]
  rw [Finset.sum_congr rfl fun j _ => finsum_eq_sum_filter (fun h => supportWeight p S h)
    (fun h => setNorm h ≤ H ∧ R j h) hH fun h hh => hh.1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun h _ => ?_
  have hnn : ∀ j ∈ J, 0 ≤ if setNorm h ≤ H ∧ R j h then supportWeight p S h else 0 :=
    fun j _ => by split_ifs <;> simp [supportWeight_nonneg]
  split_ifs with hc
  · obtain ⟨hN, j, hj, hR⟩ := hc
    calc supportWeight p S h = if setNorm h ≤ H ∧ R j h then supportWeight p S h else 0 := by
          simp [hN, hR]
      _ ≤ _ := Finset.single_le_sum hnn hj
  · exact Finset.sum_nonneg hnn

variable {p} in
theorem weight_window (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ ∃ t : ℝ,
          Real.log (Real.log H) ^ (1 / 5 : ℝ) < ((h.filter fun q =>
            t ≤ B0198.Moment.Arith.loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ∧
            B0198.Moment.Arith.loglogLevel (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q ≤ t + 1).card : ℝ)},
          supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨A, hA, hcount⟩ := weight_intersection_le p L S hS
  obtain ⟨σ₀, hσ₀, hwin⟩ := B0198.Moment.Arith.sum_inv_window_le F
  intro M
  refine ⟨5 * A * (5 * (M + 1)).factorial, ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hroot : Tendsto (fun b : ℝ => b ^ (1 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop 2,
    hb.eventually (hroot.eventually_ge_atTop (4 * Real.exp 1 * (((p : ℝ) - 1) * σ₀)))]
    with H hH3 hb2 hroot'
  set b := Real.log (Real.log H) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set θ := 1 + Real.exp (-b ^ 2) with hθdef
  obtain ⟨hZ, hθ1, hθ2⟩ := cell_parameters hb2
  have hb0 : 0 ≤ b := by linarith
  set x := b ^ (1 / 5 : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg hb0 _
  have hbx : b = x ^ (5 : ℕ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  set l := ⌊x⌋₊ + 1 with hl
  have hxl : x ≤ l := by
    rw [hl]
    push_cast
    exact (Nat.lt_floor_add_one x).le
  set J := Finset.Icc (-3 : ℤ) ⌊b⌋ with hJ
  set W : ℤ → Finset (PrimeIdeal F) := fun j => (primesUpTo F H).filter fun q =>
    (j : ℝ) ≤ Real.log (Real.log (primeNorm q)) ∧ Real.log (Real.log (primeNorm q)) ≤ j + 3
    with hW
  have hlev := fun q : PrimeIdeal F => B0198.Moment.Arith.loglogLevel_bounds (F := F) hZ hθ1 hθ2 q
  have hmono := weight_mono p S (H := H) (by linarith)
    (R := fun h => ∃ t : ℝ, x < ((h.filter fun q => t ≤ B0198.Moment.Arith.loglogLevel Z θ q ∧
      B0198.Moment.Arith.loglogLevel Z θ q ≤ t + 1).card : ℝ))
    (R' := fun h => ∃ j ∈ J, l ≤ (W j ∩ h).card)
    (fun h hN hR => by
      obtain ⟨t, ht⟩ := hR
      set E := h.filter fun q => t ≤ B0198.Moment.Arith.loglogLevel Z θ q ∧
        B0198.Moment.Arith.loglogLevel Z θ q ≤ t + 1 with hE
      have hNq : ∀ q ∈ h, primeNorm q ≤ H := fun q hq => (primeNorm_le_setNorm hq).trans hN
      have hEsub : E ⊆ W ⌊t⌋ ∩ h := by
        intro q hq
        obtain ⟨hqh, h1, h2⟩ := Finset.mem_filter.mp hq
        have hf := Int.floor_le t
        have hf' := Int.lt_floor_add_one t
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, hqh⟩
        · exact (mem_primesUpTo (by linarith) q).mpr (hNq q hqh)
        · linarith [(hlev q).2]
        · linarith [(hlev q).1]
      have hEpos : E.Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < E.card := lt_of_le_of_lt hx0 ht
        exact_mod_cast this
      obtain ⟨q, hq⟩ := hEpos
      obtain ⟨hqh, h1, h2⟩ := Finset.mem_filter.mp hq
      have hqb : Real.log (Real.log (primeNorm q)) ≤ b :=
        Real.log_le_log (B0198.Moment.Arith.log_primeNorm_pos q)
          (Real.log_le_log (primeNorm_pos q) (hNq q hqh))
      have hq1 := B0198.Moment.Arith.neg_one_lt_loglog q
      refine ⟨⌊t⌋, ?_, ?_⟩
      · rw [hJ, Finset.mem_Icc]
        constructor
        · apply Int.le_floor.mpr
          push_cast
          linarith [(hlev q).1]
        · apply Int.floor_mono
          linarith [(hlev q).2]
      · have : x < ((W ⌊t⌋ ∩ h).card : ℝ) :=
          lt_of_lt_of_le ht (by exact_mod_cast Finset.card_le_card hEsub)
        exact Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr this))
  have hunion := weight_biUnion_le p S (H := H) (by linarith) J
    (fun j h => l ≤ (W j ∩ h).card)
  have hterm : ∀ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (W j ∩ h).card},
      supportWeight p S h ≤ A * scale p F L H * (1 / 4) ^ l := by
    intro j _
    have hσ : ∑ q ∈ W j, (primeNorm q)⁻¹ ≤ σ₀ :=
      hwin j (W j) fun q hq => (Finset.mem_filter.mp hq).2
    have hσ0 : 0 ≤ ∑ q ∈ W j, (primeNorm q)⁻¹ :=
      Finset.sum_nonneg fun q _ => (inv_pos.mpr (primeNorm_pos q)).le
    have hp0 := p_sub_one_nonneg p
    have hq := B0198.Moment.Arith.pow_div_factorial_le_quarter (mul_nonneg hp0 hσ₀.le) l
      (by linarith)
    have hAs : 0 ≤ A * scale p F L H := mul_nonneg hA.le (scale_nonneg p L (by linarith))
    calc _ ≤ A * scale p F L H * (((p : ℝ) - 1) * ∑ q ∈ W j, (primeNorm q)⁻¹) ^ l /
          l.factorial := hcount H (W j) l hH3
      _ = A * scale p F L H * ((((p : ℝ) - 1) * ∑ q ∈ W j, (primeNorm q)⁻¹) ^ l /
          l.factorial) := by ring
      _ ≤ A * scale p F L H * ((((p : ℝ) - 1) * σ₀) ^ l / l.factorial) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (mul_nonneg hp0 hσ0) (mul_le_mul_of_nonneg_left hσ hp0) l) (Nat.cast_nonneg _)) hAs
      _ ≤ A * scale p F L H * (1 / 4) ^ l := mul_le_mul_of_nonneg_left hq hAs
  have hJc : (J.card : ℝ) ≤ b + 4 := by
    rw [hJ, Int.card_Icc]
    have h0 : 0 ≤ ⌊b⌋ + 1 - (-3) := by
      have : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb0
      omega
    have e : (((⌊b⌋ + 1 - (-3)).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - (-3) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [e]
    push_cast
    linarith [Int.floor_le b]
  have hAs : 0 ≤ A * scale p F L H := mul_nonneg hA.le (scale_nonneg p L (by linarith))
  have hsum : ∑ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (W j ∩ h).card},
      supportWeight p S h ≤ (b + 4) * (A * scale p F L H * (1 / 4) ^ l) := by
    calc _ ≤ ∑ j ∈ J, A * scale p F L H * (1 / 4) ^ l := Finset.sum_le_sum hterm
      _ = J.card * (A * scale p F L H * (1 / 4) ^ l) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b + 4) * (A * scale p F L H * (1 / 4) ^ l) :=
          mul_le_mul_of_nonneg_right hJc (by positivity)
  have hbM := B0198.Moment.Arith.pow_mul_quarter_le hx0 (5 * (M + 1)) l hxl
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hb5 : (b + 4) * b ^ M ≤ 5 * x ^ (5 * (M + 1)) := by
    have e : x ^ (5 * (M + 1)) = b ^ (M + 1) := by rw [hbx, ← pow_mul]
    rw [e, pow_succ]
    nlinarith
  have hq0 : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
  calc _ ≤ (∑ j ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
        l ≤ (W j ∩ h).card}, supportWeight p S h) * b ^ M :=
        mul_le_mul_of_nonneg_right (hmono.trans hunion) hbM0
    _ ≤ (b + 4) * (A * scale p F L H * (1 / 4) ^ l) * b ^ M :=
        mul_le_mul_of_nonneg_right hsum hbM0
    _ = A * scale p F L H * ((b + 4) * b ^ M * (1 / 4) ^ l) := by ring
    _ ≤ A * scale p F L H * (5 * x ^ (5 * (M + 1)) * (1 / 4) ^ l) := by gcongr
    _ = 5 * (A * scale p F L H) * (x ^ (5 * (M + 1)) * (1 / 4) ^ l) := by ring
    _ ≤ 5 * (A * scale p F L H) * (5 * (M + 1)).factorial := by gcongr
    _ = 5 * A * (5 * (M + 1)).factorial * scale p F L H := by ring

end B0199.Moment.Arith
