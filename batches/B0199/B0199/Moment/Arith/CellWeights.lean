module

public import B0199.Moment.Arith.WindowWeights
public import B0198.Moment.Arith.CellCounts

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open B0198.Moment.Arith (cellIndex cellIndex_bounds)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

variable (F) in
theorem sum_inv_same_cell_le :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 2 ≤ b → (Module.finrank ℚ F : ℝ) ≤ b →
      ∀ (P : Finset (PrimeIdeal F)) (q : PrimeIdeal F), Real.exp (b ^ 8) < primeNorm q →
        ∑ q' ∈ P.filter (fun q' => Real.exp (b ^ 8) < primeNorm q' ∧
            cellIndex (Real.exp (b ^ 8)) (1 + Real.exp (-b ^ 2)) q' =
              cellIndex (Real.exp (b ^ 8)) (1 + Real.exp (-b ^ 2)) q), (primeNorm q')⁻¹ ≤
          K * Real.exp (-b ^ 2) := by
  obtain ⟨κ, C, hκ, hC, hcell⟩ := B0198.Moment.Arith.sum_inv_primeNorm_cell_le F
  refine ⟨2 * κ + 4 * C, by positivity, fun b hb2 hbn P q hq => ?_⟩
  set Z := Real.exp (b ^ 8) with hZdef
  set θ := 1 + Real.exp (-b ^ 2) with hθdef
  obtain ⟨hZ, hθ1, hθ2⟩ := cell_parameters hb2
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ2 : (2 : ℝ) ≤ Z := le_trans (by linarith [Real.add_one_le_exp 2]) hZ
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set n := (Module.finrank ℚ F : ℝ) with hndef
  have hb2b8 : b ^ 2 ≤ b ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hτ0 : Z ^ (-1 / n) ≤ Real.exp (-b ^ 2) := by
    rw [hZdef, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have h8 : n * b ^ 2 ≤ b ^ 8 := by
      have e : b ^ 8 = b ^ 5 * b ^ 3 := by ring
      have h5 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
      have h3 : n * b ^ 2 ≤ b ^ 3 := by
        rw [pow_succ]
        nlinarith [sq_nonneg b]
      rw [e]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ b by linarith) 3]
    rw [show b ^ 8 * (-1 / n) = -(b ^ 8 / n) by ring, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    linarith
  have hZb : Z⁻¹ ≤ Real.exp (-b ^ 2) := by
    rw [hZdef, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hc0, -, -⟩ := cellIndex_bounds hZ0 hθ1 hq
  set Y := Z * θ ^ cellIndex Z θ q with hY
  have hZY : Z ≤ Y := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hθ1.le hc0)
  have h := hcell (P.filter fun q' => Z < primeNorm q' ∧ cellIndex Z θ q' = cellIndex Z θ q) Y θ
    (hZ2.trans hZY) hθ1.le hθ2 (by
      intro q' hq'
      obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq'
      obtain ⟨-, hlo', hhi'⟩ := cellIndex_bounds hZ0 hθ1 hq1
      rw [hq2] at hlo' hhi'
      refine ⟨hlo', ?_⟩
      rw [zpow_add_one₀ (by linarith)] at hhi'
      rw [hY]
      linarith)
  have h1 : Y ^ (-1 / n) ≤ Z ^ (-1 / n) :=
    Real.rpow_le_rpow_of_nonpos hZ0 hZY (by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity))
  have h2 : κ / Y ≤ κ * Z⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hZ0 hZY) hκ.le
  have h3 : θ - 1 = Real.exp (-b ^ 2) := by rw [hθdef]; ring
  rw [h3] at h
  calc _ ≤ κ * Real.exp (-b ^ 2) + κ / Y + 4 * C * Y ^ (-1 / n) := h
    _ ≤ κ * Real.exp (-b ^ 2) + κ * Real.exp (-b ^ 2) + 4 * C * Real.exp (-b ^ 2) := by
        gcongr
        · exact h2.trans (mul_le_mul_of_nonneg_left hZb hκ.le)
        · exact h1.trans hτ0
    _ = (2 * κ + 4 * C) * Real.exp (-b ^ 2) := by ring

variable {p : ℕ} [Fact p.Prime] (L : Type) [Field L] [Algebra F L] [IsAlgClosure F L]

theorem weight_same_cell (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ ∃ q ∈ h, ∃ q' ∈ h, q ≠ q' ∧
          Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ∧
          Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q' ∧
          cellIndex (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q =
            cellIndex (Real.exp (Real.log (Real.log H) ^ 8))
              (1 + Real.exp (-Real.log (Real.log H) ^ 2)) q'}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨C₁, hC₁, -, hcont, -, -⟩ := weightedSupportCounts p F L S hS
  obtain ⟨K, hK, hcell⟩ := sum_inv_same_cell_le F
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  intro M
  refine ⟨C₁ * ((p : ℝ) - 1) ^ 2 * K * ((M + 1).factorial + CM * M.factorial), ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop 2,
    hb.eventually_ge_atTop (Module.finrank ℚ F : ℝ)] with H hH3 hb2 hbn
  set b := Real.log (Real.log H) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set θ := 1 + Real.exp (-b ^ 2) with hθdef
  have hb0 : 0 ≤ b := by linarith
  have hp0 := p_sub_one_nonneg p
  set P := primesUpTo F H with hP
  set f : PrimeIdeal F → ℝ := fun q => (primeNorm q)⁻¹ with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => (inv_pos.mpr (primeNorm_pos q)).le
  set cond : PrimeIdeal F → PrimeIdeal F → Prop := fun q q' => q ≠ q' ∧ Z < primeNorm q ∧
    Z < primeNorm q' ∧ cellIndex Z θ q = cellIndex Z θ q' with hcond
  set J := (P ×ˢ P).filter fun e => cond e.1 e.2 with hJ
  have hmono := weight_mono p S (H := H) (by linarith)
    (R := fun h => ∃ q ∈ h, ∃ q' ∈ h, cond q q')
    (R' := fun h => ∃ e ∈ J, {e.1, e.2} ⊆ h)
    (fun h hN hR => by
      obtain ⟨q, hq, q', hq', hc⟩ := hR
      have hmem : ∀ r ∈ h, r ∈ P := fun r hr => by
        rw [hP, mem_primesUpTo (by linarith)]
        exact (primeNorm_le_setNorm hr).trans hN
      refine ⟨(q, q'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem q hq, hmem q' hq'⟩,
        hc⟩, ?_⟩
      exact Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hq'⟩)
  have hunion := weight_biUnion_le p S (H := H) (by linarith) J
    (fun e h => {e.1, e.2} ⊆ h)
  have hsc : 0 ≤ scale p F L H := scale_nonneg p L (by linarith)
  have hterm : ∀ e ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ {e.1, e.2} ⊆ h},
      supportWeight p S h ≤ C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H * (f e.1 * f e.2) := by
    intro e he
    have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.1
    have h2 := hcont {e.1, e.2} H hH3
    have hset : {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ {e.1, e.2} ⊆ h} =
        {h | {e.1, e.2} ⊆ h ∧ setNorm h ≤ H} := by
      ext h
      exact and_comm
    rw [hset]
    refine h2.trans ?_
    have hw : supportWeight p S {e.1, e.2} ≤ ((p : ℝ) - 1) ^ 2 := by
      rw [supportWeight_eq_prod, Finset.prod_pair hne, sq]
      exact mul_le_mul (allowedWeight_le p S _) (allowedWeight_le p S _)
        (allowedWeight_nonneg p S _) hp0
    have hN : setNorm {e.1, e.2} = primeNorm e.1 * primeNorm e.2 := by
      rw [setNorm, Finset.prod_pair hne]
    rw [hN]
    simp only [hf]
    rw [div_eq_mul_inv, mul_inv]
    have hi : 0 ≤ (primeNorm e.1)⁻¹ * (primeNorm e.2)⁻¹ := mul_nonneg (hf0 _) (hf0 _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw hC₁.le) hsc) hi
  have hpair : ∑ e ∈ J, f e.1 * f e.2 ≤ K * Real.exp (-b ^ 2) * ∑ q ∈ P, f q := by
    rw [hJ, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq : Z < primeNorm q
    · have h1 := hcell b hb2 hbn P q hq
      calc ∑ q' ∈ P, (if cond q q' then f q * f q' else 0)
          ≤ ∑ q' ∈ P.filter (fun q' => Z < primeNorm q' ∧ cellIndex Z θ q' = cellIndex Z θ q),
              f q * f q' := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun q' _ => ?_
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.2.1, h1.2.2.2.symm⟩ h2
            · exact mul_nonneg (hf0 q) (hf0 q')
            · exact le_rfl
        _ = f q * ∑ q' ∈ P.filter (fun q' => Z < primeNorm q' ∧
              cellIndex Z θ q' = cellIndex Z θ q), f q' := by rw [Finset.mul_sum]
        _ ≤ f q * (K * Real.exp (-b ^ 2)) := mul_le_mul_of_nonneg_left h1 (hf0 q)
        _ = K * Real.exp (-b ^ 2) * f q := by ring
    · have : ∀ q' ∈ P, (if cond q q' then f q * f q' else 0) = 0 := fun q' _ => by
        split_ifs with hc
        exacts [absurd hc.2.1 hq, rfl]
      exact (Finset.sum_eq_zero this).trans_le
        (mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (hf0 q))
  have hσ : ∑ q ∈ P, f q ≤ b + CM := by
    have h1 := (abs_le.mp (hmer H hH3)).2
    rw [B0198.Moment.Arith.reciprocalSum_true] at h1
    linarith
  have hσ0 : 0 ≤ ∑ q ∈ P, f q := Finset.sum_nonneg fun q _ => hf0 q
  have hC0 : 0 ≤ C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H :=
    mul_nonneg (mul_nonneg hC₁.le (sq_nonneg _)) hsc
  have hsum : ∑ e ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ {e.1, e.2} ⊆ h},
      supportWeight p S h ≤ C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H *
        (K * Real.exp (-b ^ 2) * (b + CM)) := by
    calc _ ≤ ∑ e ∈ J, C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H * (f e.1 * f e.2) :=
          Finset.sum_le_sum hterm
      _ = C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H * ∑ e ∈ J, f e.1 * f e.2 := by
          rw [Finset.mul_sum]
      _ ≤ C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H * (K * Real.exp (-b ^ 2) * ∑ q ∈ P, f q) :=
          mul_le_mul_of_nonneg_left hpair hC0
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hσ (mul_nonneg hK.le (Real.exp_pos _).le)) hC0
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hexp : Real.exp (-b ^ 2) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by nlinarith)
  have hfin : Real.exp (-b ^ 2) * (b + CM) * b ^ M ≤ (M + 1).factorial + CM * M.factorial := by
    have h1 := B0198.Moment.Arith.pow_mul_exp_neg_le hb0 (M + 1)
    have h2 := B0198.Moment.Arith.pow_mul_exp_neg_le hb0 M
    calc Real.exp (-b ^ 2) * (b + CM) * b ^ M ≤ Real.exp (-b) * (b + CM) * b ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (by linarith)) hbM0
      _ = b ^ (M + 1) * Real.exp (-b) + CM * (b ^ M * Real.exp (-b)) := by ring
      _ ≤ (M + 1).factorial + CM * M.factorial :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hCM.le)
  calc _ ≤ (∑ e ∈ J, ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ {e.1, e.2} ⊆ h},
        supportWeight p S h) * b ^ M := mul_le_mul_of_nonneg_right (hmono.trans hunion) hbM0
    _ ≤ C₁ * ((p : ℝ) - 1) ^ 2 * scale p F L H * (K * Real.exp (-b ^ 2) * (b + CM)) * b ^ M :=
        mul_le_mul_of_nonneg_right hsum hbM0
    _ = C₁ * ((p : ℝ) - 1) ^ 2 * K * scale p F L H * (Real.exp (-b ^ 2) * (b + CM) * b ^ M) := by
        ring
    _ ≤ C₁ * ((p : ℝ) - 1) ^ 2 * K * scale p F L H * ((M + 1).factorial + CM * M.factorial) :=
        mul_le_mul_of_nonneg_left hfin
          (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (sq_nonneg _)) hK.le) hsc)
    _ = _ := by ring

end B0199.Moment.Arith
