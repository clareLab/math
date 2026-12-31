module

public import B0198.Moment.Arith.WindowCounts

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem pow_mul_exp_neg_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    b ^ n * Real.exp (-b) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp b hb n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos b)]
  linarith

theorem scale_bounds {X : ℕ} (hX : 2 ^ 16 ≤ X) :
    2 ≤ Real.log (Real.log X) ∧ Real.exp 2 ≤ Real.exp (Real.log (Real.log X) ^ 8) ∧
      1 < 1 + Real.exp (-Real.log (Real.log X)) ∧
      1 + Real.exp (-Real.log (Real.log X)) ≤ 2 ∧
      Real.exp (Real.log (Real.log X)) = Real.log X := by
  have hb2 := two_le_loglog hX
  refine ⟨hb2, ?_, by linarith [Real.exp_pos (-Real.log (Real.log X))], ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb2 8
    linarith
  · linarith [Real.exp_le_one_iff.mpr (show -Real.log (Real.log X) ≤ 0 by linarith)]
  · exact exp_loglog (le_trans (by norm_num) hX)

theorem rapidlyDecreasing_cell (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    RapidlyDecreasing fun X a => ¬ ∀ p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
        : Set (PrimeIdeal F)) | Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p},
      ∀ q ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p}, p ≠ q →
      cellIndex (Real.exp (Real.log (Real.log X) ^ 8)) (1 + Real.exp (-Real.log (Real.log X))) p ≠
        cellIndex (Real.exp (Real.log (Real.log X) ^ 8))
          (1 + Real.exp (-Real.log (Real.log X))) q := by
  obtain ⟨A, hA, hcount⟩ := card_sample_supports_le S hS
  obtain ⟨κ, C, hκ, hC, hcell⟩ := sum_inv_primeNorm_cell_le F
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  intro M
  refine ⟨A * (2 * κ + 4 * C) * ((M + 1).factorial + CM * M.factorial), ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 ^ 16),
    hb.eventually_ge_atTop (Module.finrank ℚ F : ℝ)] with X hX hbn
  obtain ⟨hb2, hZ, hρ1, hρ2, hexpb⟩ := scale_bounds hX
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hb0 : 0 ≤ b := by linarith
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ2 : (2 : ℝ) ≤ Z := le_trans (by linarith [Real.add_one_le_exp 2]) hZ
  have hX3 : (3 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 16 ≤ X := by exact_mod_cast hX
    linarith
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set n := (Module.finrank ℚ F : ℝ) with hndef
  have hτ0 : Z ^ (-1 / n) ≤ Real.exp (-b) := by
    rw [hZdef, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have h7 : b ≤ b ^ 7 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h8 : n * b ≤ b ^ 8 := by
      have : b ^ 8 = b ^ 7 * b := by ring
      rw [this]
      nlinarith
    rw [show b ^ 8 * (-1 / n) = -(b ^ 8 / n) by ring, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    linarith
  have hZb : Z⁻¹ ≤ Real.exp (-b) := by
    rw [hZdef, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : b ≤ b ^ 8 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  set τ := (2 * κ + 4 * C) * Real.exp (-b) with hτ
  set P := primesUpTo F X with hP
  have hcellsum : ∀ p : PrimeIdeal F, Z < primeNorm p →
      ∑ q ∈ P.filter (fun q => Z < primeNorm q ∧ cellIndex Z ρ q = cellIndex Z ρ p),
        (primeNorm q)⁻¹ ≤ τ := by
    intro p hp
    obtain ⟨hc0, hlo, -⟩ := cellIndex_bounds hZ0 hρ1 hp
    set Y := Z * ρ ^ cellIndex Z ρ p with hY
    have hZY : Z ≤ Y := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hρ1.le hc0)
    have hY0 : 0 < Y := lt_of_lt_of_le hZ0 hZY
    have h := hcell (P.filter fun q => Z < primeNorm q ∧ cellIndex Z ρ q = cellIndex Z ρ p) Y ρ
      (hZ2.trans hZY) hρ1.le hρ2 (by
        intro q hq
        obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hlo', hhi'⟩ := cellIndex_bounds hZ0 hρ1 hq1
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
    have h3 : ρ - 1 = Real.exp (-b) := by rw [hρdef]; ring
    rw [h3] at h
    calc _ ≤ κ * Real.exp (-b) + κ / Y + 4 * C * Y ^ (-1 / n) := h
      _ ≤ κ * Real.exp (-b) + κ * Real.exp (-b) + 4 * C * Real.exp (-b) := by
          gcongr
          · exact h2.trans (mul_le_mul_of_nonneg_left hZb hκ.le)
          · exact h1.trans hτ0
      _ = τ := by rw [hτ]; ring
  set Pairs := (P ×ˢ P).filter fun pq : PrimeIdeal F × PrimeIdeal F => pq.1 ≠ pq.2 ∧
    Z < primeNorm pq.1 ∧ Z < primeNorm pq.2 ∧ cellIndex Z ρ pq.1 = cellIndex Z ρ pq.2 with hPairs
  set R := (sample_finite (F := F) X).toFinset with hR
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ ¬ ∀ p ∈
      {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) | Z < primeNorm p},
      ∀ q ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        Z < primeNorm p}, p ≠ q → cellIndex Z ρ p ≠ cellIndex Z ρ q} ⊆
      ↑(Pairs.biUnion fun pq => R.filter fun a => {pq.1, pq.2} ⊆ supportFinset S a) := by
    rintro a ⟨ha, hfail⟩
    simp only [not_forall, not_not] at hfail
    obtain ⟨p, hp, q, hq, hpq, hcpq⟩ := hfail
    have hp' : p ∈ supportFinset S a := (mem_supportFinset S a p).mpr hp.1
    have hq' : q ∈ supportFinset S a := (mem_supportFinset S a q).mpr hq.1
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(p, q), ?_, ?_⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpq, hp.2, hq.2, hcpq⟩
      · exact (mem_primesUpTo (Nat.cast_nonneg X) p).mpr (primeNorm_le_of_mem_support S hS ha hp')
      · exact (mem_primesUpTo (Nat.cast_nonneg X) q).mpr (primeNorm_le_of_mem_support S hS ha hq')
    · refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ha, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp'
      · rw [Finset.mem_singleton.mp hr]
        exact hq'
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hterm : ∀ pq ∈ Pairs, ((R.filter fun a => {pq.1, pq.2} ⊆ supportFinset S a).card : ℝ) ≤
      A * X * ((primeNorm pq.1)⁻¹ * (primeNorm pq.2)⁻¹) := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2.1
    have he : (↑(R.filter fun a => {pq.1, pq.2} ⊆ supportFinset S a) : Set (SquareClass F)) =
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ {pq.1, pq.2} ⊆ supportFinset S a} := by
      ext a
      rw [Finset.coe_filter]
      show (a ∈ R ∧ _) ↔ (a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ _)
      rw [hR, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    refine (hcount X {pq.1, pq.2}).trans_eq ?_
    rw [supportNorm, norm_supportIdeal, Finset.prod_pair hne, div_eq_mul_inv, mul_inv]
  have hpairsum : ∑ pq ∈ Pairs, (primeNorm pq.1)⁻¹ * (primeNorm pq.2)⁻¹ ≤
      τ * ∑ p ∈ P, (primeNorm p)⁻¹ := by
    rw [hPairs, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : Z < primeNorm p
    · calc _ ≤ ∑ q ∈ P, if Z < primeNorm q ∧ cellIndex Z ρ q = cellIndex Z ρ p then
              (primeNorm p)⁻¹ * (primeNorm q)⁻¹ else 0 := by
            apply Finset.sum_le_sum
            intro q _
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.2.1, h1.2.2.2.symm⟩ h2
            · exact mul_nonneg (inv_pos.mpr (primeNorm_pos p)).le
                (inv_pos.mpr (primeNorm_pos q)).le
            · exact le_rfl
        _ = (primeNorm p)⁻¹ * ∑ q ∈ P.filter (fun q => Z < primeNorm q ∧
              cellIndex Z ρ q = cellIndex Z ρ p), (primeNorm q)⁻¹ := by
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            split_ifs <;> simp
        _ ≤ (primeNorm p)⁻¹ * τ :=
            mul_le_mul_of_nonneg_left (hcellsum p hp) (inv_pos.mpr (primeNorm_pos p)).le
        _ = τ * (primeNorm p)⁻¹ := mul_comm _ _
    · rw [Finset.sum_eq_zero]
      · have : 0 ≤ τ := by rw [hτ]; positivity
        exact mul_nonneg this (inv_pos.mpr (primeNorm_pos p)).le
      · intro q _
        exact ite_eq_right_iff.mpr fun h => absurd h.2.1 hp
  have hmerX : ∑ p ∈ P, (primeNorm p)⁻¹ ≤ b + CM := by
    have h1 := (abs_le.mp (hmer X hX3)).2
    rw [reciprocalSum_true] at h1
    linarith
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hcount' : (((Pairs.biUnion fun pq => R.filter fun a =>
      {pq.1, pq.2} ⊆ supportFinset S a).card : ℕ) : ℝ) ≤ A * X * (τ * (b + CM)) := by
    calc _ ≤ ∑ pq ∈ Pairs, ((R.filter fun a => {pq.1, pq.2} ⊆ supportFinset S a).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ pq ∈ Pairs, A * X * ((primeNorm pq.1)⁻¹ * (primeNorm pq.2)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = A * X * ∑ pq ∈ Pairs, (primeNorm pq.1)⁻¹ * (primeNorm pq.2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ A * X * (τ * ∑ p ∈ P, (primeNorm p)⁻¹) := mul_le_mul_of_nonneg_left hpairsum hAX
      _ ≤ A * X * (τ * (b + CM)) := by
          apply mul_le_mul_of_nonneg_left _ hAX
          apply mul_le_mul_of_nonneg_left hmerX
          rw [hτ]
          positivity
  have he1 := pow_mul_exp_neg_le hb0 (M + 1)
  have he2 := pow_mul_exp_neg_le hb0 M
  have hκC : 0 ≤ 2 * κ + 4 * C := by positivity
  calc _ ≤ (((Pairs.biUnion fun pq => R.filter fun a =>
        {pq.1, pq.2} ⊆ supportFinset S a).card : ℕ) : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ A * X * (τ * (b + CM)) * b ^ M := mul_le_mul_of_nonneg_right hcount' hbM0
    _ = A * X * (2 * κ + 4 * C) * (b ^ (M + 1) * Real.exp (-b) +
          CM * (b ^ M * Real.exp (-b))) := by rw [hτ]; ring
    _ ≤ A * X * (2 * κ + 4 * C) * ((M + 1).factorial + CM * M.factorial) := by
        gcongr
    _ = A * (2 * κ + 4 * C) * ((M + 1).factorial + CM * M.factorial) * X := by ring

end B0198.Moment.Arith
