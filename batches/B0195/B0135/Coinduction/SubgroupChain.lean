module

public import B0135.Coinduction.Restriction
public import B0135.Entropy.HammingBalls

@[expose] public section

namespace B0135

open MulAction Filter Topology

variable {G : Type*} [Group G] (H : Subgroup G) {A : Type*}

variable {c : ℕ → Subgroup G}

theorem topEntropy_subgroupOf_le [Finite A] (hc : IsResidualChain c) (X : Set (H → A)) :
    topEntropy X (fun j => (c j).subgroupOf H) ≤ topEntropyOn (Γ := H) (fun j => G ⧸ c j) X := by
  apply topEntropyOn_le_topEntropyOn
  intro W δ hδ
  refine ⟨W, δ, hδ, Eventually.of_forall fun j => ?_⟩
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal) ≤
    logCard (topMicrostatesOn (Γ := H) (G ⧸ c j) X W δ).ncard / (Nat.card (G ⧸ c j) : EReal)
  have hpow := pow_ncard_topMicrostatesOn_le H (c j) X W δ
  set N0 := (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard
  set NV := (topMicrostatesOn (Γ := H) (G ⧸ c j) X W δ).ncard
  set m := Fintype.card (orbitRel.Quotient H (G ⧸ c j))
  set n := Nat.card (H ⧸ (c j).subgroupOf H)
  have hn : 0 < n := Nat.card_pos
  have hm : 0 < m := Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hV : Nat.card (G ⧸ c j) = m * n := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  rcases Nat.eq_zero_or_pos N0 with h0 | h0
  · rw [h0, logCard_zero_div n hn.ne']
    exact bot_le
  · have hNV : 0 < NV := lt_of_lt_of_le (pow_pos h0 m) hpow
    rw [logCard_div_eq h0.ne', logCard_div_eq hNV.ne', EReal.coe_le_coe_iff, hV]
    have hlog : (m : ℝ) * Real.log N0 ≤ Real.log NV := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast pow_pos h0 m) (by exact_mod_cast hpow)
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast Nat.mul_pos hm hn)]
    push_cast
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith

open Classical in
theorem topEntropyOn_le_topEntropy_subgroupOf [Fintype A] [Nonempty A] (hc : IsResidualChain c)
    (X : Set (H → A)) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ≤ topEntropy X (fun j => (c j).subgroupOf H) := by
  apply topEntropyOn_le_topEntropyOn_of_add
  intro W δ hδ ε hε
  obtain ⟨κ, hκ0, hκδ, hκ2, hκε⟩ :=
    exists_small_parameter (Real.log (Fintype.card A)) δ ε hδ hε
  refine ⟨W, κ ^ 2, by positivity, Eventually.of_forall fun j => ?_⟩
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard /
      (Nat.card (G ⧸ c j) : EReal) ≤ (ε : EReal) +
    logCard (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal)
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hV : Nat.card (G ⧸ c j) = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
      Nat.card (H ⧸ (c j).subgroupOf H) := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hA : 0 < Fintype.card A := Fintype.card_pos
  set good := topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W κ with hgood_def
  set T := {Φ : orbitRel.Quotient H (G ⧸ c j) → H ⧸ (c j).subgroupOf H → A |
    ((∑ o, (forbiddenPoints X W (Φ o)).ncard : ℕ) : ℝ) ≤ κ ^ 2 * Nat.card (G ⧸ c j)}
    with hT_def
  have hT : ∀ Ψ ∈ T, ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) ≤
      κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := by
    intro Ψ hΨ
    simp only [hT_def, Set.mem_ofPred_eq] at hΨ
    rw [hV] at hΨ
    push_cast at hΨ
    have hbad : ∀ o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
        κ * Nat.card (H ⧸ (c j).subgroupOf H) ≤ ((forbiddenPoints X W (Ψ o)).ncard : ℝ) := by
      intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgood_def, topMicrostatesOn,
        Set.mem_ofPred_eq, not_le] at ho
      exact ho.le
    have hsum : ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
        (κ * Nat.card (H ⧸ (c j).subgroupOf H)) ≤
        κ ^ 2 * (Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
          Nat.card (H ⧸ (c j).subgroupOf H)) := by
      calc ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
            (κ * Nat.card (H ⧸ (c j).subgroupOf H))
          = ∑ _o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
              κ * (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ o ∈ Finset.univ.filter (fun o => Ψ o ∉ good),
              ((forbiddenPoints X W (Ψ o)).ncard : ℝ) := Finset.sum_le_sum hbad
        _ ≤ ∑ o, ((forbiddenPoints X W (Ψ o)).ncard : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ _ := hΨ
    have hκn : 0 < κ * (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) := by
      have : (0 : ℝ) < Nat.card (H ⧸ (c j).subgroupOf H) := by exact_mod_cast hn
      positivity
    have h2 : ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) *
        (κ * Nat.card (H ⧸ (c j).subgroupOf H)) ≤
        (κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j))) *
          (κ * Nat.card (H ⧸ (c j).subgroupOf H)) := by
      calc _ ≤ _ := hsum
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hκn
  have hbound := ncard_image_le_of_few_bad id good hκ0 hκ2 T hT
  simp only [Set.image_id, Set.image_id', Function.id_comp] at hbound
  have hNVT : (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard = T.ncard :=
    ncard_topMicrostatesOn_eq H (c j) X W (κ ^ 2)
  rw [← hNVT, Nat.card_fun] at hbound
  have hgood : good.ncard ≤ (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard :=
    Set.ncard_le_ncard (topMicrostatesOn_mono X W hκδ) (Set.toFinite _)
  rw [hV]
  generalize (topMicrostatesOn (Γ := H) (G ⧸ c j) X W (κ ^ 2)).ncard = NV at hbound ⊢
  generalize (topMicrostatesOn (H ⧸ (c j).subgroupOf H) X W δ).ncard = N0 at hgood ⊢
  generalize good.ncard = g at hbound hgood
  rw [Nat.card_eq_fintype_card (α := A)] at hbound
  generalize Fintype.card (orbitRel.Quotient H (G ⧸ c j)) = m at hm hbound ⊢
  generalize Nat.card (H ⧸ (c j).subgroupOf H) = n at hn hbound ⊢
  rcases Nat.eq_zero_or_pos NV with h0 | h0
  · rw [h0, logCard_zero_div _ (Nat.mul_pos hm hn).ne']
    exact bot_le
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · rw [hg, Nat.cast_zero, zero_pow hm.ne', mul_zero, zero_mul] at hbound
      exact absurd hbound (not_le.2 (by exact_mod_cast h0))
    · exact hg
  have hN0 : 0 < N0 := lt_of_lt_of_le hg0 hgood
  rw [logCard_div_eq h0.ne', logCard_div_eq hN0.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hH : 0 ≤ Real.binEntropy κ := Real.binEntropy_nonneg hκ0.le (by linarith)
  have hpos1 : 0 < Real.exp (m * Real.binEntropy κ) := Real.exp_pos _
  have hpos2 : (0 : ℝ) < (g : ℝ) ^ m := by
    have : (0 : ℝ) < g := by exact_mod_cast hg0
    positivity
  have hCpos : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) := by
    have : 0 < Fintype.card A ^ n := pow_pos hA n
    exact_mod_cast this
  have hpos3 : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m) :=
    Real.rpow_pos_of_pos hCpos _
  have hlog : Real.log NV ≤ m * Real.binEntropy κ + m * Real.log N0 +
      κ * m * (n * Real.log (Fintype.card A)) := by
    calc Real.log NV
        ≤ Real.log (Real.exp (m * Real.binEntropy κ) * (g : ℝ) ^ m *
            ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m)) :=
          Real.log_le_log (by exact_mod_cast h0) hbound
      _ = m * Real.binEntropy κ + m * Real.log g +
            κ * m * (n * Real.log (Fintype.card A)) := by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
            Real.log_exp, Real.log_pow, Real.log_rpow hCpos, Nat.cast_pow, Real.log_pow]
      _ ≤ m * Real.binEntropy κ + m * Real.log N0 +
            κ * m * (n * Real.log (Fintype.card A)) := by
          have hl : Real.log g ≤ Real.log N0 :=
            Real.log_le_log (by exact_mod_cast hg0) (by exact_mod_cast hgood)
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have := mul_le_mul_of_nonneg_left hl hm0
          linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hm hn)]
  have key0 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hm1.le hH)
  have key2 : (m : ℝ) * n * (Real.binEntropy κ + κ * Real.log (Fintype.card A)) ≤
      m * n * ε := mul_le_mul_of_nonneg_left hκε (by positivity)
  have hdiv : Real.log N0 / n * (m * n) = m * Real.log N0 := by
    field_simp
  push_cast
  rw [add_mul, hdiv]
  nlinarith


theorem topEntropyOn_eq_topEntropy_subgroupOf [Fintype A] [Nonempty A] (hc : IsResidualChain c)
    (X : Set (H → A)) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) :=
  le_antisymm (topEntropyOn_le_topEntropy_subgroupOf H hc X) (topEntropy_subgroupOf_le H hc X)

end B0135
