module

public import B0167.Field.MarginalEntropy

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ} {k : Fin s → ℕ}

theorem isLaw_condLaw {Ω : Type} [Fintype Ω] [DecidableEq Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {E : Finset Ω} (hE : ∑ ω ∈ E, μ ω ≠ 0) : IsLaw (condLaw μ E) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold condLaw
    split_ifs
    · exact div_nonneg (hμ ω) (Finset.sum_nonneg fun ω _ => hμ ω)
    · exact le_rfl
  · unfold condLaw
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hE]

theorem condLaw_eq_zero_of_eq_zero {Ω : Type} [Fintype Ω] [DecidableEq Ω] {μ ν : Ω → ℝ}
    {E : Finset Ω} {ω : Ω} (h : μ ω = 0 → ν ω = 0) (hμ : condLaw μ E ω = 0)
    (hμE : ∑ ω ∈ E, μ ω ≠ 0) : condLaw ν E ω = 0 := by
  unfold condLaw at hμ ⊢
  split_ifs with hω
  · rw [ite_eq_left hω, div_eq_zero_iff] at hμ
    rcases hμ with h0 | h0
    · rw [h h0, zero_div]
    · exact absurd h0 hμE
  · rfl

section FieldLaws

variable {K : ℝ} (hK : 1 ≤ K) {A' : Fin n → Fin s → ℝ} (hA' : ∀ x a, 1 ≤ A' x a ∧ A' x a ≤ K)
  (hk : ∑ a, k a = n) {ν : (Fin n → Fin s) → ℝ} (hν : IsLaw ν)
  (hνμ : ∀ σ, fieldLaw k A' σ = 0 → ν σ = 0)

include hK hA' hk hν hνμ

omit hK hν hνμ in
theorem fieldLaw_facts :
    (∀ σ, 0 ≤ fieldLaw k A' σ) ∧ (∑ σ, fieldLaw k A' σ = 1) ∧
      ∀ σ, fieldLaw k A' σ ≠ 0 → σ ∈ colourings k := by
  have hA0 : ∀ x a, 0 < A' x a := fun x a => lt_of_lt_of_le one_pos (hA' x a).1
  refine ⟨fieldLaw_nonneg hA0, (isLaw_fieldLaw hA0 hk).2, fun σ h => ?_⟩
  by_contra hσ
  exact h (fieldLaw_eq_zero hσ)

omit hK in
theorem marginalEntropy_le_relEntropy (B : Finset (Fin n)) (c : Fin s) :
    marginalEntropy c ν (fieldLaw k A') B ≤ relEntropy ν (fieldLaw k A') := by
  obtain ⟨hμ0, hμ1, hμc⟩ := fieldLaw_facts hA' hk
  have h := relEntropy_sub_marginalEntropy hμ0 hν.1 hμc hνμ B c
  have hνc : ∀ σ, ν σ ≠ 0 → σ ∈ colourings k := fun σ h => hμc σ fun h' => h (hνμ σ h')
  have hnn : 0 ≤ ∑ τ, classMass B c ν τ *
      relEntropy (condLaw ν (fibre k B τ)) (condLaw (fieldLaw k A') (fibre k B τ)) := by
    refine Finset.sum_nonneg fun τ _ => ?_
    rcases (classMass_nonneg hν.1 (B := B) (c := c) τ).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    refine mul_nonneg hpos.le ?_
    by_cases hrec : ∃ σ₀, restrictCompl B c σ₀ = τ
    · obtain ⟨σ₀, rfl⟩ := hrec
      have hcν := classMass_restrictCompl_eq_sum_fibre hνc B c σ₀
      have hcμ := classMass_restrictCompl_eq_sum_fibre hμc B c σ₀
      have hEν : ∑ σ ∈ fibre k B (restrictCompl B c σ₀), ν σ ≠ 0 := by
        rw [← hcν]
        exact hpos.ne'
      have hEμ : ∑ σ ∈ fibre k B (restrictCompl B c σ₀), fieldLaw k A' σ ≠ 0 := by
        obtain ⟨σ, hσE, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEν
        have hμσ : fieldLaw k A' σ ≠ 0 := fun h => hσ (hνμ σ h)
        exact (lt_of_lt_of_le (lt_of_le_of_ne (hμ0 σ) (Ne.symm hμσ))
          (Finset.single_le_sum (fun σ' _ => hμ0 σ') hσE)).ne'
      exact relEntropy_nonneg (isLaw_condLaw hν.1 hEν) (isLaw_condLaw hμ0 hEμ)
        fun σ h0 => condLaw_eq_zero_of_eq_zero (hνμ σ) h0 hEμ
    · exact absurd (classMass_eq_zero_of_not_exists hrec) hpos.ne'
  linarith

theorem sum_erase_marginalEntropy_sub_le (B : Finset (Fin n)) (c : Fin s) :
    ∑ x ∈ B, (marginalEntropy c ν (fieldLaw k A') (B.erase x) -
        marginalEntropy c ν (fieldLaw k A') B) ≤
      min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) * relEntropy ν (fieldLaw k A') := by
  obtain ⟨hμ0, hμ1, hμc⟩ := fieldLaw_facts hA' hk
  have hνc : ∀ σ, ν σ ≠ 0 → σ ∈ colourings k := fun σ h => hμc σ fun h' => h (hνμ σ h')
  set C := min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) with hC
  have hC0 : 0 ≤ C := le_min (by positivity) (by positivity)
  rw [Finset.sum_congr rfl fun x hx => marginalEntropy_erase_sub_eq_sum hμ0 hν.1 hμc hνμ hx c,
    Finset.sum_comm]
  have hstep : ∀ τ, ∑ x ∈ B, classMass B c ν τ *
      relEntropy (siteMarginal (condLaw ν (fibre k B τ)) x)
        (siteMarginal (condLaw (fieldLaw k A') (fibre k B τ)) x) ≤
      classMass B c ν τ * (C * relEntropy (condLaw ν (fibre k B τ))
        (condLaw (fieldLaw k A') (fibre k B τ))) := by
    intro τ
    rw [← Finset.mul_sum]
    rcases (classMass_nonneg hν.1 (B := B) (c := c) τ).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    by_cases hrec : ∃ σ₀, restrictCompl B c σ₀ = τ
    · obtain ⟨σ₀, rfl⟩ := hrec
      have hcν := classMass_restrictCompl_eq_sum_fibre hνc B c σ₀
      have hEν : ∑ σ ∈ fibre k B (restrictCompl B c σ₀), ν σ ≠ 0 := by
        rw [← hcν]
        exact hpos.ne'
      have hne : (fibre k B (restrictCompl B c σ₀)).Nonempty :=
        Finset.nonempty_of_sum_ne_zero hEν
      have hE := site_entropy_colouring K hK n s k A' hA' Bᶜ (restrictCompl B c σ₀) hne
        (condLaw ν (fibre k B (restrictCompl B c σ₀))) (isLaw_condLaw hν.1 hEν)
        fun σ hσ => by
          unfold condLaw
          exact ite_eq_right hσ
      have hB : univ \ Bᶜ = B := by
        ext x
        simp
      rw [hB] at hE
      have hEμ : ∑ σ ∈ fibre k B (restrictCompl B c σ₀), fieldLaw k A' σ ≠ 0 := by
        obtain ⟨σ, hσE, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEν
        have hμσ : fieldLaw k A' σ ≠ 0 := fun h => hσ (hνμ σ h)
        exact (lt_of_lt_of_le (lt_of_le_of_ne (hμ0 σ) (Ne.symm hμσ))
          (Finset.single_le_sum (fun σ' _ => hμ0 σ') hσE)).ne'
      have h0 := relEntropy_nonneg (isLaw_condLaw hν.1 hEν) (isLaw_condLaw hμ0 hEμ)
        fun σ h0 => condLaw_eq_zero_of_eq_zero (hνμ σ) h0 hEμ
      exact hE.trans (mul_le_mul_of_nonneg_right (entropyConstant_le_min hK) h0)
    · exact absurd (classMass_eq_zero_of_not_exists hrec) hpos.ne'
  refine (Finset.sum_le_sum fun τ _ => hstep τ).trans ?_
  have e : ∑ τ, classMass B c ν τ * (C * relEntropy (condLaw ν (fibre k B τ))
      (condLaw (fieldLaw k A') (fibre k B τ))) =
      C * (relEntropy ν (fieldLaw k A') - marginalEntropy c ν (fieldLaw k A') B) := by
    rw [relEntropy_sub_marginalEntropy hμ0 hν.1 hμc hνμ B c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [e]
  have h0 := marginalEntropy_nonneg hμ0 hν.1 hνμ hν.2 hμ1 B c
  nlinarith

theorem avgSub_marginalEntropy_le_succ {m : ℕ} (hmn : m < n) (c : Fin s) :
    avgSub n m (marginalEntropy c ν (fieldLaw k A')) ≤
      avgSub n (m + 1) (marginalEntropy c ν (fieldLaw k A')) +
        min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) * relEntropy ν (fieldLaw k A') / ((m : ℝ) + 1) := by
  set C := min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) with hC
  rw [avgSub_eq_avgSub_succ hmn]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc avgSub n (m + 1) (fun B => ((m : ℝ) + 1)⁻¹ *
        ∑ x ∈ B, marginalEntropy c ν (fieldLaw k A') (B.erase x)) ≤
      avgSub n (m + 1) (fun B => marginalEntropy c ν (fieldLaw k A') B +
        C * relEntropy ν (fieldLaw k A') / ((m : ℝ) + 1)) := by
        refine avgSub_le fun B hB => ?_
        have hBc : B.card = m + 1 := (mem_powersetCard.1 hB).2
        have h := sum_erase_marginalEntropy_sub_le hK hA' hk hν hνμ B c
        rw [Finset.sum_sub_distrib, Finset.sum_const, hBc, nsmul_eq_mul] at h
        push_cast at h
        rw [← hC] at h
        rw [inv_mul_le_iff₀ hm1]
        have e : ((m : ℝ) + 1) * (marginalEntropy c ν (fieldLaw k A') B +
            C * relEntropy ν (fieldLaw k A') / ((m : ℝ) + 1)) =
            ((m : ℝ) + 1) * marginalEntropy c ν (fieldLaw k A') B +
              C * relEntropy ν (fieldLaw k A') := by
          have := hm1.ne'
          field_simp
        rw [e]
        linarith
    _ = avgSub n (m + 1) (marginalEntropy c ν (fieldLaw k A')) +
        C * relEntropy ν (fieldLaw k A') / ((m : ℝ) + 1) := by
      rw [avgSub_add, avgSub_const (by omega)]

theorem avgSub_marginalEntropy_le_Ico (c : Fin s) (d : ℕ) :
    ∀ m, m + d = n → avgSub n m (marginalEntropy c ν (fieldLaw k A')) ≤
      min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) * relEntropy ν (fieldLaw k A') *
        ∑ j ∈ Finset.Ico m n, 1 / ((j : ℝ) + 1) := by
  obtain ⟨hμ0, hμ1, hμc⟩ := fieldLaw_facts hA' hk
  induction d with
  | zero =>
    intro m hm
    simp only [add_zero] at hm
    rw [hm, avgSub_self, marginalEntropy_univ hν.2 hμ1 c, Finset.Ico_self,
      Finset.sum_empty, mul_zero]
  | succ d ih =>
    intro m hm
    have hmn : m < n := by omega
    have h1 := avgSub_marginalEntropy_le_succ hK hA' hk hν hνμ hmn c
    have h2 := ih (m + 1) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot hmn, mul_add]
    have e : min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) * relEntropy ν (fieldLaw k A') *
        (1 / ((m : ℝ) + 1)) = min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) *
          relEntropy ν (fieldLaw k A') / ((m : ℝ) + 1) := by ring
    rw [e]
    linarith

theorem avgSub_marginalEntropy_le_linear (hn : 1 ≤ n) (c : Fin s) {m : ℕ} (hm : m ≤ n) :
    avgSub n m (marginalEntropy c ν (fieldLaw k A')) ≤
      (2 * min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) + 2) * relEntropy ν (fieldLaw k A') *
        (((n : ℝ) - m) / n) := by
  obtain ⟨hμ0, hμ1, hμc⟩ := fieldLaw_facts hA' hk
  set C := min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) with hC
  set D := relEntropy ν (fieldLaw k A') with hD
  have hC0 : 0 ≤ C := le_min (by positivity) (by positivity)
  have hD0 : 0 ≤ D := le_trans (marginalEntropy_nonneg hμ0 hν.1 hνμ hν.2 hμ1 ∅ c)
    (marginalEntropy_le_relEntropy hA' hk hν hνμ ∅ c)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hq : 0 ≤ ((n : ℝ) - m) / n := div_nonneg (by linarith) hnR.le
  by_cases h2m : n ≤ 2 * m
  · have h := avgSub_marginalEntropy_le_Ico hK hA' hk hν hνμ c (n - m) m (by omega)
    rw [← hC, ← hD] at h
    have hsum : ∑ j ∈ Finset.Ico m n, 1 / ((j : ℝ) + 1) ≤ 2 * (((n : ℝ) - m) / n) := by
      have hb : ∀ j ∈ Finset.Ico m n, 1 / ((j : ℝ) + 1) ≤ 2 / n := fun j hj => by
        have hj : m ≤ j := (Finset.mem_Ico.1 hj).1
        have hjR : (m : ℝ) ≤ j := by exact_mod_cast hj
        have h2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast h2m
        rw [div_le_div_iff₀ (by positivity) hnR]
        linarith
      refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm]
      ring
    have h3 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC0 hD0)
    have h4 : 0 ≤ D * (((n : ℝ) - m) / n) := mul_nonneg hD0 hq
    nlinarith
  · have h := le_trans (avgSub_le (m := m) (G := fun _ => D) fun B _ =>
      marginalEntropy_le_relEntropy hA' hk hν hνμ B c) (le_of_eq (avgSub_const hm D))
    have h2 : 1 ≤ 2 * (((n : ℝ) - m) / n) := by
      rw [mul_div_assoc', le_div_iff₀ hnR]
      have : (2 * m : ℝ) < n := by exact_mod_cast (not_le.1 h2m)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hD0
    have h5 := mul_nonneg (mul_nonneg hC0 hD0) hq
    nlinarith

end FieldLaws

theorem sum_eq_sum_powersetCard (F : Finset (Fin n) → ℝ) :
    ∑ H, F H = ∑ m ∈ range (n + 1), ∑ H ∈ powersetCard m (univ : Finset (Fin n)), F H := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := Finset.card)
    fun H _ => by
      rw [mem_range]
      have := Finset.card_le_univ H
      simp only [Fintype.card_fin] at this
      omega]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext H
  simp [mem_powersetCard]

theorem retentionWeight_const (δ : ℝ) (H : Finset (Fin n)) :
    retentionWeight (fun _ => 1 - δ) H = (1 - δ) ^ H.card * δ ^ (n - H.card) := by
  unfold retentionWeight
  rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin, sub_sub_cancel]

theorem sum_retentionWeight_mul_card_compl (δ : ℝ) :
    ∑ H : Finset (Fin n), retentionWeight (fun _ => 1 - δ) H * ((n : ℝ) - H.card) = n * δ := by
  have e : ∀ H : Finset (Fin n),
      ((n : ℝ) - H.card) = ∑ x, if Disjoint H {x} then (1 : ℝ) else 0 := fun H => by
    rw [Finset.sum_boole]
    have hf : (univ.filter fun x => Disjoint H {x}) = Hᶜ := by
      ext x
      simp [Finset.disjoint_singleton_right]
    have hle : H.card ≤ n := by simpa using Finset.card_le_univ H
    rw [hf, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : Fin n, ∑ H : Finset (Fin n),
      retentionWeight (fun _ => 1 - δ) H * (if Disjoint H {x} then 1 else 0) = δ := fun x => by
    have := sum_retentionWeight_disjoint (fun _ => 1 - δ) {x}
    simp only [Finset.prod_singleton, sub_sub_cancel] at this
    refine Eq.trans (Finset.sum_congr rfl fun H _ => ?_) this
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem sum_retentionWeight_mul_le {G : Finset (Fin n) → ℝ} {θ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hn : 1 ≤ n) (hG : ∀ m ≤ n, avgSub n m G ≤ θ * (((n : ℝ) - m) / n)) :
    ∑ H, retentionWeight (fun _ => 1 - δ) H * G H ≤ θ * δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ H : Finset (Fin n), 0 ≤ retentionWeight (fun _ => 1 - δ) H := fun H => by
    rw [retentionWeight_const]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hδ0 _)
  have hm : ∀ m ∈ range (n + 1), ∑ H ∈ powersetCard m (univ : Finset (Fin n)),
      retentionWeight (fun _ => 1 - δ) H * G H ≤
      ∑ H ∈ powersetCard m (univ : Finset (Fin n)),
        retentionWeight (fun _ => 1 - δ) H * (θ * (((n : ℝ) - H.card) / n)) := by
    intro m hmr
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hmr)
    have hc : ∀ H ∈ powersetCard m (univ : Finset (Fin n)), H.card = m := fun H hH =>
      (mem_powersetCard.1 hH).2
    have e1 : ∑ H ∈ powersetCard m (univ : Finset (Fin n)),
        retentionWeight (fun _ => 1 - δ) H * G H =
        (1 - δ) ^ m * δ ^ (n - m) * ∑ H ∈ powersetCard m (univ : Finset (Fin n)), G H := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun H hH => by rw [retentionWeight_const, hc H hH]
    have e2 : ∑ H ∈ powersetCard m (univ : Finset (Fin n)),
        retentionWeight (fun _ => 1 - δ) H * (θ * (((n : ℝ) - H.card) / n)) =
        (1 - δ) ^ m * δ ^ (n - m) * ((n.choose m : ℝ) * (θ * (((n : ℝ) - m) / n))) := by
      rw [Finset.sum_congr rfl fun H hH => by rw [retentionWeight_const, hc H hH],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (by linarith) _)
      (pow_nonneg hδ0 _))
    have hC : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
    have h1 := hG m hmn
    unfold avgSub at h1
    rw [div_le_iff₀ hC] at h1
    linarith
  rw [sum_eq_sum_powersetCard]
  refine (Finset.sum_le_sum hm).trans (le_of_eq ?_)
  rw [← sum_eq_sum_powersetCard (fun H => retentionWeight (fun _ => 1 - δ) H *
    (θ * (((n : ℝ) - H.card) / n)))]
  have e : ∀ H : Finset (Fin n), retentionWeight (fun _ => 1 - δ) H *
      (θ * (((n : ℝ) - H.card) / n)) =
      θ / n * (retentionWeight (fun _ => 1 - δ) H * ((n : ℝ) - H.card)) := fun H => by ring
  rw [Finset.sum_congr rfl fun H _ => e H, ← Finset.mul_sum,
    sum_retentionWeight_mul_card_compl]
  have := hnR.ne'
  field_simp

end

end B0167
