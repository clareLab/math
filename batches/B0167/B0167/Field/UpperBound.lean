module

public import B0167.Field.Induction

@[expose] public section

namespace B0167

open Finset Real B0118

noncomputable section

variable {n s : ℕ}

theorem fieldLogSobolevBound_one : FieldLogSobolevBound 1 (10 ^ 21) := by
  intro n s k hs hk1 hk w hw hc A hA f
  have hA1 : A = fun _ _ => 1 :=
    funext fun x => funext fun a => le_antisymm (hA x a).2 (hA x a).1
  subst hA1
  exact ent_le_profile_mul_dirichletForm hs hk1 hk hw hc f

theorem rpow_one_div_pow {K : ℝ} (hK0 : 0 < K) {J : ℕ} (hJ : J ≠ 0) :
    (K ^ ((1 : ℝ) / J)) ^ J = K := by
  have hJR : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
  rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le, one_div_mul_cancel hJR, Real.rpow_one]

theorem fieldLogSobolevBound_pow {K : ℝ} (hK : 1 < K) {J : ℕ} (hJ : 256 * K ^ 6 * log K ≤ J) :
    ∀ m, m ≤ J → FieldLogSobolevBound ((K ^ ((1 : ℝ) / J)) ^ m) (10 ^ 21 * 511200 ^ m) := by
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < log K := Real.log_pos hK
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  have hJ0 : J ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hJpos
    exact lt_irrefl _ hJpos
  have hc1 : 1 ≤ K ^ ((1 : ℝ) / J) := Real.one_le_rpow hK.le (by positivity)
  have hcJ := rpow_one_div_pow hK0 hJ0
  have hcδ : 1 - 1 / K ^ ((1 : ℝ) / J) ≤ 1 / (256 * K ^ 6) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le one_pos hc1)
    have h2 : log (K ^ ((1 : ℝ) / J)) = log K / J := by
      rw [Real.log_rpow hK0]
      ring
    have h3 : log K / J ≤ 1 / (256 * K ^ 6) := by
      rw [div_le_div_iff₀ hJpos (by positivity), one_mul]
      linarith
    rw [one_div (K ^ ((1 : ℝ) / J))]
    linarith
  intro m
  induction m with
  | zero =>
    intro _
    rw [pow_zero, pow_zero, mul_one]
    exact fieldLogSobolevBound_one
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have hL : 1 ≤ (K ^ ((1 : ℝ) / J)) ^ m := one_le_pow₀ hc1
    have hcLK : K ^ ((1 : ℝ) / J) * (K ^ ((1 : ℝ) / J)) ^ m ≤ K := by
      rw [← pow_succ']
      calc (K ^ ((1 : ℝ) / J)) ^ (m + 1) ≤ (K ^ ((1 : ℝ) / J)) ^ J :=
            pow_le_pow_right₀ hc1 hm
        _ = K := hcJ
    have hstep := fieldLogSobolevBound_step hK.le hc1 hL hcLK hcδ (by positivity) h
    have e1 : K ^ ((1 : ℝ) / J) * (K ^ ((1 : ℝ) / J)) ^ m = (K ^ ((1 : ℝ) / J)) ^ (m + 1) := by
      ring
    have e2 : (511200 : ℝ) * (10 ^ 21 * 511200 ^ m) = 10 ^ 21 * 511200 ^ (m + 1) := by ring
    rw [e1, e2] at hstep
    exact hstep

theorem exists_ent_fieldLaw_pos_of_field {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) :
    ∃ f : (Fin n → Fin s) → ℝ, 0 < ent (fieldLaw k A) (fun σ => f σ ^ 2) := by
  obtain ⟨σ₀, hσ₀⟩ := colourings_nonempty hk
  have hex : ∀ a : Fin s, ∃ x, σ₀ x = a := fun a => by
    have h := (mem_filter.1 hσ₀).2 a
    have h' : 0 < (univ.filter fun x => σ₀ x = a).card := by
      rw [h]
      exact hk1 a
    obtain ⟨x, hx⟩ := Finset.card_pos.1 h'
    exact ⟨x, (mem_filter.1 hx).2⟩
  obtain ⟨x, hx⟩ := hex ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := hex ⟨1, by omega⟩
  have hne : σ₀ ∘ Equiv.swap x y ≠ σ₀ := fun h => by
    have h' := congrFun h x
    simp [Equiv.swap_apply_left, hx, hy] at h'
  have hmem : σ₀ ∘ Equiv.swap x y ∈ colourings k := comp_mem_colourings hσ₀ _
  have hpos : ∀ σ ∈ colourings k, 0 < fieldLaw k A σ := fun σ hσ => by
    unfold fieldLaw
    rw [ite_eq_left hσ]
    exact div_pos (Finset.prod_pos fun x _ => hA x (σ x))
      (Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA x (ρ x)) ⟨σ, hσ⟩)
  have hμ := isLaw_fieldLaw (k := k) hA hk
  have hlt : fieldLaw k A σ₀ < 1 := by
    have h2 : fieldLaw k A σ₀ + fieldLaw k A (σ₀ ∘ Equiv.swap x y) ≤ 1 := by
      rw [← hμ.2, ← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_univ_sum_of_nonneg fun σ => hμ.1 σ
    linarith [hpos _ hmem]
  have hp0 := hpos σ₀ hσ₀
  refine ⟨fun σ => if σ = σ₀ then 1 else 0, ?_⟩
  unfold ent
  beta_reduce
  have e1 : ∀ σ, fieldLaw k A σ * ((if σ = σ₀ then (1 : ℝ) else 0) ^ 2 *
      log ((if σ = σ₀ then (1 : ℝ) else 0) ^ 2)) = 0 := fun σ => by
    split_ifs <;> simp
  have e2 : ∑ σ, fieldLaw k A σ * (if σ = σ₀ then (1 : ℝ) else 0) ^ 2 = fieldLaw k A σ₀ := by
    have e3 : ∀ σ, fieldLaw k A σ * (if σ = σ₀ then (1 : ℝ) else 0) ^ 2 =
        if σ = σ₀ then fieldLaw k A σ else 0 := fun σ => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun σ _ => e3 σ, Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_const_zero, e2, zero_sub, neg_pos]
  exact mul_neg_of_pos_of_neg hp0 (Real.log_neg hp0 hlt)

theorem one_le_mul_logSobolevConstant {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
    {E : (Ω → ℝ) → ℝ} {C : ℝ} (hC : 0 < C) (hex : ∃ f : Ω → ℝ, 0 < ent p (fun ω => f ω ^ 2))
    (hb : ∀ f : Ω → ℝ, ent p (fun ω => f ω ^ 2) ≤ C * E f) : 1 ≤ C * logSobolevConstant p E := by
  obtain ⟨f₀, hf₀⟩ := hex
  unfold logSobolevConstant
  have hle : C⁻¹ ≤ sInf ((fun f => E f / ent p (fun ω => f ω ^ 2)) ''
      {f | 0 < ent p (fun ω => f ω ^ 2)}) := by
    refine le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
    rintro b ⟨f, hf, rfl⟩
    have hf' : 0 < ent p (fun ω => f ω ^ 2) := hf
    show _ ≤ E f / ent p (fun ω => f ω ^ 2)
    rw [le_div_iff₀ hf']
    calc C⁻¹ * ent p (fun ω => f ω ^ 2) ≤ C⁻¹ * (C * E f) :=
          mul_le_mul_of_nonneg_left (hb f) (inv_nonneg.2 hC.le)
      _ = E f := inv_mul_cancel_left₀ hC.ne' _
  calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hC.le

theorem bounded_field_truncated_profile : Statements.BoundedFieldTruncatedProfile := by
  intro K hK n s k hs hk1 hk w hw hc A hA
  refine ⟨truncatedProfile_mul_exchangeConstant_le hK hA hs hk1 hk hw hc, ?_⟩
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hn := two_le_of_sum hs hk1 hk
  obtain ⟨a₀, -, -⟩ := exists_minCount hs k
  have hk₀n : minCount k ≤ n := (minCount_le k a₀).trans
    (hk ▸ Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_univ a₀))
  have hR0 : 0 ≤ truncatedProfile w (minCount k) := truncatedProfile_nonneg hw hc hk₀n hn
  have hbound : ∀ f, ent (fieldLaw k A) (fun σ => f σ ^ 2) ≤
      10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ * truncatedProfile w (minCount k) *
        fieldDirichletForm k A w f := by
    intro f
    rcases hK.eq_or_lt with h1 | h1
    · have hJ : ⌈256 * K ^ 6 * log K⌉₊ = 0 := by
        rw [← h1]
        simp
      rw [hJ, pow_zero, mul_one]
      exact fieldLogSobolevBound_one n s k hs hk1 hk w hw hc A
        (fun x a => ⟨(hA x a).1, h1 ▸ (hA x a).2⟩) f
    · have hK0 : 0 < K := by linarith
      have hJ := Nat.le_ceil (256 * K ^ 6 * log K)
      have hJ0 : ⌈256 * K ^ 6 * log K⌉₊ ≠ 0 := by
        intro h
        rw [h, Nat.cast_zero] at hJ
        have : 0 < 256 * K ^ 6 * log K := by
          have := Real.log_pos h1
          positivity
        linarith
      refine fieldLogSobolevBound_pow h1 hJ _ le_rfl n s k hs hk1 hk w hw hc A
        (fun x a => ⟨(hA x a).1, ?_⟩) f
      rw [rpow_one_div_pow hK0 hJ0]
      exact (hA x a).2
  obtain ⟨f₀, hf₀⟩ := exists_ent_fieldLaw_pos_of_field hA0 hs hk1 hk
  have hC0 : 0 ≤ 10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ *
      truncatedProfile w (minCount k) := mul_nonneg (by positivity) hR0
  have hCpos : 0 < 10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ *
      truncatedProfile w (minCount k) := by
    rcases hC0.eq_or_lt with h0 | h0
    · have h := hbound f₀
      rw [← h0, zero_mul] at h
      linarith
    · exact h0
  exact one_le_mul_logSobolevConstant hCpos ⟨f₀, hf₀⟩ hbound

end

end B0167
