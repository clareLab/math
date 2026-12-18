module

public import B0016.ED.Circuit
public import B0016.ED.Hash
public import B0016.SD.Formula

@[expose] public section

namespace B0016

open B0016.Statements Finset

theorem hashBits_eq_toep (ℓ L : ℕ) : hashBits ℓ L = toep ℓ L := rfl

noncomputable def unifKY (ℓ L : ℕ) : (Fin (keyLen ℓ L) → Bool) × (Fin ℓ → Bool) → ℝ :=
  prodDistr (uniform (Fin (keyLen ℓ L) → Bool)) (uniform (Fin ℓ → Bool))

noncomputable def edCond (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ u : Word) :
    (Fin (edHid k c C₀ C₁).length → Bool) → ℝ :=
  fun x => prob A (fixS σ (edInner k c C₀ C₁)) (u ++ List.ofFn x) /
    prob A (fixS σ (copiesS k c C₀)) u

section Mass

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def condOn (q : α → ℝ) (S : Finset α) (m : ℝ) : α → ℝ :=
  fun a => if a ∈ S then q a / m else 0

theorem sum_compl_eq {q : α → ℝ} (hq : IsDistr q) {S : Finset α} {m : ℝ}
    (hS : ∑ a ∈ S, q a = m) : ∑ a ∈ Sᶜ, q a = 1 - m := by
  have h := sum_add_sum_compl S q
  rw [hq.2, hS] at h
  linarith

theorem isDistr_condOn {q : α → ℝ} (hq : IsDistr q) {S : Finset α} {m : ℝ}
    (hS : ∑ a ∈ S, q a = m) (hm : 0 < m) : IsDistr (condOn q S m) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold condOn
    split_ifs
    · exact div_nonneg (hq.1 a) hm.le
    · exact le_refl 0
  · unfold condOn
    rw [sum_ite_mem, univ_inter, ← sum_div, hS, div_self hm.ne']

theorem tvd_condOn {q : α → ℝ} (hq : IsDistr q) {S : Finset α} {m : ℝ}
    (hS : ∑ a ∈ S, q a = m) (hm : 0 < m) : tvd q (condOn q S m) = 1 - m := by
  have hc := sum_compl_eq hq hS
  have hm1 : m ≤ 1 := by
    have : 0 ≤ ∑ a ∈ Sᶜ, q a := sum_nonneg fun a _ => hq.1 a
    linarith
  have h1 : ∀ a ∈ S, |q a - condOn q S m a| = q a / m - q a := by
    intro a ha
    simp only [condOn, ha, ↓reduceIte]
    rw [abs_sub_comm, abs_of_nonneg]
    rw [sub_nonneg, le_div_iff₀ hm]
    exact mul_le_of_le_one_right (hq.1 a) hm1
  have h2 : ∀ a ∈ Sᶜ, |q a - condOn q S m a| = q a := by
    intro a ha
    have ha' := mem_compl.1 ha
    simp only [condOn, ha', ↓reduceIte, sub_zero]
    exact abs_of_nonneg (hq.1 a)
  unfold tvd
  rw [← sum_add_sum_compl S, sum_congr rfl h1, sum_congr rfl h2, sum_sub_distrib, ← sum_div, hS,
    div_self hm.ne', hc]
  ring

theorem cp_condOn_le {q : α → ℝ} (hq : IsDistr q) {S : Finset α} {m : ℝ}
    (hS : ∑ a ∈ S, q a = m) (hm : 0 < m) {b : ℝ} (hb : ∀ a ∈ S, q a ≤ b) :
    cp (condOn q S m) ≤ b / m := by
  have e : ∀ a, condOn q S m a ^ 2 = if a ∈ S then q a ^ 2 / m ^ 2 else 0 := by
    intro a
    unfold condOn
    split_ifs <;> ring
  unfold cp
  simp_rw [e]
  rw [sum_ite_mem, univ_inter, ← sum_div, div_le_div_iff₀ (by positivity) hm]
  have h : ∑ a ∈ S, q a ^ 2 ≤ ∑ a ∈ S, b * q a := sum_le_sum fun a ha => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb a ha) (hq.1 a)
  rw [← mul_sum, hS] at h
  calc (∑ a ∈ S, q a ^ 2) * m ≤ b * m * m := mul_le_mul_of_nonneg_right h hm.le
    _ = b * m ^ 2 := by ring

end Mass

theorem tvd_hashDistr_le_tvd {α κ γ : Type} [Fintype α] [Fintype κ] [Fintype γ] [Nonempty κ]
    [DecidableEq γ] (H : κ → α → γ) (p p' : α → ℝ) :
    tvd (hashDistr H p) (hashDistr H p') ≤ tvd p p' := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ z : κ × γ, |hashDistr H p z - hashDistr H p' z| ≤
      (∑ x, if H z.1 x = z.2 then |p x - p' x| else 0) / Fintype.card κ := by
    intro z
    simp only [hashDistr]
    rw [← sub_div, abs_div, abs_of_pos hK, ← sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ hK.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    split_ifs <;> simp
  have h2 : ∑ z : κ × γ, (∑ x, if H z.1 x = z.2 then |p x - p' x| else 0) / Fintype.card κ =
      ∑ x, |p x - p' x| := by
    rw [← sum_div, Fintype.sum_prod_type]
    have e : ∀ k : κ, ∑ y : γ, ∑ x, (if H k x = y then |p x - p' x| else 0) =
        ∑ x, |p x - p' x| := by
      intro k
      rw [sum_comm]
      simp
    rw [sum_congr rfl fun k _ => e k, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  unfold tvd
  have h3 := sum_le_sum fun z (_ : z ∈ (univ : Finset (κ × γ))) => h1 z
  rw [h2] at h3
  linarith

theorem tvd_toep_le_of_mass {ℓ L : ℕ} {q : (Fin L → Bool) → ℝ} (hq : IsDistr q)
    (S : Finset (Fin L → Bool)) {ε b : ℝ} (hε : ∑ a ∈ Sᶜ, q a ≤ ε) (hε1 : ε < 1)
    (hb : ∀ a ∈ S, q a ≤ b) :
    tvd (hashDistr (toep ℓ L) q) (unifKY ℓ L) ≤ ε + √(2 ^ ℓ * b / (1 - ε)) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ a ∈ S, q a = m := ⟨_, rfl⟩
  have hc := sum_compl_eq hq hm
  have hm0 : 0 < m := by linarith
  have hl := isDistr_condOn hq hm hm0
  have h1 := tvd_hashDistr_le_tvd (toep ℓ L) q (condOn q S m)
  rw [tvd_condOn hq hm hm0] at h1
  have h2 : tvd (hashDistr (toep ℓ L) (condOn q S m)) (unifKY ℓ L) ≤
      √(2 ^ ℓ * cp (condOn q S m)) / 2 := tvd_toep_le hl
  have h3 := cp_condOn_le hq hm hm0 hb
  have hcp : 0 ≤ cp (condOn q S m) := sum_nonneg fun a _ => sq_nonneg _
  have hb0 : 0 ≤ b := by
    have h := mul_nonneg (hcp.trans h3) hm0.le
    rwa [div_mul_cancel₀ b hm0.ne'] at h
  have hb1 : b / m ≤ b / (1 - ε) :=
    div_le_div_of_nonneg_left hb0 (by linarith) (by linarith)
  have h4 : √(2 ^ ℓ * cp (condOn q S m)) ≤ √(2 ^ ℓ * b / (1 - ε)) := by
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans hb1) (by positivity)
  have h5 := tvd_triangle (hashDistr (toep ℓ L) q) (hashDistr (toep ℓ L) (condOn q S m))
    (unifKY ℓ L)
  linarith

theorem tvd_toep_ge_of_mass {ℓ L Δ : ℕ} (hΔ : Δ ≤ ℓ) {q : (Fin L → Bool) → ℝ} (hq : IsDistr q)
    (S : Finset (Fin L → Bool)) {ε : ℝ} (hε : ∑ a ∈ Sᶜ, q a ≤ ε) (hc : S.card ≤ 2 ^ (ℓ - Δ)) :
    1 - 1 / 2 ^ Δ - ε ≤ tvd (hashDistr (toep ℓ L) q) (unifKY ℓ L) := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ a ∈ S, q a = m := ⟨_, rfl⟩
  have hcm := sum_compl_eq hq hm
  have h0 := tvd_nonneg (hashDistr (toep ℓ L) q) (unifKY ℓ L)
  have hp : (0 : ℝ) < 1 / 2 ^ Δ := by positivity
  have hm' : 0 ≤ m := hm ▸ sum_nonneg fun a _ => hq.1 a
  rcases hm'.lt_or_eq with hm0 | hm0
  · have hl := isDistr_condOn hq hm hm0
    have h1 := tvd_hashDistr_le_tvd (toep ℓ L) (condOn q S m) q
    rw [tvd_comm (condOn q S m) q, tvd_condOn hq hm hm0] at h1
    have h2 : 1 - 1 / 2 ^ Δ ≤ tvd (hashDistr (toep ℓ L) (condOn q S m)) (unifKY ℓ L) :=
      tvd_toep_ge hΔ hl S (fun a ha => by simp [condOn, ha]) hc
    have h5 := tvd_triangle (hashDistr (toep ℓ L) (condOn q S m)) (hashDistr (toep ℓ L) q)
      (unifKY ℓ L)
    linarith
  · linarith

theorem prob_mul_edCond (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word)
    (hu : u.length = c * C₀.out.length) (x : Fin (edHid k c C₀ C₁).length → Bool) :
    prob A (fixS σ (copiesS k c C₀)) u * edCond A k c C₀ C₁ σ u x =
      prob A (fixS σ (edInner k c C₀ C₁)) (u ++ List.ofFn x) := by
  by_cases hP : prob A (fixS σ (copiesS k c C₀)) u = 0
  · have e := prob_marg_right A (fixS σ (edInner k c C₀ C₁)).instrs (edVis k c C₀ C₁)
      (edHid k c C₀ C₁) u (by rw [edVis_length, hu])
    have e₁ : prob A ⟨(fixS σ (edInner k c C₀ C₁)).instrs, edVis k c C₀ C₁⟩ u =
        prob A (fixS σ (copiesS k c C₀)) u :=
      prob_fixS_edOut A k c C₀ C₁ σ hσ h₀ h₁ o₁ u
    have e₂ : (⟨(fixS σ (edInner k c C₀ C₁)).instrs, edVis k c C₀ C₁ ++ edHid k c C₀ C₁⟩ :
        Sampler) = fixS σ (edInner k c C₀ C₁) := rfl
    rw [e₁, hP, e₂] at e
    have hzr := (sum_eq_zero_iff_of_nonneg fun x _ => prob_nonneg A _ _).1 e.symm x (mem_univ x)
    rw [hzr, hP, zero_mul]
  · unfold edCond
    exact mul_div_cancel₀ _ hP

theorem tvS_edSD_eq (A : Approximator) (k c ℓ : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₀ : OutBound C₀)
    (o₁ : OutBound C₁) :
    tvS A σ (edSD k c ℓ C₀ C₁) =
      ∑ u ∈ words (c * C₀.out.length), prob A (fixS σ (copiesS k c C₀)) u *
        tvd (hashDistr (toep ℓ (edHid k c C₀ C₁).length) (edCond A k c C₀ C₁ σ u))
          (unifKY ℓ (edHid k c C₀ C₁).length) := by
  have hK : (Fintype.card (Fin (keyLen ℓ (edHid k c C₀ C₁).length) → Bool) : ℝ) =
      2 ^ keyLen ℓ (edHid k c C₀ C₁).length := by
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have hY : (Fintype.card (Fin ℓ → Bool) : ℝ) = 2 ^ ℓ := by
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have key : ∀ u ∈ words (c * C₀.out.length),
      (∑ κ ∈ words (keyLen ℓ (edHid k c C₀ C₁).length), ∑ y ∈ words ℓ,
        |prob A (fixS σ (edSD k c ℓ C₀ C₁).1) (u ++ κ ++ y) -
          prob A (fixS σ (edSD k c ℓ C₀ C₁).2) (u ++ κ ++ y)|) / 2 =
      prob A (fixS σ (copiesS k c C₀)) u *
        tvd (hashDistr (toep ℓ (edHid k c C₀ C₁).length) (edCond A k c C₀ C₁ σ u))
          (unifKY ℓ (edHid k c C₀ C₁).length) := by
    intro u hu
    rw [mem_words] at hu
    unfold tvd
    rw [Fintype.sum_prod_type, sum_words, mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun κ _ => ?_
    rw [sum_words, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hH : prob A (fixS σ (copiesS k c C₀)) u *
        hashDistr (toep ℓ (edHid k c C₀ C₁).length) (edCond A k c C₀ C₁ σ u) (κ, y) =
        (∑ x : Fin (edHid k c C₀ C₁).length → Bool,
          if toep ℓ (edHid k c C₀ C₁).length κ x = y then
            prob A (fixS σ (edInner k c C₀ C₁)) (u ++ List.ofFn x) else 0) /
          2 ^ keyLen ℓ (edHid k c C₀ C₁).length := by
      simp only [hashDistr]
      rw [hK, mul_div_assoc', mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [mul_ite, mul_zero, prob_mul_edCond A k c C₀ C₁ σ hσ h₀ h₁ o₁ u hu x]
    have hU : prob A (fixS σ (copiesS k c C₀)) u * unifKY ℓ (edHid k c C₀ C₁).length (κ, y) =
        prob A (fixS σ (copiesS k c C₀)) u /
          2 ^ (keyLen ℓ (edHid k c C₀ C₁).length + ℓ) := by
      simp only [unifKY, prodDistr, uniform, hK, hY]
      rw [pow_add, one_div_mul_one_div, mul_one_div]
    rw [prob_fixS_edSD_fst A k c ℓ C₀ C₁ σ hσ h₀ h₁ o₀ o₁ u hu κ y,
      prob_fixS_edSD_snd A k c ℓ C₀ C₁ σ hσ h₀ h₁ o₀ o₁ u hu κ y,
      prob_fixS_edOut A k c C₀ C₁ σ hσ h₀ h₁ o₁ u, hashBits_eq_toep, ← hH, ← hU, ← mul_sub,
      abs_mul, abs_of_nonneg (prob_nonneg A _ u)]
  unfold tvS
  rw [tv_eq_of_length A _ _
      (by rw [fixS_out, fixS_out, edSD_fst_out_length, edSD_snd_out_length]),
    fixS_out, edSD_fst_out_length, sum_words_add, sum_words_add, sum_div]
  exact sum_congr rfl key

end B0016
