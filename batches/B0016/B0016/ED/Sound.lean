module

public import B0016.ED.Run
public import B0016.ED.Cond
public import B0016.ED.Flatten
public import B0016.Main.Value

@[expose] public section

namespace B0016

open B0016.Statements Finset

theorem joinW_injective {r n : ℕ} :
    Function.Injective (joinW : (Fin r → Fin n → Bool) → Word) := by
  induction r with
  | zero =>
    intro y y' _
    funext i
    exact i.elim0
  | succ r ih =>
    intro y y' h
    rw [joinW_succ, joinW_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [joinW_length, joinW_length])
    have e1 := ih h1
    have e2 := List.ofFn_injective h2
    funext i
    induction i using Fin.lastCases with
    | last => exact e2
    | cast j => exact congrFun e1 j

theorem sum_ite_split {s T : Finset Word} (hT : T ⊆ s) (f g : Word → ℝ) :
    ∑ u ∈ s, (if u ∈ T then f u else g u) =
      ∑ u ∈ T, f u + ∑ u ∈ s, (if u ∈ T then 0 else g u) := by
  have h1 : ∀ u, (if u ∈ T then f u else g u) =
      (if u ∈ T then f u else 0) + (if u ∈ T then 0 else g u) := by
    intro u
    split_ifs <;> ring
  rw [sum_congr rfl fun u _ => h1 u, sum_add_distrib, sum_ite_mem, inter_eq_right.2 hT]

theorem sum_off_eq {s T : Finset Word} (hT : T ⊆ s) (f : Word → ℝ) :
    ∑ u ∈ s, (if u ∈ T then 0 else f u) = ∑ u ∈ s, f u - ∑ u ∈ T, f u := by
  have h := sum_ite_split hT f f
  simp only [ite_self] at h
  rw [h]
  ring

noncomputable def typW (A : Approximator) (σ : Word) (C : Sampler) (c : ℕ) (Δ : ℝ) :
    Finset Word :=
  (typical (piDistr fun _ : Fin c => outDistr A (fixS σ C)) (c * sEnt A (fixS σ C)) Δ).image joinW

theorem length_of_mem_typW {A : Approximator} {σ : Word} {C : Sampler} {c : ℕ} {Δ : ℝ}
    {u : Word} (h : u ∈ typW A σ C c Δ) : u.length = c * C.out.length := by
  obtain ⟨y, -, rfl⟩ := mem_image.1 h
  exact joinW_length y

theorem typW_subset (A : Approximator) (σ : Word) (C : Sampler) (c : ℕ) (Δ : ℝ) :
    typW A σ C c Δ ⊆ words (c * C.out.length) :=
  fun _ hu => (mem_words _ _).2 (length_of_mem_typW hu)

theorem prob_joinW (A : Approximator) (k c : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (hC : CoinPrefixed k C) (oC : OutBound C) (y : Fin c → Fin (fixS σ C).out.length → Bool) :
    prob A (fixS σ (copiesS k c C)) (joinW y) = piDistr (fun _ : Fin c => outDistr A (fixS σ C))
        y :=
  prob_fixS_copiesS_piDistr A k c σ C hσ hC oC y

theorem bounds_of_mem_typW (A : Approximator) (k c : ℕ) (σ : Word) (hσ : σ.length = k)
    (C : Sampler) (hC : CoinPrefixed k C) (oC : OutBound C) {Δ : ℝ} {u : Word}
    (h : u ∈ typW A σ C c Δ) :
    (2 : ℝ) ^ (-(c * sEnt A (fixS σ C) + Δ)) ≤ prob A (fixS σ (copiesS k c C)) u ∧
      prob A (fixS σ (copiesS k c C)) u ≤ (2 : ℝ) ^ (-(c * sEnt A (fixS σ C) - Δ)) := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 h
  rw [prob_joinW A k c σ hσ C hC oC y]
  exact bounds_of_mem_typical hy

theorem card_typW_le (A : Approximator) (σ : Word) (C : Sampler) (c : ℕ) (Δ : ℝ) :
    ((typW A σ C c Δ).card : ℝ) ≤ (2 : ℝ) ^ (c * sEnt A (fixS σ C) + Δ) := by
  have h1 : (typW A σ C c Δ).card ≤
      (typical (piDistr fun _ : Fin c => outDistr A (fixS σ C)) (c * sEnt A (fixS σ C)) Δ).card :=
    card_image_le
  have h2 := card_typical_le (IsDistr.piDistr fun _ : Fin c => outDistr_isDistr A (fixS σ C))
    (c * sEnt A (fixS σ C)) Δ
  calc ((typW A σ C c Δ).card : ℝ) ≤
        ((typical (piDistr fun _ : Fin c => outDistr A (fixS σ C)) (c * sEnt A (fixS σ C)) Δ).card :
          ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

theorem mass_typW (A : Approximator) (k c : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (hC : CoinPrefixed k C) (oC : OutBound C) {Δ : ℝ} (hΔ : 0 < Δ) :
    1 - c * ((C.out.length : ℝ) ^ 2 + 16) / Δ ^ 2 ≤
      ∑ u ∈ typW A σ C c Δ, prob A (fixS σ (copiesS k c C)) u := by
  unfold typW
  rw [sum_image fun y _ y' _ h => joinW_injective h,
    sum_congr rfl fun y _ => prob_joinW A k c σ hσ C hC oC y]
  exact sum_typical_iid_bits_ge (outDistr_isDistr A (fixS σ C)) c hΔ

theorem sum_prob_fixS_copiesS (A : Approximator) (k c : ℕ) (σ : Word) (C : Sampler) :
    ∑ u ∈ words (c * C.out.length), prob A (fixS σ (copiesS k c C)) u = 1 := by
  have h := sum_prob A (fixS σ (copiesS k c C))
  rwa [fixS_out, copiesS_out_length] at h

theorem mass_typW_le_one (A : Approximator) (k c : ℕ) (σ : Word) (C : Sampler) (Δ : ℝ) :
    ∑ u ∈ typW A σ C c Δ, prob A (fixS σ (copiesS k c C)) u ≤ 1 := by
  rw [← sum_prob_fixS_copiesS A k c σ C]
  exact sum_le_sum_of_subset_of_nonneg (typW_subset A σ C c Δ) fun u _ _ => prob_nonneg A _ u

theorem prob_tap_cases (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (u r : Word) (hr : r.length = (coinBits k C).length) :
    prob A (fixS σ (tapS k C)) (u ++ r) = 0 ∨
      prob A (fixS σ (tapS k C)) (u ++ r) = 1 / 2 ^ (coinBits k C).length := by
  rw [prob_fixS_tapS_runW A k σ hσ C u r hr]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem prob_tap_le (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (u r : Word) (hr : r.length = (coinBits k C).length) :
    prob A (fixS σ (tapS k C)) (u ++ r) ≤ 1 / 2 ^ (coinBits k C).length := by
  rcases prob_tap_cases A k σ hσ C u r hr with h | h
  · rw [h]
    positivity
  · rw [h]

theorem sum_prob_tap (A : Approximator) (k : ℕ) (σ : Word) (C : Sampler) (u : Word)
    (hu : u.length = C.out.length) :
    ∑ r ∈ words (coinBits k C).length, prob A (fixS σ (tapS k C)) (u ++ r) =
      prob A (fixS σ C) u := by
  rw [sum_words]
  exact (prob_marg_right A (fixS σ C).instrs C.out (coinBits k C) u hu).symm

theorem card_tap (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (u : Word) (hu : u.length = C.out.length) :
    (((words (coinBits k C).length).filter
        (fun r => prob A (fixS σ (tapS k C)) (u ++ r) ≠ 0)).card : ℝ) =
      2 ^ (coinBits k C).length * prob A (fixS σ C) u := by
  rw [← sum_prob_tap A k σ C u hu, mul_sum, card_filter]
  push_cast
  refine sum_congr rfl fun r hr => ?_
  rcases prob_tap_cases A k σ hσ C u r ((mem_words _ _).1 hr) with h | h
  · rw [h]
    simp
  · rw [h, mul_one_div_cancel (by positivity)]
    simp

theorem sum_edHid (k c : ℕ) (C₀ C₁ : Sampler) (F : Word → ℝ) :
    ∑ x : Fin (edHid k c C₀ C₁).length → Bool, F (List.ofFn x) =
      ∑ a ∈ words (c * C₁.out.length),
        ∑ r ∈ words (coinBits k (copiesS k c C₀)).length, F (a ++ r) := by
  rw [← sum_words (edHid k c C₀ C₁).length F, edHid_length, coinBits_copiesS_length,
    sum_words_add]

theorem isDistr_edCond (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word)
    (hu : u.length = c * C₀.out.length) (hp : 0 < prob A (fixS σ (copiesS k c C₀)) u) :
    IsDistr (edCond A k c C₀ C₁ σ u) := by
  refine ⟨fun x => div_nonneg (prob_nonneg _ _ _) hp.le, ?_⟩
  have e := prob_marg_right A (fixS σ (edInner k c C₀ C₁)).instrs (edVis k c C₀ C₁)
    (edHid k c C₀ C₁) u (by rw [edVis_length, hu])
  have e₁ : prob A ⟨(fixS σ (edInner k c C₀ C₁)).instrs, edVis k c C₀ C₁⟩ u =
      prob A (fixS σ (copiesS k c C₀)) u :=
    prob_fixS_edOut A k c C₀ C₁ σ hσ h₀ h₁ o₁ u
  have e₂ : (⟨(fixS σ (edInner k c C₀ C₁)).instrs, edVis k c C₀ C₁ ++ edHid k c C₀ C₁⟩ :
      Sampler) = fixS σ (edInner k c C₀ C₁) := rfl
  rw [e₁, e₂] at e
  simp only [edCond]
  rw [← sum_div, ← e]
  exact div_self hp.ne'

theorem edCond_term (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁)
    (u a r : Word) (hu : u.length = c * C₀.out.length) (ha : a.length = c * C₁.out.length) :
    prob A (fixS σ (edInner k c C₀ C₁)) (u ++ (a ++ r)) /
        prob A (fixS σ (copiesS k c C₀)) u =
      prob A (fixS σ (copiesS k c C₁)) a * prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) /
        prob A (fixS σ (copiesS k c C₀)) u := by
  rw [prob_fixS_edInner A k c C₀ C₁ σ hσ h₀ h₁ o₁ u a r hu ha]

theorem sum_compl_supp (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word)
    (hu : u.length = c * C₀.out.length) (hp : 0 < prob A (fixS σ (copiesS k c C₀)) u)
    (TV : Finset Word) (hT : TV ⊆ words (c * C₁.out.length)) :
    ∑ x ∈ (univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
        (List.ofFn x).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (List.ofFn x).drop (c * C₁.out.length)) ≠ 0)ᶜ,
        edCond A k c C₀ C₁ σ u x =
      1 - ∑ a ∈ TV, prob A (fixS σ (copiesS k c C₁)) a := by
  have hu' : u.length = (copiesS k c C₀).out.length := by rw [copiesS_out_length, hu]
  rw [compl_filter, sum_filter]
  refine (sum_edHid k c C₀ C₁ (fun w =>
    if ¬(w.take (c * C₁.out.length) ∈ TV ∧
      prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ w.drop (c * C₁.out.length)) ≠ 0) then
      prob A (fixS σ (edInner k c C₀ C₁)) (u ++ w) / prob A (fixS σ (copiesS k c C₀)) u
    else 0)).trans ?_
  have key : ∀ a ∈ words (c * C₁.out.length),
      ∑ r ∈ words (coinBits k (copiesS k c C₀)).length,
        (if ¬((a ++ r).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (a ++ r).drop (c * C₁.out.length)) ≠ 0) then
          prob A (fixS σ (edInner k c C₀ C₁)) (u ++ (a ++ r)) /
            prob A (fixS σ (copiesS k c C₀)) u
        else 0) = if a ∈ TV then 0 else prob A (fixS σ (copiesS k c C₁)) a := by
    intro a ha
    have ha' := (mem_words _ _).1 ha
    have hr : ∀ r ∈ words (coinBits k (copiesS k c C₀)).length,
        (if ¬((a ++ r).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (a ++ r).drop (c * C₁.out.length)) ≠ 0) then
          prob A (fixS σ (edInner k c C₀ C₁)) (u ++ (a ++ r)) /
            prob A (fixS σ (copiesS k c C₀)) u
        else 0) =
          if a ∈ TV then 0 else
            prob A (fixS σ (copiesS k c C₁)) a *
              prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) /
                prob A (fixS σ (copiesS k c C₀)) u := by
      intro r _
      rw [List.take_left' ha', List.drop_left' ha',
        edCond_term A k c C₀ C₁ σ hσ h₀ h₁ o₁ u a r hu ha']
      by_cases hT : a ∈ TV
      · by_cases hzr : prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) = 0
        · simp [hT, hzr]
        · simp [hT, hzr]
      · simp [hT]
    rw [sum_congr rfl hr]
    by_cases hT : a ∈ TV
    · simp [hT]
    · simp only [hT, ↓reduceIte]
      rw [← sum_div, ← mul_sum, sum_prob_tap A k σ _ u hu', mul_div_assoc, div_self hp.ne',
        mul_one]
  refine (sum_congr rfl key).trans ?_
  rw [sum_off_eq hT, sum_prob_fixS_copiesS]

theorem card_supp (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (u : Word) (hu : u.length = c * C₀.out.length)
    (TV : Finset Word) (hT : TV ⊆ words (c * C₁.out.length)) :
    ((univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
        (List.ofFn x).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (List.ofFn x).drop (c * C₁.out.length)) ≠ 0).card : ℝ) =
      TV.card * (2 ^ (coinBits k (copiesS k c C₀)).length *
        prob A (fixS σ (copiesS k c C₀)) u) := by
  have hu' : u.length = (copiesS k c C₀).out.length := by rw [copiesS_out_length, hu]
  rw [card_filter]
  push_cast
  refine (sum_edHid k c C₀ C₁ (fun w =>
    if w.take (c * C₁.out.length) ∈ TV ∧
      prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ w.drop (c * C₁.out.length)) ≠ 0 then
      (1 : ℝ) else 0)).trans ?_
  have hF := card_tap A k σ hσ (copiesS k c C₀) u hu'
  rw [card_filter] at hF
  push_cast at hF
  have key : ∀ a ∈ words (c * C₁.out.length),
      ∑ r ∈ words (coinBits k (copiesS k c C₀)).length,
        (if (a ++ r).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (a ++ r).drop (c * C₁.out.length)) ≠ 0 then (1 : ℝ) else 0) =
        if a ∈ TV then 2 ^ (coinBits k (copiesS k c C₀)).length *
          prob A (fixS σ (copiesS k c C₀)) u else 0 := by
    intro a ha
    have ha' := (mem_words _ _).1 ha
    simp only [List.take_left' ha', List.drop_left' ha']
    by_cases hT : a ∈ TV
    · simpa [hT] using hF
    · simp [hT]
  refine (sum_congr rfl key).trans ?_
  rw [sum_ite_mem, inter_eq_right.2 hT, sum_const, nsmul_eq_mul]

theorem tvd_ge_of_supp (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word)
    (hu : u.length = c * C₀.out.length) (hp : 0 < prob A (fixS σ (copiesS k c C₀)) u)
    (TV : Finset Word) (hT : TV ⊆ words (c * C₁.out.length)) {D : ℕ} {ε : ℝ}
    (hε : 1 - ε ≤ ∑ a ∈ TV, prob A (fixS σ (copiesS k c C₁)) a) (hε1 : ε < 1)
    (hc : (TV.card : ℝ) * (2 ^ (coinBits k (copiesS k c C₀)).length *
        prob A (fixS σ (copiesS k c C₀)) u) ≤
      (2 : ℝ) ^ (((coinBits k (copiesS k c C₀)).length : ℝ) - D)) :
    1 - 1 / 2 ^ D - ε ≤
      tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
          (edCond A k c C₀ C₁ σ u))
        (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) := by
  have hq := isDistr_edCond A k c C₀ C₁ σ hσ h₀ h₁ o₁ u hu hp
  have hm := sum_compl_supp A k c C₀ C₁ σ hσ h₀ h₁ o₁ u hu hp TV hT
  have hcard := card_supp A k c C₀ C₁ σ hσ u hu TV hT
  have hF := card_tap A k σ hσ (copiesS k c C₀) u (by rw [copiesS_out_length, hu])
  have hTV : TV.Nonempty := by
    rcases TV.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hε
      linarith
    · exact h
  have hF1 : 1 ≤ ((words (coinBits k (copiesS k c C₀)).length).filter
      (fun r => prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) ≠ 0)).card := by
    have h0 : (0 : ℝ) < ((words (coinBits k (copiesS k c C₀)).length).filter
        (fun r => prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) ≠ 0)).card := by
      rw [hF]
      exact mul_pos (by positivity) hp
    exact Nat.succ_le_of_lt (by exact_mod_cast h0)
  have hS1 : (1 : ℝ) ≤ ((univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
      (List.ofFn x).take (c * C₁.out.length) ∈ TV ∧
        prob A (fixS σ (tapS k (copiesS k c C₀)))
          (u ++ (List.ofFn x).drop (c * C₁.out.length)) ≠ 0).card : ℝ) := by
    rw [hcard, ← hF]
    have h1 : (1 : ℝ) ≤ TV.card := by exact_mod_cast Nat.succ_le_of_lt hTV.card_pos
    have h2 : (1 : ℝ) ≤ (((words (coinBits k (copiesS k c C₀)).length).filter
        (fun r => prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) ≠ 0)).card : ℝ) := by
      exact_mod_cast hF1
    nlinarith
  have hD : D ≤ (coinBits k (copiesS k c C₀)).length := by
    by_contra hlt
    have hneg : ((coinBits k (copiesS k c C₀)).length : ℝ) - D < 0 := by
      have : ((coinBits k (copiesS k c C₀)).length : ℝ) < D := by exact_mod_cast not_le.1 hlt
      linarith
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
    rw [hcard] at hS1
    linarith
  have hcn : (univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
      (List.ofFn x).take (c * C₁.out.length) ∈ TV ∧
        prob A (fixS σ (tapS k (copiesS k c C₀)))
          (u ++ (List.ofFn x).drop (c * C₁.out.length)) ≠ 0).card ≤
      2 ^ ((coinBits k (copiesS k c C₀)).length - D) := by
    have h := hc
    rw [← hcard, show ((coinBits k (copiesS k c C₀)).length : ℝ) - D =
      (((coinBits k (copiesS k c C₀)).length - D : ℕ) : ℝ) by rw [Nat.cast_sub hD],
      Real.rpow_natCast] at h
    exact_mod_cast h
  exact tvd_toep_ge_of_mass hD hq _ (hm.trans_le (by linarith)) hcn

theorem tvd_le_of_supp (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word)
    (hu : u.length = c * C₀.out.length) (hp : 0 < prob A (fixS σ (copiesS k c C₀)) u)
    (TV : Finset Word) (hT : TV ⊆ words (c * C₁.out.length)) {ε b : ℝ}
    (hε : 1 - ε ≤ ∑ a ∈ TV, prob A (fixS σ (copiesS k c C₁)) a) (hε1 : ε < 1)
    (hb : ∀ a ∈ TV, prob A (fixS σ (copiesS k c C₁)) a /
      (2 ^ (coinBits k (copiesS k c C₀)).length * prob A (fixS σ (copiesS k c C₀)) u) ≤ b) :
    tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
          (edCond A k c C₀ C₁ σ u))
        (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) ≤
      ε + √(2 ^ (coinBits k (copiesS k c C₀)).length * b / (1 - ε)) / 2 := by
  have hq := isDistr_edCond A k c C₀ C₁ σ hσ h₀ h₁ o₁ u hu hp
  have hm := sum_compl_supp A k c C₀ C₁ σ hσ h₀ h₁ o₁ u hu hp TV hT
  have hsub : (univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
      (List.ofFn x).take (c * C₁.out.length) ∈ TV)ᶜ ⊆
      (univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
        (List.ofFn x).take (c * C₁.out.length) ∈ TV ∧
          prob A (fixS σ (tapS k (copiesS k c C₀)))
            (u ++ (List.ofFn x).drop (c * C₁.out.length)) ≠ 0)ᶜ := by
    rw [compl_subset_compl]
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ x, hx.2.1⟩
  have hoff := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hq.1 x
  rw [hm] at hoff
  refine tvd_toep_le_of_mass hq (univ.filter fun x : Fin (edHid k c C₀ C₁).length → Bool =>
    (List.ofFn x).take (c * C₁.out.length) ∈ TV) (by linarith) hε1 fun x hx => ?_
  rw [mem_filter] at hx
  have hlen : (List.ofFn x).length =
      c * C₁.out.length + (coinBits k (copiesS k c C₀)).length := by
    rw [List.length_ofFn, edHid_length, coinBits_copiesS_length]
  have ha : ((List.ofFn x).take (c * C₁.out.length)).length = c * C₁.out.length := by
    rw [List.length_take]
    omega
  have hr : ((List.ofFn x).drop (c * C₁.out.length)).length =
      (coinBits k (copiesS k c C₀)).length := by
    rw [List.length_drop]
    omega
  have e : edCond A k c C₀ C₁ σ u x =
      prob A (fixS σ (copiesS k c C₁)) ((List.ofFn x).take (c * C₁.out.length)) *
        prob A (fixS σ (tapS k (copiesS k c C₀)))
          (u ++ (List.ofFn x).drop (c * C₁.out.length)) /
        prob A (fixS σ (copiesS k c C₀)) u := by
    simp only [edCond]
    conv_lhs => rw [← List.take_append_drop (c * C₁.out.length) (List.ofFn x)]
    exact edCond_term A k c C₀ C₁ σ hσ h₀ h₁ o₁ u _ _ hu ha
  rw [e]
  refine le_trans ?_ (hb _ hx.2)
  have ht := (le_div_iff₀ (by positivity)).1 (prob_tap_le A k σ hσ (copiesS k c C₀) u _ hr)
  have hv := prob_nonneg A (fixS σ (copiesS k c C₁)) ((List.ofFn x).take (c * C₁.out.length))
  rw [div_le_div_iff₀ hp (mul_pos (by positivity) hp)]
  calc _ = prob A (fixS σ (copiesS k c C₁)) ((List.ofFn x).take (c * C₁.out.length)) *
        prob A (fixS σ (copiesS k c C₀)) u *
        (prob A (fixS σ (tapS k (copiesS k c C₀)))
          (u ++ (List.ofFn x).drop (c * C₁.out.length)) *
          2 ^ (coinBits k (copiesS k c C₀)).length) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hv hp.le) ht

theorem edSD_sound (A : Approximator) (k c e : ℕ) (σ : Word) (hσ : σ.length = k)
    (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₀ : OutBound C₀)
    (o₁ : OutBound C₁) (hc : c = 8 * e) (hW : 400 * (C₀.out.length ^ 2 + 16) ≤ e)
    (hV : 400 * (C₁.out.length ^ 2 + 16) ≤ e) :
    (1 ≤ sEnt A (fixS σ C₀) - sEnt A (fixS σ C₁) →
        9 / 10 ≤ tvS A σ (edSD k c (coinBits k (copiesS k c C₀)).length C₀ C₁)) ∧
      (sEnt A (fixS σ C₀) - sEnt A (fixS σ C₁) ≤ -1 →
        tvS A σ (edSD k c (coinBits k (copiesS k c C₀)).length C₀ C₁) ≤ 1 / 10) := by
  have he : 6400 ≤ e := le_trans (Nat.mul_le_mul_left 400 (Nat.le_add_left 16 _)) hW
  have heR : (6400 : ℝ) ≤ e := by exact_mod_cast he
  have hcR : (c : ℝ) = 8 * e := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hΔ : (0 : ℝ) < e := by linarith
  have hε : ∀ n : ℕ, 400 * (n ^ 2 + 16) ≤ e →
      (c : ℝ) * ((n : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 ≤ 1 / 50 := by
    intro n hn
    have h : (400 : ℝ) * ((n : ℝ) ^ 2 + 16) ≤ e := by exact_mod_cast hn
    rw [hcR, div_le_iff₀ (by positivity)]
    nlinarith
  have hεW := hε _ hW
  have hεV := hε _ hV
  have hεV0 : 0 ≤ (c : ℝ) * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 := by positivity
  have hmW := mass_typW A k c σ hσ C₀ h₀ o₀ hΔ
  have hmV := mass_typW A k c σ hσ C₁ h₁ o₁ hΔ
  have hTW := typW_subset A σ C₀ c e
  have hTV := typW_subset A σ C₁ c e
  have hW1 := mass_typW_le_one A k c σ C₀ e
  have hcard := card_typW_le A σ C₁ c e
  have hpos : ∀ u ∈ typW A σ C₀ c e, 0 < prob A (fixS σ (copiesS k c C₀)) u := fun u hu =>
    lt_of_lt_of_le (by positivity) (bounds_of_mem_typW A k c σ hσ C₀ h₀ o₀ hu).1
  rw [tvS_edSD_eq A k c _ C₀ C₁ σ hσ h₀ h₁ o₀ o₁]
  constructor
  · intro hg
    have hg' : (c : ℝ) ≤ c * sEnt A (fixS σ C₀) - c * sEnt A (fixS σ C₁) := by
      have := mul_le_mul_of_nonneg_left hg hc0
      rwa [mul_sub, mul_one] at this
    have key : ∀ u ∈ typW A σ C₀ c e,
        1 - 1 / 2 ^ (6 * e) - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 ≤
          tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
              (edCond A k c C₀ C₁ σ u))
            (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) := by
      intro u hu
      have hb := bounds_of_mem_typW A k c σ hσ C₀ h₀ o₀ hu
      refine tvd_ge_of_supp A k c C₀ C₁ σ hσ h₀ h₁ o₁ u (length_of_mem_typW hu) (hpos u hu)
        _ hTV (by linarith) (by linarith) ?_
      calc ((typW A σ C₁ c e).card : ℝ) * (2 ^ (coinBits k (copiesS k c C₀)).length *
            prob A (fixS σ (copiesS k c C₀)) u)
          ≤ (2 : ℝ) ^ (c * sEnt A (fixS σ C₁) + e) *
            ((2 : ℝ) ^ ((coinBits k (copiesS k c C₀)).length : ℝ) *
              (2 : ℝ) ^ (-(c * sEnt A (fixS σ C₀) - e))) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hb.2 (by positivity))
              (mul_nonneg (by positivity) (prob_nonneg _ _ _)) (by positivity)
        _ = (2 : ℝ) ^ ((c * sEnt A (fixS σ C₁) + e) +
              (((coinBits k (copiesS k c C₀)).length : ℝ) + -(c * sEnt A (fixS σ C₀) - e))) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ ≤ (2 : ℝ) ^ (((coinBits k (copiesS k c C₀)).length : ℝ) - ((6 * e : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            linarith
    have hx : 1 / (2 : ℝ) ^ (6 * e) ≤ 1 / 64 := by
      apply one_div_le_one_div_of_le (by norm_num)
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (6 * e) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (9 : ℝ) / 10 ≤ (1 - 1 / 64 - 1 / 50) * (49 / 50) := by norm_num
      _ ≤ (1 - 1 / (2 : ℝ) ^ (6 * e) - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2) *
            ∑ u ∈ typW A σ C₀ c e, prob A (fixS σ (copiesS k c C₀)) u :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      _ = ∑ u ∈ typW A σ C₀ c e, prob A (fixS σ (copiesS k c C₀)) u *
            (1 - 1 / (2 : ℝ) ^ (6 * e) - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2) := by
          rw [mul_sum]
          exact sum_congr rfl fun u _ => mul_comm _ _
      _ ≤ ∑ u ∈ typW A σ C₀ c e, prob A (fixS σ (copiesS k c C₀)) u *
            tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
                (edCond A k c C₀ C₁ σ u))
              (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (key u hu) (prob_nonneg _ _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hTW fun u _ _ =>
          mul_nonneg (prob_nonneg _ _ _) (tvd_nonneg _ _)
  · intro hg
    have hg' : (c : ℝ) ≤ c * sEnt A (fixS σ C₁) - c * sEnt A (fixS σ C₀) := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ sEnt A (fixS σ C₁) - sEnt A (fixS σ C₀) by
        linarith) hc0
      rwa [mul_sub, mul_one] at this
    have h2 : (5000 : ℝ) ≤ 2 ^ (6 * (e : ℝ)) := by
      rw [show 6 * (e : ℝ) = ((6 * e : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc (5000 : ℝ) ≤ 2 ^ 13 := by norm_num
        _ ≤ 2 ^ (6 * e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsmall : (2 : ℝ) ^ (-(6 * (e : ℝ))) ≤ 1 / 5000 := by
      rw [Real.rpow_neg (by norm_num), ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hsq : √((2 : ℝ) ^ (-(6 * (e : ℝ))) /
        (1 - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2)) ≤ 1 / 50 := by
      have h3 : (2 : ℝ) ^ (-(6 * (e : ℝ))) /
          (1 - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2) ≤ 1 / 2500 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc √((2 : ℝ) ^ (-(6 * (e : ℝ))) /
            (1 - c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2)) ≤ √(1 / 2500) :=
            Real.sqrt_le_sqrt h3
        _ = 1 / 50 := by
            rw [show (1 / 2500 : ℝ) = (1 / 50) ^ 2 by norm_num]
            exact Real.sqrt_sq (by norm_num)
    have key : ∀ u ∈ typW A σ C₀ c e,
        tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
            (edCond A k c C₀ C₁ σ u))
          (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) ≤
        c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 + 1 / 100 := by
      intro u hu
      have hb := bounds_of_mem_typW A k c σ hσ C₀ h₀ o₀ hu
      have hp := hpos u hu
      have h := tvd_le_of_supp A k c C₀ C₁ σ hσ h₀ h₁ o₁ u (length_of_mem_typW hu) hp _ hTV
        (ε := c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2)
        (b := (2 : ℝ) ^ (-(6 * (e : ℝ))) / 2 ^ (coinBits k (copiesS k c C₀)).length)
        (by linarith) (by linarith) ?_
      · rw [mul_div_cancel₀ _ (by positivity)] at h
        linarith
      intro a ha
      have hv := (bounds_of_mem_typW A k c σ hσ C₁ h₁ o₁ ha).2
      have hexp : (2 : ℝ) ^ (-(c * sEnt A (fixS σ C₁) - e)) ≤
          (2 : ℝ) ^ (-(6 * (e : ℝ))) * (2 : ℝ) ^ (-(c * sEnt A (fixS σ C₀) + e)) := by
        rw [← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [div_le_div_iff₀ (mul_pos (by positivity) hp) (by positivity)]
      calc prob A (fixS σ (copiesS k c C₁)) a * 2 ^ (coinBits k (copiesS k c C₀)).length
          ≤ (2 : ℝ) ^ (-(c * sEnt A (fixS σ C₁) - e)) *
            2 ^ (coinBits k (copiesS k c C₀)).length :=
            mul_le_mul_of_nonneg_right hv (by positivity)
        _ ≤ (2 : ℝ) ^ (-(6 * (e : ℝ))) * (2 : ℝ) ^ (-(c * sEnt A (fixS σ C₀) + e)) *
            2 ^ (coinBits k (copiesS k c C₀)).length :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ (2 : ℝ) ^ (-(6 * (e : ℝ))) * prob A (fixS σ (copiesS k c C₀)) u *
            2 ^ (coinBits k (copiesS k c C₀)).length :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.1 (by positivity))
              (by positivity)
        _ = _ := by ring
    have rest : ∀ u ∈ words (c * C₀.out.length), prob A (fixS σ (copiesS k c C₀)) u *
        tvd (hashDistr (toep (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length)
            (edCond A k c C₀ C₁ σ u))
          (unifKY (coinBits k (copiesS k c C₀)).length (edHid k c C₀ C₁).length) ≤
        prob A (fixS σ (copiesS k c C₀)) u := by
      intro u hu
      rcases (prob_nonneg A (fixS σ (copiesS k c C₀)) u).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · have hl := isDistr_edCond A k c C₀ C₁ σ hσ h₀ h₁ o₁ u ((mem_words _ _).1 hu) h
        have h1 := tvd_le_one (hashDistr_isDistr (toep (coinBits k (copiesS k c C₀)).length
          (edHid k c C₀ C₁).length) hl) (IsDistr.prodDistr isDistr_uniform isDistr_uniform)
        exact mul_le_of_le_one_right h.le h1
    have hm := mul_le_mul_of_nonneg_left hW1
      (by linarith : (0 : ℝ) ≤ c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 + 1 / 100)
    calc _ ≤ ∑ u ∈ words (c * C₀.out.length), (if u ∈ typW A σ C₀ c e then
            prob A (fixS σ (copiesS k c C₀)) u *
              (c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 + 1 / 100)
          else prob A (fixS σ (copiesS k c C₀)) u) := by
          refine sum_le_sum fun u hu => ?_
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (key u h) (prob_nonneg _ _ _)
          · exact rest u hu
      _ = ∑ u ∈ typW A σ C₀ c e, prob A (fixS σ (copiesS k c C₀)) u *
            (c * ((C₁.out.length : ℝ) ^ 2 + 16) / (e : ℝ) ^ 2 + 1 / 100) +
          ∑ u ∈ words (c * C₀.out.length), (if u ∈ typW A σ C₀ c e then 0
            else prob A (fixS σ (copiesS k c C₀)) u) := sum_ite_split hTW _ _
      _ ≤ 1 / 10 := by
          rw [sum_off_eq hTW, sum_prob_fixS_copiesS, ← sum_mul]
          rw [mul_comm] at hm
          linarith

theorem edSound (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (h : LeafReg k P) : EdSound A k σ P := by
  obtain ⟨h₀, h₁, o₀, o₁⟩ := h
  obtain ⟨M, hM⟩ : ∃ M, M = P.1.out.length + P.2.out.length + (coinBits k P.1).length +
      (coinBits k P.2).length := ⟨_, rfl⟩
  have hb : ∀ n, n ≤ M → 400 * (n ^ 2 + 16) ≤ 2 ^ 13 * (M + 1) ^ 6 := by
    intro n hn
    have h1 : n ^ 2 ≤ (M + 1) ^ 6 :=
      calc n ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ (M + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hs := edSD_sound A k (flatCopies M) (2 ^ 13 * (M + 1) ^ 6) σ hσ P.1 P.2 h₀ h₁ o₀ o₁
    (by unfold flatCopies; ring) (hb _ (by omega)) (hb _ (by omega))
  subst hM
  exact hs

end B0016
