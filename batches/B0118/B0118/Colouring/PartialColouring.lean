module

public import B0118.Colouring.Walk

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem mem_fractionalSet {x : E → ℝ} {e : E} : e ∈ fractionalSet x ↔ |x e| < 1 := by
  simp [fractionalSet]

omit [DecidableEq E] in
theorem sum_sq_add_smul {x y : E → ℝ} (hxy : ∑ e, y e * x e = 0) (hy : ∑ e, y e ^ 2 = 1)
    (t : ℝ) : ∑ e, (x + t • y) e ^ 2 = ∑ e, x e ^ 2 + t ^ 2 := by
  have h : ∀ e, (x + t • y) e ^ 2 = x e ^ 2 + 2 * t * (y e * x e) + t ^ 2 * y e ^ 2 := by
    intro e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hxy, hy]
  ring

omit [DecidableEq E] in
theorem sum_sq_le_card {x : E → ℝ} (hx : ∀ e, |x e| ≤ 1) :
    ∑ e, x e ^ 2 ≤ Fintype.card E := by
  calc ∑ e, x e ^ 2 ≤ ∑ _e : E, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => (sq_le_one_iff_abs_le_one _).2 (hx e)
    _ = Fintype.card E := by simp

theorem lt_add_ceil_mul (m S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 < τ) :
    m < S + ((Nat.ceil (m / τ) + 1 : ℕ) : ℝ) * τ := by
  have hc := Nat.le_ceil (m / τ)
  rw [div_le_iff₀ hτ] at hc
  have e : ((Nat.ceil (m / τ) + 1 : ℕ) : ℝ) * τ = (Nat.ceil (m / τ) : ℝ) * τ + τ := by
    push_cast
    ring
  rw [e]
  linarith

theorem exists_walk_step (hn : 0 < n) {η κ V₀ : ℝ} (hη : 0 < η) {a : E → Fin n → ℝ}
    (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v) {x : E → ℝ} (hx : ∀ e, |x e| ≤ 1)
    (hB : BarrierBound η (frameOperator a x) (V₀ + κ * ∑ e, x e ^ 2))
    (hB' : BarrierBound η (frameOperator a (-x)) (V₀ + κ * ∑ e, x e ^ 2))
    (hH : 12 ≤ (fractionalSet x).card)
    (hκ : 64 * η ^ 2 * Real.sqrt n ≤ κ * ((fractionalSet x).card : ℝ) ^ 2) :
    ∃ x' : E → ℝ, (∀ e, |x' e| ≤ 1) ∧
      BarrierBound η (frameOperator a x') (V₀ + κ * ∑ e, x' e ^ 2) ∧
      BarrierBound η (frameOperator a (-x')) (V₀ + κ * ∑ e, x' e ^ 2) ∧
      fractionalSet x' ⊆ fractionalSet x ∧
      ((fractionalSet x').card < (fractionalSet x).card ∨
        ∑ e, x e ^ 2 + (1 / (2 * η)) ^ 2 ≤ ∑ e, x' e ^ 2) := by
  set H := fractionalSet x with hHdef
  obtain ⟨b, z, hz, hz2, hb, hstep⟩ := barrierBound_step hn hη hframe hB
  obtain ⟨c, w, hw, hw2, hc, hstep'⟩ := barrierBound_step hn hη hframe hB'
  obtain ⟨y, hy1, hyH, hyx, hys, hys', hQ⟩ :=
    exists_direction hn H hH x b c z w hz hw hz2 hw2 hb hc
  have hyabs : ∀ e, |y e| ≤ 1 := by
    intro e
    rw [← sq_le_one_iff_abs_le_one]
    calc y e ^ 2 ≤ ∑ e', y e' ^ 2 :=
          Finset.single_le_sum (f := fun e' => y e' ^ 2) (fun e' _ => sq_nonneg _) (mem_univ e)
      _ = 1 := hy1
  have hxlt : ∀ e ∈ H, |x e| < 1 := fun e he => mem_fractionalSet.1 he
  set S := H.filter fun e => y e ≠ 0 with hSdef
  have hy0 : ∀ e ∉ S, y e = 0 := by
    intro e he
    by_cases heH : e ∈ H
    · by_contra hne
      exact he (mem_filter.2 ⟨heH, hne⟩)
    · exact hyH e heH
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    have h0 : ∀ e, y e = 0 := fun e => hy0 e (by rw [hS]; exact Finset.notMem_empty e)
    simp [h0] at hy1
  set s : E → ℝ := fun e => (if 0 < y e then 1 - x e else -1 - x e) / y e with hsdef
  have hsy : ∀ e ∈ S, s e * y e = if 0 < y e then 1 - x e else -1 - x e := by
    intro e he
    exact div_mul_cancel₀ _ (mem_filter.1 he).2
  have hspos : ∀ e ∈ S, 0 < s e := by
    intro e he
    obtain ⟨heH, hne⟩ := mem_filter.1 he
    have hx1 := abs_lt.1 (hxlt e heH)
    simp only [hsdef]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : y e < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
      exact div_pos_of_neg_of_neg (by linarith) hneg
  set τ := 1 / (2 * η) with hτ
  have hτpos : 0 < τ := by positivity
  set t := min τ (S.inf' hSne s) with htdef
  have ht0 : 0 ≤ t := by
    refine le_min hτpos.le ?_
    obtain ⟨e₀, he₀, heq⟩ := Finset.exists_mem_eq_inf' hSne s
    rw [heq]
    exact (hspos e₀ he₀).le
  have htτ : t ≤ τ := min_le_left _ _
  have hts : ∀ e ∈ S, t ≤ s e := fun e he => (min_le_right _ _).trans (Finset.inf'_le s he)
  set x' : E → ℝ := x + t • y with hx'def
  have hx'apply : ∀ e, x' e = x e + t * y e := fun e => rfl
  have hbound : ∀ e, |x' e| ≤ 1 := by
    intro e
    rw [hx'apply]
    by_cases he : e ∈ S
    · obtain ⟨heH, hne⟩ := mem_filter.1 he
      have hx1 := abs_lt.1 (hxlt e heH)
      have hse := hsy e he
      rw [abs_le]
      by_cases hpos : 0 < y e
      · rw [ite_eq_left hpos] at hse
        have h1 : t * y e ≤ s e * y e := mul_le_mul_of_nonneg_right (hts e he) hpos.le
        have h2 : 0 ≤ t * y e := mul_nonneg ht0 hpos.le
        constructor <;> linarith
      · have hneg : y e < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
        rw [ite_eq_right hpos] at hse
        have h1 : s e * y e ≤ t * y e := mul_le_mul_of_nonpos_right (hts e he) hneg.le
        have h2 : t * y e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hneg.le
        constructor <;> linarith
    · rw [hy0 e he, mul_zero, add_zero]
      exact hx e
  have hnorm : ∑ e, x' e ^ 2 = ∑ e, x e ^ 2 + t ^ 2 := sum_sq_add_smul hyx hy1 t
  have hHr : (0 : ℝ) < H.card := by
    have : 0 < H.card := by omega
    exact_mod_cast this
  have hQb : 0 ≤ ∑ k, ∑ l, (∑ e, y e * b e k * b e l) ^ 2 / (z k ^ 2 * z l) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      div_nonneg (sq_nonneg _) (by have := hz k; have := hz l; positivity)
  have hQc : 0 ≤ ∑ k, ∑ l, (∑ e, y e * c e k * c e l) ^ 2 / (w k ^ 2 * w l) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      div_nonneg (sq_nonneg _) (by have := hw k; have := hw l; positivity)
  have hcap : 2 * η ^ 2 * (32 * Real.sqrt n / (H.card : ℝ) ^ 2) ≤ κ := by
    rw [show 2 * η ^ 2 * (32 * Real.sqrt n / (H.card : ℝ) ^ 2) =
      64 * η ^ 2 * Real.sqrt n / (H.card : ℝ) ^ 2 by ring, div_le_iff₀ (pow_pos hHr 2)]
    exact hκ
  have hη2 : 0 ≤ 2 * η ^ 2 := by positivity
  have hκb : 2 * η ^ 2 * ∑ k, ∑ l, (∑ e, y e * b e k * b e l) ^ 2 / (z k ^ 2 * z l) ≤ κ :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hη2) hcap
  have hκc : 2 * η ^ 2 * ∑ k, ∑ l, (∑ e, y e * c e k * c e l) ^ 2 / (w k ^ 2 * w l) ≤ κ :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hη2) hcap
  have h2ηt : 2 * η * |t| ≤ 1 := by
    rw [abs_of_nonneg ht0]
    have : 2 * η * τ = 1 := by
      rw [hτ]
      field_simp
    nlinarith
  have hsub : fractionalSet x' ⊆ H := by
    intro e he
    have he' := mem_fractionalSet.1 he
    by_contra heH
    have hyz : y e = 0 := hyH e heH
    rw [hx'apply, hyz, mul_zero, add_zero] at he'
    exact heH (mem_fractionalSet.2 he')
  refine ⟨x', hbound, ?_, ?_, hsub, ?_⟩
  · refine barrierBound_mono (hstep y t hyabs h2ηt hys) ?_
    rw [hnorm]
    have := mul_le_mul_of_nonneg_left hκb (sq_nonneg t)
    nlinarith
  · have hneg : -x + (-t) • y = -x' := by
      ext e
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hx'apply]
      ring
    have h := hstep' y (-t) hyabs (by rwa [abs_neg]) hys'
    rw [hneg] at h
    refine barrierBound_mono h ?_
    rw [hnorm, neg_sq]
    have := mul_le_mul_of_nonneg_left hκc (sq_nonneg t)
    nlinarith
  · by_cases hτt : t = τ
    · right
      rw [hnorm, hτt]
    · left
      have htinf : t = S.inf' hSne s := by
        rcases min_choice τ (S.inf' hSne s) with h | h
        · exact absurd h hτt
        · exact h
      obtain ⟨e₀, he₀, heq⟩ := Finset.exists_mem_eq_inf' hSne s
      have hte₀ : t = s e₀ := htinf.trans heq
      have hfix : |x' e₀| = 1 := by
        rw [hx'apply, hte₀, hsy e₀ he₀]
        split_ifs
        · rw [show x e₀ + (1 - x e₀) = 1 by ring, abs_one]
        · rw [show x e₀ + (-1 - x e₀) = -1 by ring, abs_neg, abs_one]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨e₀, (mem_filter.1 he₀).1, fun h => ?_⟩)
      have := mem_fractionalSet.1 h
      linarith

theorem exists_walk_end (hn : 0 < n) {η κ V₀ : ℝ} (hη : 0 < η) {a : E → Fin n → ℝ}
    (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v) (hm : 48 ≤ Fintype.card E)
    (hκ : 1024 * η ^ 2 * Real.sqrt n ≤ κ * (Fintype.card E : ℝ) ^ 2) :
    ∀ N j : ℕ, ∀ x : E → ℝ, (fractionalSet x).card ≤ N →
      (Fintype.card E : ℝ) < ∑ e, x e ^ 2 + j * (1 / (2 * η)) ^ 2 → (∀ e, |x e| ≤ 1) →
      BarrierBound η (frameOperator a x) (V₀ + κ * ∑ e, x e ^ 2) →
      BarrierBound η (frameOperator a (-x)) (V₀ + κ * ∑ e, x e ^ 2) →
      ∃ x' : E → ℝ, (∀ e, |x' e| ≤ 1) ∧
        BarrierBound η (frameOperator a x') (V₀ + κ * ∑ e, x' e ^ 2) ∧
        BarrierBound η (frameOperator a (-x')) (V₀ + κ * ∑ e, x' e ^ 2) ∧
        4 * (fractionalSet x').card < Fintype.card E := by
  have hτ2 : 0 < (1 / (2 * η)) ^ 2 := by positivity
  have hm0 : (0 : ℝ) < Fintype.card E := by
    have : 0 < Fintype.card E := by omega
    exact_mod_cast this
  have hηn : 0 ≤ 1024 * η ^ 2 * Real.sqrt n := by positivity
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    push Not at hneg
    have : κ * (Fintype.card E : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  intro N
  induction N with
  | zero =>
    intro j x hN _ hx hB hB'
    exact ⟨x, hx, hB, hB', by omega⟩
  | succ N ihN =>
    intro j
    induction j with
    | zero =>
      intro x _ hj hx _ _
      have := sum_sq_le_card hx
      simp only [Nat.cast_zero, zero_mul, add_zero] at hj
      linarith
    | succ j ihj =>
      intro x hN hj hx hB hB'
      by_cases hstop : 4 * (fractionalSet x).card < Fintype.card E
      · exact ⟨x, hx, hB, hB', hstop⟩
      push Not at hstop
      have hH : 12 ≤ (fractionalSet x).card := by omega
      have hκ' : 64 * η ^ 2 * Real.sqrt n ≤ κ * ((fractionalSet x).card : ℝ) ^ 2 := by
        have h4 : (Fintype.card E : ℝ) ≤ 4 * (fractionalSet x).card := by exact_mod_cast hstop
        have hsq : (Fintype.card E : ℝ) ^ 2 ≤ 16 * ((fractionalSet x).card : ℝ) ^ 2 := by
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq hκ0]
      obtain ⟨x', hx', hB1, hB1', hsub, hcase⟩ :=
        exists_walk_step hn hη hframe hx hB hB' hH hκ'
      rcases hcase with hlt | hgrow
      · have hN' : (fractionalSet x').card ≤ N := by omega
        refine ihN (Nat.ceil ((Fintype.card E : ℝ) / (1 / (2 * η)) ^ 2) + 1) x' hN' ?_ hx'
          hB1 hB1'
        exact lt_add_ceil_mul _ _ _ (Finset.sum_nonneg fun e _ => sq_nonneg _) hτ2
      · refine ihj x' (le_trans (Finset.card_le_card hsub) hN) ?_ hx' hB1 hB1'
        have e : ((j + 1 : ℕ) : ℝ) * (1 / (2 * η)) ^ 2 =
            (j : ℝ) * (1 / (2 * η)) ^ 2 + (1 / (2 * η)) ^ 2 := by
          push_cast
          ring
        rw [e] at hj
        linarith

theorem exists_partial_colouring (hn : 0 < n) {a : E → Fin n → ℝ}
    (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v) (hm : 48 ≤ Fintype.card E) :
    ∃ x : E → ℝ, (∀ e, |x e| ≤ 1) ∧
      3 * Fintype.card E ≤ 4 * (univ.filter fun e => |x e| = 1).card ∧
      ∀ v, |∑ e, x e * (a e ⬝ᵥ v) ^ 2| ≤
        1026 * Real.sqrt n / Real.sqrt (Fintype.card E) * (v ⬝ᵥ v) := by
  have hm0 : (0 : ℝ) < Fintype.card E := by
    have : 0 < Fintype.card E := by omega
    exact_mod_cast this
  set η := Real.sqrt (Fintype.card E) with hηdef
  have hη : 0 < η := Real.sqrt_pos.2 hm0
  have hη2 : η ^ 2 = Fintype.card E := Real.sq_sqrt hm0.le
  set κ := 1024 * Real.sqrt n / Fintype.card E with hκdef
  have hκ : 1024 * η ^ 2 * Real.sqrt n ≤ κ * (Fintype.card E : ℝ) ^ 2 := by
    rw [hη2, hκdef, sq, ← mul_assoc, div_mul_cancel₀ _ hm0.ne']
    apply le_of_eq
    ring
  have hB0 : BarrierBound η (frameOperator a 0)
      (2 * Real.sqrt n + κ * ∑ e, (0 : E → ℝ) e ^ 2) := by
    rw [frameOperator_zero]
    simpa using barrierBound_zero hn η
  have hB0' : BarrierBound η (frameOperator a (-0))
      (2 * Real.sqrt n + κ * ∑ e, (0 : E → ℝ) e ^ 2) := by
    rw [neg_zero]
    exact hB0
  obtain ⟨x, hx, hB, hB', hend⟩ := exists_walk_end hn hη hframe hm hκ (Fintype.card E)
    (Nat.ceil ((Fintype.card E : ℝ) / (1 / (2 * η)) ^ 2) + 1) 0 (Finset.card_le_univ _)
    (lt_add_ceil_mul _ _ _ (Finset.sum_nonneg fun e _ => sq_nonneg _) (by positivity))
    (fun e => by simp) hB0 hB0'
  refine ⟨x, hx, ?_, fun v => ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := univ) (fun e => |x e| = 1)
    have hfr : univ.filter (fun e => ¬|x e| = 1) = fractionalSet x := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_fractionalSet]
      exact ⟨fun h => lt_of_le_of_ne (hx e) h, fun h => h.ne⟩
    rw [hfr, Finset.card_univ] at hsplit
    omega
  · have hκ0 : 0 ≤ κ := by
      rw [hκdef]
      positivity
    have hV : 2 * Real.sqrt n + κ * ∑ e, x e ^ 2 ≤ 1026 * Real.sqrt n := by
      have h1 : κ * ∑ e, x e ^ 2 ≤ κ * Fintype.card E :=
        mul_le_mul_of_nonneg_left (sum_sq_le_card hx) hκ0
      have h2 : κ * Fintype.card E = 1024 * Real.sqrt n := by
        rw [hκdef, div_mul_cancel₀ _ hm0.ne']
      linarith
    have h1 := barrierBound_quadratic (barrierBound_mono hB hV) v
    have h2 := barrierBound_quadratic (barrierBound_mono hB' hV) v
    rw [dotProduct_frameOperator_mulVec] at h1 h2
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg] at h2
    have e : 1026 * Real.sqrt n / η * (v ⬝ᵥ v) = 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by ring
    have hu : ∑ e, x e * (a e ⬝ᵥ v) ^ 2 ≤ 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by
      rw [le_div_iff₀ hη]
      linarith
    have hl : -∑ e, x e * (a e ⬝ᵥ v) ^ 2 ≤ 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by
      rw [le_div_iff₀ hη]
      linarith
    rw [e, abs_le]
    exact ⟨by linarith, hu⟩

end

end B0118
