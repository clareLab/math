module

public import B0103.Construction.Steps

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

def DigitsStrictMono : List LiftStep → ℕ → Prop
  | [], _ => True
  | b :: rest, prev => prev < b.digit ∧ DigitsStrictMono rest b.digit

def TailStrictMono : List LiftStep → Prop
  | [] => True
  | b :: rest => DigitsStrictMono rest b.digit

def totalLiftCount (l : List LiftStep) : ℕ := (l.map LiftStep.liftCount).sum

def totalWeight (p : ℕ) (l : List LiftStep) : ℕ :=
  (l.map fun b => b.liftCount * liftWeight p b.digit).sum

theorem liftIterate_zero (ℓ s : ℕ) (V : ℤ[X]) : liftIterate p ℓ s 0 V = V := rfl

theorem liftIterate_succ (ℓ s h : ℕ) (V : ℤ[X]) :
    liftIterate p ℓ s (h + 1) V = liftMap p ℓ (s + h) (liftIterate p ℓ s h V) := rfl

theorem X_pow_dvd_liftIterate (hp : p.Prime) (ℓ s h : ℕ) {lam : ℕ} {V : ℤ[X]}
    (hV : X ^ lam ∣ V) : X ^ (lam - h * liftWeight p ℓ) ∣ liftIterate p ℓ s h V := by
  induction h with
  | zero => simpa [liftIterate_zero] using hV
  | succ h ih =>
    have := X_pow_dvd_liftMap hp ℓ (s + h) ih
    have he : lam - (h + 1) * liftWeight p ℓ = lam - h * liftWeight p ℓ - liftWeight p ℓ := by
      rw [Nat.sub_sub, add_mul, one_mul]
    rw [liftIterate_succ, he]
    exact this

theorem coeff_liftIterate (hp : p.Prime) (ℓ s h : ℕ) {lam : ℕ}
    (hw : h * liftWeight p ℓ ≤ lam) {V : ℤ[X]} (hV : X ^ lam ∣ V) :
    ∃ t : ℤ, (liftIterate p ℓ s h V).coeff (lam - h * liftWeight p ℓ) =
      V.coeff lam * (p : ℤ) ^ h * (1 + p * t) := by
  induction h with
  | zero => exact ⟨0, by simp [liftIterate_zero]⟩
  | succ h ih =>
    have hw' : h * liftWeight p ℓ ≤ lam :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ h)) hw
    obtain ⟨t, ht⟩ := ih hw'
    have hle : liftWeight p ℓ ≤ lam - h * liftWeight p ℓ := by
      rw [add_mul, one_mul] at hw
      omega
    have hdvd := X_pow_dvd_liftIterate hp ℓ s h (lam := lam) hV
    have hc := coeff_liftMap hp ℓ (s + h) hle hdvd
    obtain ⟨d, hd⟩ := dvd_eval_zero_liftResidue hp ℓ hle
    have he : lam - (h + 1) * liftWeight p ℓ = lam - h * liftWeight p ℓ - liftWeight p ℓ := by
      rw [Nat.sub_sub, add_mul, one_mul]
    refine ⟨t - d - p * t * d, ?_⟩
    rw [liftIterate_succ, he, hc, ht, eval_zero_liftFactor hp, hd]
    ring

theorem X_pow_dvd_mul_coeff {a b : ℕ} {A B : ℤ[X]} (hA : X ^ a ∣ A) (hB : X ^ b ∣ B) :
    X ^ (a + b) ∣ A * B ∧ (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  refine ⟨⟨A' * B', by ring⟩, ?_⟩
  have h1 : X ^ a * A' * (X ^ b * B') = X ^ (a + b) * (A' * B') := by ring
  rw [h1]
  have e1 := coeff_X_pow_mul (A' * B') (a + b) 0
  have e2 := coeff_X_pow_mul A' a 0
  have e3 := coeff_X_pow_mul B' b 0
  rw [zero_add] at e1 e2 e3
  rw [e1, e2, e3, mul_coeff_zero]

theorem X_pow_dvd_applySteps (hp : p.Prime) (o : LiftStep → ℕ) :
    ∀ (l : List LiftStep) (prev lam : ℕ) (acc : ℤ[X]), (∀ b ∈ l, X ^ o b ∣ b.remainder) →
      X ^ lam ∣ acc →
      X ^ (lam + (l.map o).sum - totalWeight p l) ∣ applySteps p l prev acc := by
  intro l
  induction l with
  | nil =>
    intro prev lam acc _ hacc
    simpa [totalWeight, applySteps] using hacc
  | cons b rest ih =>
    intro prev lam acc hread hacc
    have h1 : X ^ (lam + o b) ∣ shiftMap p (b.digit - prev) acc * b.remainder :=
      (X_pow_dvd_mul_coeff (X_pow_dvd_shiftMap _ hacc) (hread b (by simp))).1
    have h2 := X_pow_dvd_liftIterate hp b.digit b.startExponent b.liftCount h1
    have h3 := ih b.digit _ _ (fun c hc => hread c (by simp [hc])) h2
    simp only [applySteps]
    refine dvd_trans (pow_dvd_pow X ?_) h3
    simp only [List.map_cons, List.sum_cons, totalWeight]
    omega

noncomputable def applyStepsHom (hp : p.Prime) (l : List LiftStep) (prev : ℕ) :
    ℤ[X] →+ ℤ[X] where
  toFun := applySteps p l prev
  map_zero' := by
    have := applySteps_add hp l prev 0 0
    simpa using this
  map_add' := applySteps_add hp l prev

theorem applySteps_zsmul (hp : p.Prime) (l : List LiftStep) (prev : ℕ) (z : ℤ) (V : ℤ[X]) :
    applySteps p l prev (z • V) = z • applySteps p l prev V :=
  map_zsmul (applyStepsHom hp l prev) z V

theorem eval_zero_eq_zero_of_X_pow_dvd {k : ℕ} (hk : 1 ≤ k) {V : ℤ[X]} (h : X ^ k ∣ V) :
    eval 0 V = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.1 h 0 hk

theorem X_pow_succ_dvd_sub {lam : ℕ} {V : ℤ[X]} (h : X ^ lam ∣ V) :
    X ^ (lam + 1) ∣ V - V.coeff lam • X ^ lam := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge d lam with h1 | h1
  · rw [X_pow_dvd_iff.1 h d h1, ite_eq_right (Nat.ne_of_lt h1)]
    simp
  · have : d = lam := by omega
    subst this
    simp

theorem eval_zero_applySteps_X_pow (hp : p.Prime) (o : LiftStep → ℕ) (β : LiftStep → ℤ) :
    ∀ (l : List LiftStep) (prev lam : ℕ),
      (∀ b ∈ l, X ^ o b ∣ b.remainder ∧ b.remainder.coeff (o b) = β b) →
      (DigitsStrictMono l prev ∨ (lam = 0 ∧ TailStrictMono l)) →
      lam + (l.map o).sum = totalWeight p l →
      ∃ t : ℤ, eval 0 (applySteps p l prev (X ^ lam)) =
        (if lam = 0 ∧ ∀ b ∈ l, o b = b.liftCount * liftWeight p b.digit then
          (p : ℤ) ^ totalLiftCount l * (l.map β).prod else 0) +
          (p : ℤ) ^ (totalLiftCount l + 1) * t := by
  intro l
  induction l with
  | nil =>
    intro prev lam _ _ hsum
    simp only [List.map_nil, List.sum_nil, totalWeight, add_zero] at hsum
    subst hsum
    exact ⟨0, by simp [applySteps, totalLiftCount]⟩
  | cons b rest ih =>
    intro prev lam hread hinc hsum
    obtain ⟨hdb, hcb⟩ := hread b (by simp)
    have hrest : ∀ c ∈ rest, X ^ o c ∣ c.remainder ∧ c.remainder.coeff (o c) = β c :=
      fun c hc => hread c (by simp [hc])
    have hincr : DigitsStrictMono rest b.digit := by
      rcases hinc with h | ⟨_, h⟩
      · exact h.2
      · exact h
    have hX : X ^ lam ∣ (X ^ lam : ℤ[X]) := dvd_rfl
    obtain ⟨h1, hc1⟩ := X_pow_dvd_mul_coeff
      (X_pow_dvd_shiftMap (p := p) (b.digit - prev) hX) hdb
    rw [coeff_shiftMap (b.digit - prev) hX, coeff_X_pow_self, mul_one, hcb] at hc1
    simp only [List.map_cons, List.sum_cons, totalWeight] at hsum
    simp only [applySteps, totalLiftCount, List.map_cons, List.sum_cons, List.prod_cons,
      List.forall_mem_cons]
    by_cases hcase : b.liftCount * liftWeight p b.digit ≤ lam + o b
    · have h2 := X_pow_dvd_liftIterate hp b.digit b.startExponent b.liftCount h1
      obtain ⟨t1, ht1⟩ := coeff_liftIterate hp b.digit b.startExponent b.liftCount hcase h1
      rw [hc1] at ht1
      set lam' := lam + o b - b.liftCount * liftWeight p b.digit with hlam'
      set acc2 := liftIterate p b.digit b.startExponent b.liftCount
        (shiftMap p (b.digit - prev) (X ^ lam) * b.remainder) with hacc2
      have hhigh := X_pow_succ_dvd_sub h2
      have hsplit : acc2 = acc2.coeff lam' • X ^ lam' + (acc2 - acc2.coeff lam' • X ^ lam') := by
        abel
      have hzero : eval 0 (applySteps p rest b.digit (acc2 - acc2.coeff lam' • X ^ lam')) = 0 := by
        apply eval_zero_eq_zero_of_X_pow_dvd (k := lam' + 1 + (rest.map o).sum -
          totalWeight p rest)
        · simp only [totalWeight]
          omega
        · exact X_pow_dvd_applySteps hp o rest b.digit _ _ (fun c hc => (hrest c hc).1) hhigh
      have hsum' : lam' + (rest.map o).sum = totalWeight p rest := by
        simp only [totalWeight]
        omega
      obtain ⟨t2, ht2⟩ := ih b.digit lam' hrest (Or.inl hincr) hsum'
      simp only [totalLiftCount] at ht2
      rw [hsplit, applySteps_add hp, eval_add, hzero, add_zero, applySteps_zsmul hp, eval_smul,
        smul_eq_mul, ht2, ht1]
      set H := (rest.map LiftStep.liftCount).sum
      set P := (rest.map β).prod
      by_cases hl0 : lam = 0
      · have hm0 : (b.digit - prev) * lam = 0 := by rw [hl0, mul_zero]
        rw [hm0, pow_zero, one_mul]
        by_cases hc : lam' = 0 ∧ ∀ c ∈ rest, o c = c.liftCount * liftWeight p c.digit
        · have hob : o b = b.liftCount * liftWeight p b.digit := by omega
          rw [ite_eq_left hc, ite_eq_left ⟨hl0, hob, hc.2⟩]
          refine ⟨β b * t1 * P + β b * (1 + p * t1) * t2, ?_⟩
          ring
        · have hnot : ¬ (lam = 0 ∧ o b = b.liftCount * liftWeight p b.digit ∧
              ∀ c ∈ rest, o c = c.liftCount * liftWeight p c.digit) := by
            rintro ⟨_, hob, hr⟩
            exact hc ⟨by omega, hr⟩
          rw [ite_eq_right hc, ite_eq_right hnot]
          refine ⟨β b * (1 + p * t1) * t2, ?_⟩
          ring
      · have hprev : prev < b.digit := by
          rcases hinc with h | ⟨h, _⟩
          · exact h.1
          · exact absurd h hl0
        have hnot : ¬ (lam = 0 ∧ o b = b.liftCount * liftWeight p b.digit ∧
            ∀ c ∈ rest, o c = c.liftCount * liftWeight p c.digit) := fun h => hl0 h.1
        rw [ite_eq_right hnot]
        obtain ⟨k, hk⟩ : ∃ k, (b.digit - prev) * lam = k + 1 :=
          ⟨(b.digit - prev) * lam - 1, by
            have : 0 < (b.digit - prev) * lam := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hl0)
            omega⟩
        rw [hk]
        split_ifs
        · refine ⟨(p : ℤ) ^ k * β b * (1 + p * t1) * (P + p * t2), ?_⟩
          ring
        · refine ⟨(p : ℤ) ^ k * β b * (1 + p * t1) * (p * t2), ?_⟩
          ring
    · have hzero : eval 0 (applySteps p rest b.digit
          (liftIterate p b.digit b.startExponent b.liftCount
          (shiftMap p (b.digit - prev) (X ^ lam) * b.remainder))) = 0 := by
        apply eval_zero_eq_zero_of_X_pow_dvd (k := 0 + (rest.map o).sum - totalWeight p rest)
        · simp only [totalWeight]
          omega
        · exact X_pow_dvd_applySteps hp o rest b.digit 0 _ (fun c hc => (hrest c hc).1)
            (by rw [pow_zero]; exact one_dvd _)
      have hnot : ¬ (lam = 0 ∧ o b = b.liftCount * liftWeight p b.digit ∧
          ∀ c ∈ rest, o c = c.liftCount * liftWeight p c.digit) := by
        rintro ⟨hl, hob, _⟩
        omega
      rw [hzero, ite_eq_right hnot]
      exact ⟨0, by ring⟩

theorem eval_zero_liftIterate_zmod (hp : p.Prime) (ℓ s h : ℕ) (hs : 1 ≤ s) (V : ℤ[X]) :
    ((eval 0 (liftIterate p ℓ s h V) : ℤ) : ZMod p) = (-1) ^ h * ((eval 0 V : ℤ) : ZMod p) := by
  induction h with
  | zero => simp [liftIterate_zero]
  | succ h ih =>
    rw [liftIterate_succ, eval_zero_liftMap_zmod hp ℓ (s + h) (by omega), ih, pow_succ]
    ring

theorem eval_zero_applySteps_zmod (hp : p.Prime) :
    ∀ (l : List LiftStep) (prev : ℕ) (acc : ℤ[X]), (∀ b ∈ l, 1 ≤ b.startExponent) →
      ((eval 0 (applySteps p l prev acc) : ℤ) : ZMod p) =
        (-1) ^ totalLiftCount l * ((eval 0 acc : ℤ) : ZMod p) *
          (((l.map fun b => eval 0 b.remainder).prod : ℤ) : ZMod p) := by
  intro l
  induction l with
  | nil =>
    intro prev acc _
    simp [applySteps, totalLiftCount]
  | cons b rest ih =>
    intro prev acc hl
    simp only [applySteps]
    rw [ih _ _ fun c hc => hl c (by simp [hc]),
      eval_zero_liftIterate_zmod hp _ _ _ (hl b (by simp)), eval_mul, eval_zero_shiftMap]
    simp only [totalLiftCount, List.map_cons, List.sum_cons, List.prod_cons, pow_add, Int.cast_mul]
    ring

end B0103
