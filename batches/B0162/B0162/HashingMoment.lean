module

public import B0162.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0162

open Finset

variable {n : ℕ}

def tupleCombination {t : ℕ} (B : Fin t → Fin n → ZMod 2) (u : Fin t → ZMod 2) :
    Fin n → ZMod 2 :=
  ∑ ν, u ν • B ν

theorem tupleCombination_cons {t : ℕ} (v : Fin n → ZMod 2) (B : Fin t → Fin n → ZMod 2)
    (a : ZMod 2) (w : Fin t → ZMod 2) :
    tupleCombination (Fin.cons v B : Fin (t + 1) → _) (Fin.cons a w) =
      a • v + tupleCombination B w := by
  simp [tupleCombination, Fin.sum_univ_succ]

theorem sum_fun_succ {β M : Type*} [Fintype β] [AddCommMonoid M] {t : ℕ}
    (F : (Fin (t + 1) → β) → M) :
    ∑ u, F u = ∑ a, ∑ w : Fin t → β, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (F : ZMod 2 → M) :
    ∑ a, F a = F 0 + F 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]

def hitCount (D : Finset (Fin n → ZMod 2)) {t : ℕ} (B : Fin t → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun u : Fin t → ZMod 2 => x + tupleCombination B u ∈ D).card

theorem hitCount_cons (D : Finset (Fin n → ZMod 2)) {t : ℕ} (v : Fin n → ZMod 2)
    (B : Fin t → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    hitCount D (Fin.cons v B : Fin (t + 1) → _) x = hitCount D B x + hitCount D B (x + v) := by
  unfold hitCount
  simp only [card_filter]
  rw [sum_fun_succ, sum_zmod_two]
  simp only [tupleCombination_cons, zero_smul, zero_add, one_smul, add_assoc]

theorem hitCount_zero (D : Finset (Fin n → ZMod 2)) (B : Fin 0 → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) : hitCount D B x = if x ∈ D then 1 else 0 := by
  unfold hitCount
  rw [card_filter]
  simp [tupleCombination]

theorem sum_hitCount (D : Finset (Fin n → ZMod 2)) {t : ℕ} (B : Fin t → Fin n → ZMod 2) :
    ∑ x, hitCount D B x = 2 ^ t * D.card := by
  unfold hitCount
  simp only [card_filter]
  rw [sum_comm]
  have hx : ∀ u : Fin t → ZMod 2, ∑ x, (if x + tupleCombination B u ∈ D then 1 else 0) =
      D.card := fun u => by
    rw [Fintype.sum_equiv (Equiv.addRight (tupleCombination B u))
      (fun x => if x + tupleCombination B u ∈ D then 1 else 0)
      (fun y => if y ∈ D then 1 else 0) fun x => rfl, ← card_filter]
    congr 1
    ext y
    simp
  rw [sum_congr rfl fun u _ => hx u, sum_const, card_univ, smul_eq_mul]
  simp

noncomputable def deviation (D : Finset (Fin n → ZMod 2)) {t : ℕ} (B : Fin t → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) : ℝ :=
  hitCount D B x - 2 ^ t * ((D.card : ℝ) / 2 ^ n)

theorem deviation_cons (D : Finset (Fin n → ZMod 2)) {t : ℕ} (v : Fin n → ZMod 2)
    (B : Fin t → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    deviation D (Fin.cons v B : Fin (t + 1) → _) x = deviation D B x + deviation D B (x + v) := by
  unfold deviation
  rw [hitCount_cons]
  push_cast
  ring

theorem sum_deviation (D : Finset (Fin n → ZMod 2)) {t : ℕ} (B : Fin t → Fin n → ZMod 2) :
    ∑ x, deviation D B x = 0 := by
  unfold deviation
  rw [sum_sub_distrib]
  have h := sum_hitCount D B
  have h' : ∑ x, (hitCount D B x : ℝ) = 2 ^ t * D.card := by exact_mod_cast h
  rw [h', sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp
  rw [this]
  field_simp
  ring

noncomputable def momentSum (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) : ℝ :=
  ∑ x, Real.exp (l * deviation D B x)

theorem momentSum_pos (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) : 0 < momentSum D l B :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem sum_momentSum_cons (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) :
    ∑ v, momentSum D l (Fin.cons v B : Fin (t + 1) → _) = momentSum D l B ^ 2 := by
  unfold momentSum
  simp only [deviation_cons, mul_add, Real.exp_add]
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v => rfl

theorem two_pow_le_momentSum (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) : (2 : ℝ) ^ n ≤ momentSum D l B := by
  unfold momentSum
  have h : ∑ x, (1 + l * deviation D B x) ≤ ∑ x, Real.exp (l * deviation D B x) :=
    sum_le_sum fun x _ => by linarith [Real.add_one_le_exp (l * deviation D B x)]
  rw [sum_add_distrib, ← mul_sum, sum_deviation, mul_zero, add_zero, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  have : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp
  rwa [this] at h

theorem sum_log_le_card_mul_log {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∑ i ∈ s, Real.log (f i) ≤ s.card * Real.log ((∑ i ∈ s, f i) / s.card) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hS : 0 < ∑ i ∈ s, f i := sum_pos hf hs
  set m := (∑ i ∈ s, f i) / s.card with hm
  have hm0 : 0 < m := div_pos hS hc
  have h1 : ∀ i ∈ s, Real.log (f i) ≤ Real.log m + (f i / m - 1) := by
    intro i hi
    have := Real.log_le_sub_one_of_pos (div_pos (hf i hi) hm0)
    rw [Real.log_div (hf i hi).ne' hm0.ne'] at this
    linarith
  calc ∑ i ∈ s, Real.log (f i) ≤ ∑ i ∈ s, (Real.log m + (f i / m - 1)) := sum_le_sum h1
    _ = s.card * Real.log m + ((∑ i ∈ s, f i) / m - s.card) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const,
          nsmul_eq_mul, mul_one, ← sum_div]
    _ = s.card * Real.log m := by
        have e : (∑ i ∈ s, f i) / m = s.card := by
          rw [hm, div_div_eq_mul_div, mul_div_cancel_left₀ _ hS.ne']
        rw [e]
        ring

noncomputable def logMoment (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) : ℝ :=
  Real.log (momentSum D l B / 2 ^ n)

theorem logMoment_nonneg (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) : 0 ≤ logMoment D l B := by
  unfold logMoment
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (by positivity), one_mul]
  exact two_pow_le_momentSum D l B

theorem sum_logMoment_cons_le (D : Finset (Fin n → ZMod 2)) (l : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) :
    ∑ v, logMoment D l (Fin.cons v B : Fin (t + 1) → _) ≤ 2 ^ (n + 1) * logMoment D l B := by
  unfold logMoment
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h := sum_log_le_card_mul_log (univ : Finset (Fin n → ZMod 2)) univ_nonempty
    (fun v => momentSum D l (Fin.cons v B : Fin (t + 1) → _) / 2 ^ n)
    fun v _ => div_pos (momentSum_pos _ _ _) hpos
  have hcard : ((univ : Finset (Fin n → ZMod 2)).card : ℝ) = 2 ^ n := by simp
  rw [hcard, ← sum_div, sum_momentSum_cons] at h
  refine h.trans (le_of_eq ?_)
  have e : momentSum D l B ^ 2 / 2 ^ n / 2 ^ n = (momentSum D l B / 2 ^ n) ^ 2 := by
    rw [div_pow, div_div, sq ((2 : ℝ) ^ n)]
  rw [e, Real.log_pow, pow_succ]
  push_cast
  ring

theorem sum_logMoment_le (D : Finset (Fin n → ZMod 2)) (l : ℝ) :
    ∀ t : ℕ, ∑ B : Fin t → Fin n → ZMod 2, logMoment D l B ≤
      2 ^ ((n + 1) * t) * logMoment D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2)
  | 0 => by
    rw [Fintype.sum_unique]
    simp only [mul_zero, pow_zero, one_mul]
    exact le_of_eq (congrArg _ (Subsingleton.elim _ _))
  | t + 1 => by
    rw [sum_fun_succ, sum_comm]
    calc ∑ B : Fin t → Fin n → ZMod 2, ∑ v, logMoment D l (Fin.cons v B : Fin (t + 1) → _) ≤
        ∑ B : Fin t → Fin n → ZMod 2, 2 ^ (n + 1) * logMoment D l B :=
          sum_le_sum fun B _ => sum_logMoment_cons_le D l B
      _ = 2 ^ (n + 1) * ∑ B : Fin t → Fin n → ZMod 2, logMoment D l B := by rw [mul_sum]
      _ ≤ 2 ^ (n + 1) * (2 ^ ((n + 1) * t) *
          logMoment D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2)) :=
          mul_le_mul_of_nonneg_left (sum_logMoment_le D l t) (by positivity)
      _ = _ := by ring

theorem logMoment_zero_le (D : Finset (Fin n → ZMod 2)) {l : ℝ} (hl : |l| ≤ 1) :
    logMoment D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2) ≤ (D.card : ℝ) / 2 ^ n * l ^ 2 := by
  classical
  set p : ℝ := (D.card : ℝ) / 2 ^ n with hp
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hpos]
    exact_mod_cast (card_le_univ D).trans_eq (by simp)
  have hdev : ∀ x, deviation D (Fin.elim0 : Fin 0 → Fin n → ZMod 2) x =
      (if x ∈ D then 1 else 0) - p := by
    intro x
    unfold deviation
    rw [hitCount_zero]
    split_ifs <;> simp [hp]
  have hsum : momentSum D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2) =
      D.card * Real.exp (l * (1 - p)) + (2 ^ n - D.card) * Real.exp (l * (0 - p)) := by
    unfold momentSum
    simp only [hdev]
    have e : ∀ x : Fin n → ZMod 2, Real.exp (l * ((if x ∈ D then (1 : ℝ) else 0) - p)) =
        if x ∈ D then Real.exp (l * (1 - p)) else Real.exp (l * (0 - p)) := fun x => by
      split_ifs <;> rfl
    rw [sum_congr rfl fun x _ => e x, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h3 : (univ.filter fun x : Fin n → ZMod 2 => x ∈ D) = D := by ext; simp
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2)))
      (fun x => x ∈ D)
    rw [h3, card_univ, show Fintype.card (Fin n → ZMod 2) = 2 ^ n by simp] at h4
    rw [h3]
    have h5 : ((univ.filter fun x : Fin n → ZMod 2 => ¬ x ∈ D).card : ℝ) = 2 ^ n - D.card := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast h4
    rw [h5]
  have hdiv : momentSum D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2) / 2 ^ n =
      p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (l * (0 - p)) := by
    rw [hsum, hp]
    field_simp
  unfold logMoment
  rw [hdiv]
  have hex : Real.exp (l * (1 - p)) = Real.exp (-(l * p)) * Real.exp l := by
    rw [← Real.exp_add]
    ring_nf
  have hex' : Real.exp (l * (0 - p)) = Real.exp (-(l * p)) := by ring_nf
  rw [hex, hex']
  have e : p * (Real.exp (-(l * p)) * Real.exp l) + (1 - p) * Real.exp (-(l * p)) =
      Real.exp (-(l * p)) * (1 + p * (Real.exp l - 1)) := by ring
  have hE := Real.exp_pos l
  have hq : 0 < 1 + p * (Real.exp l - 1) := by
    rcases hp1.lt_or_eq with h | h
    · nlinarith [mul_nonneg hp0 hE.le]
    · rw [h]
      linarith
  rw [e, Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp]
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 := Real.abs_exp_sub_one_sub_id_le hl
  have h3 : Real.exp l - 1 - l ≤ l ^ 2 := (le_abs_self _).trans h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hp0]

theorem card_logMoment_gt_le (D : Finset (Fin n → ZMod 2)) {l a : ℝ} (_ha : 0 < a) (t : ℕ) :
    ((univ.filter fun B : Fin t → Fin n → ZMod 2 => a < logMoment D l B).card : ℝ) * a ≤
      2 ^ ((n + 1) * t) * logMoment D l (Fin.elim0 : Fin 0 → Fin n → ZMod 2) := by
  classical
  refine le_trans ?_ (sum_logMoment_le D l t)
  calc ((univ.filter fun B : Fin t → Fin n → ZMod 2 => a < logMoment D l B).card : ℝ) * a =
      ∑ B ∈ univ.filter fun B : Fin t → Fin n → ZMod 2 => a < logMoment D l B, a := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ B ∈ univ.filter fun B : Fin t → Fin n → ZMod 2 => a < logMoment D l B,
        logMoment D l B := sum_le_sum fun B hB => (mem_filter.1 hB).2.le
    _ ≤ ∑ B, logMoment D l B :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun B _ _ => logMoment_nonneg D l B

theorem card_lt_deviation_le (D : Finset (Fin n → ZMod 2)) (l c : ℝ) {t : ℕ}
    (B : Fin t → Fin n → ZMod 2) :
    ((univ.filter fun x => c < l * deviation D B x).card : ℝ) ≤
      2 ^ n * Real.exp (logMoment D l B - c) := by
  classical
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hM : momentSum D l B = 2 ^ n * Real.exp (logMoment D l B) := by
    unfold logMoment
    rw [Real.exp_log (div_pos (momentSum_pos _ _ _) hpos)]
    field_simp
  have h : ((univ.filter fun x => c < l * deviation D B x).card : ℝ) * Real.exp c ≤
      momentSum D l B := by
    unfold momentSum
    calc ((univ.filter fun x => c < l * deviation D B x).card : ℝ) * Real.exp c =
        ∑ x ∈ univ.filter fun x => c < l * deviation D B x, Real.exp c := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter fun x => c < l * deviation D B x,
          Real.exp (l * deviation D B x) :=
          sum_le_sum fun x hx => Real.exp_le_exp.2 (mem_filter.1 hx).2.le
      _ ≤ ∑ x, Real.exp (l * deviation D B x) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => (Real.exp_pos _).le
  rw [hM] at h
  rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos c)]
  exact h

end B0162
