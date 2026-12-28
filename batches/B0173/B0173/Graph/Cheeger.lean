module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0173

open Finset

noncomputable section

variable {n : ℕ}

def vertexDegree (E : Finset (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (E.filter fun e => e.1 = x ∨ e.2 = x).card

def vertexVolume (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, vertexDegree E x

def edgeBoundary (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℕ :=
  (E.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).card

def HasConductance (V : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (φ : ℝ) : Prop :=
  ∀ S ⊆ V, 2 * vertexVolume E S ≤ vertexVolume E V →
    φ * vertexVolume E S ≤ edgeBoundary E S

theorem sum_degree_mul {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (a : Fin n → ℝ) :
    ∑ x ∈ V, (vertexDegree E x : ℝ) * a x = ∑ e ∈ E, (a e.1 + a e.2) := by
  have h1 : ∀ x, (vertexDegree E x : ℝ) * a x =
      ∑ e ∈ E, ((if e.1 = x then a x else 0) + (if e.2 = x then a x else 0)) := by
    intro x
    rw [vertexDegree, card_eq_sum_ones, sum_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun e he => ?_
    by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x
    · exact absurd (h1.trans h2.symm) (hloop e he)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (hEV e he).1, ite_eq_left (hEV e he).2]

theorem coarea_le {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (_hloop : ∀ e ∈ E, e.1 ≠ e.2) (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) {φ : ℝ} (_hφ : 0 ≤ φ)
    (hcond : HasConductance V E φ) (k : ℕ) :
    ∀ a : Fin n → ℝ, (∀ x, 0 ≤ a x) → (V.filter fun x => 0 < a x).card = k →
      2 * vertexVolume E (V.filter fun x => 0 < a x) ≤ vertexVolume E V →
      φ * ∑ x ∈ V, (vertexDegree E x : ℝ) * a x ≤ ∑ e ∈ E, |a e.1 - a e.2| := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk hvol
  set S := V.filter fun x => 0 < a x with hS
  by_cases hSe : S = ∅
  · have h0 : ∀ x ∈ V, a x = 0 := fun x hx => by
      by_contra h
      have : x ∈ S := mem_filter.2 ⟨hx, lt_of_le_of_ne (ha x) (Ne.symm h)⟩
      rw [hSe] at this
      exact absurd this (notMem_empty x)
    rw [sum_eq_zero fun x hx => by rw [h0 x hx, mul_zero], mul_zero]
    exact sum_nonneg fun e _ => abs_nonneg _
  have hSn : S.Nonempty := nonempty_iff_ne_empty.2 hSe
  obtain ⟨x₀, hx₀S, hx₀min⟩ := S.exists_min_image a hSn
  set t := a x₀ with ht
  have ht0 : 0 < t := (mem_filter.1 hx₀S).2
  set a' : Fin n → ℝ := fun x => if x ∈ S then a x - t else a x with ha'
  have ha'0 : ∀ x, 0 ≤ a' x := fun x => by
    simp only [ha']
    split_ifs with hx
    · linarith [hx₀min x hx]
    · exact ha x
  have hzero : ∀ x ∈ V, x ∉ S → a x = 0 := fun x hx hxS => by
    by_contra h
    exact hxS (mem_filter.2 ⟨hx, lt_of_le_of_ne (ha x) (Ne.symm h)⟩)
  have hsub : (V.filter fun x => 0 < a' x) ⊆ S.erase x₀ := by
    intro x hx
    obtain ⟨hxV, hpos⟩ := mem_filter.1 hx
    by_cases hxS : x ∈ S
    · refine mem_erase.2 ⟨fun h => ?_, hxS⟩
      subst h
      simp only [ha', ite_eq_left hxS, ← ht, sub_self] at hpos
      exact lt_irrefl 0 hpos
    · simp only [ha', ite_eq_right hxS] at hpos
      rw [hzero x hxV hxS] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hlt : (V.filter fun x => 0 < a' x).card < k := by
    rw [← hk]
    exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem hx₀S)
  have hvol' : 2 * vertexVolume E (V.filter fun x => 0 < a' x) ≤ vertexVolume E V := by
    refine le_trans ?_ hvol
    have : vertexVolume E (V.filter fun x => 0 < a' x) ≤ vertexVolume E S :=
      sum_le_sum_of_subset_of_nonneg (hsub.trans (erase_subset _ _)) fun _ _ _ => Nat.zero_le _
    omega
  have hih := ih _ hlt a' ha'0 rfl hvol'
  have hSV : S ⊆ V := filter_subset _ _
  have hc := hcond S hSV hvol
  have hdeg : ∑ x ∈ V, (vertexDegree E x : ℝ) * a x =
      t * vertexVolume E S + ∑ x ∈ V, (vertexDegree E x : ℝ) * a' x := by
    rw [vertexVolume, Nat.cast_sum, mul_sum, ← sum_filter_add_sum_filter_not V (fun x => 0 < a x),
      ← sum_filter_add_sum_filter_not V (fun x => 0 < a x) (fun x => (vertexDegree E x : ℝ) * a' x),
      ← hS]
    have e1 : ∑ x ∈ S, (vertexDegree E x : ℝ) * a x =
        ∑ x ∈ S, t * (vertexDegree E x : ℝ) + ∑ x ∈ S, (vertexDegree E x : ℝ) * a' x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      simp only [ha', ite_eq_left hx]
      ring
    have e2 : ∑ x ∈ V.filter (fun x => ¬ 0 < a x), (vertexDegree E x : ℝ) * a x =
        ∑ x ∈ V.filter (fun x => ¬ 0 < a x), (vertexDegree E x : ℝ) * a' x := by
      refine sum_congr rfl fun x hx => ?_
      have hxS : x ∉ S := fun h => (mem_filter.1 hx).2 (mem_filter.1 h).2
      simp only [ha', ite_eq_right hxS]
    rw [e1, e2]
    ring
  have hedge : ∑ e ∈ E, |a e.1 - a e.2| =
      t * edgeBoundary E S + ∑ e ∈ E, |a' e.1 - a' e.2| := by
    rw [edgeBoundary, card_eq_sum_ones, sum_filter, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    have h1 := (hEV e he).1
    have h2 := (hEV e he).2
    by_cases hx : e.1 ∈ S <;> by_cases hy : e.2 ∈ S
    · have e1 : a' e.1 - a' e.2 = a e.1 - a e.2 := by
        simp only [ha', ite_eq_left hx, ite_eq_left hy]
        ring
      rw [e1]
      simp [hx, hy]
    · have hy0 := hzero _ h2 hy
      have hxp := ha'0 e.1
      simp only [ha', ite_eq_left hx, ite_eq_right hy, hx, hy, not_false_eq_true, and_self, true_or,
        ite_true, Nat.cast_one, mul_one, hy0]
      simp only [ha', ite_eq_left hx] at hxp
      rw [sub_zero, sub_zero, abs_of_nonneg hxp, abs_of_pos (mem_filter.1 hx).2]
      ring
    · have hx0 := hzero _ h1 hx
      have hyp := ha'0 e.2
      simp only [ha', ite_eq_right hx, ite_eq_left hy, hx, hy, not_false_eq_true, and_self, or_true,
        ite_true, Nat.cast_one, mul_one, hx0]
      simp only [ha', ite_eq_left hy] at hyp
      rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hyp, abs_of_pos (mem_filter.1 hy).2]
      ring
    · simp only [ha', ite_eq_right hx, ite_eq_right hy, hx, hy, false_and, and_false, or_self,
        ite_false,
        Nat.cast_zero, mul_zero, zero_add]
  rw [hdeg, hedge, mul_add]
  have : φ * (t * vertexVolume E S) ≤ t * edgeBoundary E S := by
    calc φ * (t * vertexVolume E S) = t * (φ * vertexVolume E S) := by ring
      _ ≤ t * edgeBoundary E S := mul_le_mul_of_nonneg_left hc ht0.le
  linarith

theorem conductance_sq_le {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) {φ : ℝ} (hφ : 0 ≤ φ)
    (hcond : HasConductance V E φ) (h : Fin n → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (hvol : 2 * vertexVolume E (V.filter fun x => 0 < h x) ≤ vertexVolume E V) :
    φ ^ 2 / 2 * ∑ x ∈ V, (vertexDegree E x : ℝ) * h x ^ 2 ≤ ∑ e ∈ E, (h e.1 - h e.2) ^ 2 := by
  set D := ∑ x ∈ V, (vertexDegree E x : ℝ) * h x ^ 2 with hD
  set R := ∑ e ∈ E, (h e.1 - h e.2) ^ 2 with hR
  have hsupp : (V.filter fun x => 0 < h x ^ 2) = V.filter fun x => 0 < h x := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hp⟩
      refine ⟨hx, lt_of_le_of_ne (h0 x) fun he => ?_⟩
      rw [← he] at hp
      simp at hp
    · rintro ⟨hx, hp⟩
      exact ⟨hx, by positivity⟩
  have hA := coarea_le hloop hEV hφ hcond _ (fun x => h x ^ 2) (fun x => sq_nonneg _) rfl
    (by rw [hsupp]; exact hvol)
  have hD0 : 0 ≤ D := sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hR0 : 0 ≤ R := sum_nonneg fun e _ => sq_nonneg _
  have hcs : (∑ e ∈ E, |h e.1 ^ 2 - h e.2 ^ 2|) ^ 2 ≤
      R * ∑ e ∈ E, (h e.1 + h e.2) ^ 2 := by
    have e1 : ∀ e : Fin n × Fin n, |h e.1 ^ 2 - h e.2 ^ 2| = |h e.1 - h e.2| * (h e.1 + h e.2) :=
      fun e => by
        rw [show h e.1 ^ 2 - h e.2 ^ 2 = (h e.1 - h e.2) * (h e.1 + h e.2) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (h0 _) (h0 _))]
    simp only [e1]
    simpa [hR, sq_abs] using sum_mul_sq_le_sq_mul_sq E (fun e => |h e.1 - h e.2|)
      (fun e => h e.1 + h e.2)
  have hsum2 : ∑ e ∈ E, (h e.1 + h e.2) ^ 2 ≤ 2 * D := by
    rw [hD, sum_degree_mul hloop hEV, mul_sum]
    exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (h e.1 - h e.2)]
  have hφD : 0 ≤ φ * D := mul_nonneg hφ hD0
  have h3 : (φ * D) ^ 2 ≤ R * (2 * D) := by
    calc (φ * D) ^ 2 ≤ (∑ e ∈ E, |h e.1 ^ 2 - h e.2 ^ 2|) ^ 2 :=
          pow_le_pow_left₀ hφD hA 2
      _ ≤ R * ∑ e ∈ E, (h e.1 + h e.2) ^ 2 := hcs
      _ ≤ R * (2 * D) := mul_le_mul_of_nonneg_left hsum2 hR0
  rcases eq_or_lt_of_le hD0 with hz | hp
  · rw [← hz, mul_zero]
    exact hR0
  · nlinarith

theorem exists_volume_median (V : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (f : Fin n → ℝ) :
    ∃ m : ℝ, 2 * vertexVolume E (V.filter fun x => m < f x) ≤ vertexVolume E V ∧
      2 * vertexVolume E (V.filter fun x => f x < m) ≤ vertexVolume E V := by
  rcases V.eq_empty_or_nonempty with hV | hV
  · exact ⟨0, by simp [hV, vertexVolume], by simp [hV, vertexVolume]⟩
  set P : ℝ → Prop := fun t => vertexVolume E V ≤ 2 * vertexVolume E (V.filter fun x => f x ≤ t)
  have hsplit : ∀ t, vertexVolume E V = vertexVolume E (V.filter fun x => f x ≤ t) +
      vertexVolume E (V.filter fun x => t < f x) := fun t => by
    unfold vertexVolume
    rw [← sum_filter_add_sum_filter_not V (fun x => f x ≤ t)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp [not_le]
  set T := (V.image f).filter P with hT
  obtain ⟨x₁, hx₁V, hx₁max⟩ := V.exists_max_image f hV
  have hTn : T.Nonempty := by
    refine ⟨f x₁, mem_filter.2 ⟨mem_image_of_mem f hx₁V, ?_⟩⟩
    have : (V.filter fun x => f x ≤ f x₁) = V := filter_true_of_mem fun x hx => hx₁max x hx
    show vertexVolume E V ≤ 2 * vertexVolume E (V.filter fun x => f x ≤ f x₁)
    rw [this]
    omega
  set m := T.min' hTn
  have hmT := T.min'_mem hTn
  refine ⟨m, ?_, ?_⟩
  · have h1 := (mem_filter.1 hmT).2
    have h2 := hsplit m
    show 2 * vertexVolume E (V.filter fun x => m < f x) ≤ vertexVolume E V
    change vertexVolume E V ≤ 2 * vertexVolume E (V.filter fun x => f x ≤ m) at h1
    omega
  · by_contra hc
    push Not at hc
    set U := V.filter fun x => f x < m
    have hU : U.Nonempty := by
      rcases U.eq_empty_or_nonempty with h | h
      · rw [h] at hc
        simp [vertexVolume] at hc
      · exact h
    obtain ⟨x₂, hx₂U, hx₂max⟩ := U.exists_max_image f hU
    have hx₂ := mem_filter.1 hx₂U
    have heq : (V.filter fun x => f x ≤ f x₂) = U := by
      ext x
      simp only [mem_filter, U]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨hx, hle.trans_lt hx₂.2⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, hx₂max x (mem_filter.2 ⟨hx, hlt⟩)⟩
    have hmem : f x₂ ∈ T := by
      refine mem_filter.2 ⟨mem_image_of_mem f hx₂.1, ?_⟩
      show vertexVolume E V ≤ 2 * vertexVolume E (V.filter fun x => f x ≤ f x₂)
      rw [heq]
      omega
    have := T.min'_le _ hmem
    linarith [hx₂.2]

theorem sq_sub_ge_pos_neg (g : Fin n → ℝ) (x y : Fin n) :
    (max (g x) 0 - max (g y) 0) ^ 2 + (max (-g x) 0 - max (-g y) 0) ^ 2 ≤ (g x - g y) ^ 2 := by
  rcases le_total 0 (g x) with hx | hx <;> rcases le_total 0 (g y) with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left hx, max_eq_right hy, max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right hx, max_eq_left hy, max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_right hx, max_eq_right hy, max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith

theorem sum_sub_mean_sq_le (V : Finset (Fin n)) (g : Fin n → ℝ) (c : ℝ) :
    ∑ x ∈ V, (g x - (∑ y ∈ V, g y) / V.card) ^ 2 ≤ ∑ x ∈ V, (g x - c) ^ 2 := by
  rcases V.eq_empty_or_nonempty with hV | hV
  · simp [hV]
  set μ := (∑ y ∈ V, g y) / V.card with hμ
  have hc : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have h0 : ∑ x ∈ V, (g x - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hμ]
    field_simp
    ring
  have e : ∑ x ∈ V, (g x - c) ^ 2 =
      ∑ x ∈ V, (g x - μ) ^ 2 + 2 * (μ - c) * ∑ x ∈ V, (g x - μ) + V.card * (μ - c) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    have : (V.card : ℝ) * (μ - c) ^ 2 = ∑ _x ∈ V, (μ - c) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [e, h0]
  nlinarith [sq_nonneg (μ - c), (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)]

theorem cheeger_inequality {V : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) {φ : ℝ} (hφ : 0 ≤ φ)
    (hcond : HasConductance V E φ) {δ : ℝ} (hδ : ∀ x ∈ V, δ ≤ vertexDegree E x)
    (hδ0 : 0 ≤ δ) (g : Fin n → ℝ) :
    φ ^ 2 / 2 * δ * ∑ x ∈ V, (g x - (∑ y ∈ V, g y) / V.card) ^ 2 ≤
      ∑ e ∈ E, (g e.1 - g e.2) ^ 2 := by
  obtain ⟨m, hm1, hm2⟩ := exists_volume_median V E g
  set P : Fin n → ℝ := fun x => max (g x - m) 0 with hP
  set Q : Fin n → ℝ := fun x => max (-(g x - m)) 0 with hQ
  have hP0 : ∀ x, 0 ≤ P x := fun x => le_max_right _ _
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => le_max_right _ _
  have hPs : (V.filter fun x => 0 < P x) = V.filter fun x => m < g x := by
    ext x
    simp only [mem_filter, hP, lt_max_iff, lt_irrefl, or_false, sub_pos]
  have hQs : (V.filter fun x => 0 < Q x) = V.filter fun x => g x < m := by
    ext x
    simp only [mem_filter, hQ, lt_max_iff, lt_irrefl, or_false, neg_sub, sub_pos]
  have h1 := conductance_sq_le hloop hEV hφ hcond P hP0 (by rw [hPs]; exact hm1)
  have h2 := conductance_sq_le hloop hEV hφ hcond Q hQ0 (by rw [hQs]; exact hm2)
  have h3 : ∑ e ∈ E, (P e.1 - P e.2) ^ 2 + ∑ e ∈ E, (Q e.1 - Q e.2) ^ 2 ≤
      ∑ e ∈ E, (g e.1 - g e.2) ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have := sq_sub_ge_pos_neg (fun x => g x - m) e.1 e.2
    simp only [hP, hQ]
    linarith
  have h4 : ∀ x, P x ^ 2 + Q x ^ 2 = (g x - m) ^ 2 := fun x => by
    simp only [hP, hQ]
    rcases le_total 0 (g x - m) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have h5 : δ * ∑ x ∈ V, (g x - m) ^ 2 ≤ ∑ x ∈ V, (vertexDegree E x : ℝ) * (g x - m) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hδ x hx) (sq_nonneg _)
  have h6 : ∑ x ∈ V, (vertexDegree E x : ℝ) * (g x - m) ^ 2 =
      ∑ x ∈ V, (vertexDegree E x : ℝ) * P x ^ 2 + ∑ x ∈ V, (vertexDegree E x : ℝ) * Q x ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← h4 x]
    ring
  have h7 := sum_sub_mean_sq_le V g m
  have hk : 0 ≤ φ ^ 2 / 2 := by positivity
  calc φ ^ 2 / 2 * δ * ∑ x ∈ V, (g x - (∑ y ∈ V, g y) / V.card) ^ 2 ≤
        φ ^ 2 / 2 * (δ * ∑ x ∈ V, (g x - m) ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hδ0) hk
    _ ≤ φ ^ 2 / 2 * ∑ x ∈ V, (vertexDegree E x : ℝ) * (g x - m) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 hk
    _ ≤ _ := by
        rw [h6, mul_add]
        linarith

end

end B0173
