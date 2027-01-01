module

public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0199.Moment.Algebra Finset

theorem indicatorR_of {P : Prop} (h : P) : indicatorR P = 1 := by
  classical
  simp [indicatorR, h]

theorem indicatorR_of_not {P : Prop} (h : ¬ P) : indicatorR P = 0 := by
  classical
  simp [indicatorR, h]

theorem prod_elim_indicator {n : ℕ} {T : Type} (P : T → Prop) (f : Fin n → Option T) :
    ∏ i, (f i).elim (1 : ℝ) (fun t => indicatorR (P t)) =
      indicatorR (∀ i t, f i = some t → P t) := by
  by_cases h : ∀ i t, f i = some t → P t
  · rw [indicatorR_of h]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hf : f i with
    | none => rfl
    | some t => exact indicatorR_of (h i t hf)
  · rw [indicatorR_of_not h]
    push Not at h
    obtain ⟨i, t, hf, hP⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hf]
    exact indicatorR_of_not hP

theorem expansion_identity (hPT : PowerTruncation) (p : ℕ) (hp : 1 ≤ p) (d : ℕ) (T : Type)
    [Fintype T] (P : T → Prop) (B : Prop) (S : (Fin (d + 1) → Option T) → Prop)
    (hT : Fintype.card T ≤ p ^ d)
    (hn : Nat.card {t // P t} = 0 ∨ ∃ i ≤ d, Nat.card {t // P t} = p ^ i)
    (hS : ∀ f, S f ↔ B ∧ f ≠ (fun _ => none) ∧ ∀ i t, f i = some t → P t) :
    ∑ f : Fin (d + 1) → Option T,
        -(∏ i, (f i).elim (1 : ℝ) (fun _ => -(1 / (p : ℝ) ^ i.val))) * indicatorR (S f) =
      indicatorR (B ∧ ∃ t, P t) := by
  classical
  set n := Nat.card {t // P t} with hndef
  have hsum : (n : ℝ) = ∑ t, indicatorR (P t) := by
    rw [hndef, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [indicatorR]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨_, h2⟩ := hPT p hp d n hn
  have h3 := (h2 T P hT hsum).1
  have hpos : indicatorR (0 < n) = indicatorR (∃ t, P t) := by
    have : (0 < n) ↔ ∃ t, P t := by
      rw [hndef, Nat.card_pos_iff]
      constructor
      · rintro ⟨⟨t, ht⟩, _⟩
        exact ⟨t, ht⟩
      · rintro ⟨t, ht⟩
        exact ⟨⟨⟨t, ht⟩⟩, Finite.of_fintype _⟩
    by_cases h : ∃ t, P t
    · rw [indicatorR_of h, indicatorR_of (this.mpr h)]
    · rw [indicatorR_of_not h, indicatorR_of_not (fun h' => h (this.mp h'))]
  rw [hpos] at h3
  have hprod : ∀ f : Fin (d + 1) → Option T,
      ∏ i, (f i).elim (1 : ℝ) (fun _ => -(1 / (p : ℝ) ^ i.val)) *
          (f i).elim 1 (fun t => indicatorR (P t)) =
        (∏ i, (f i).elim (1 : ℝ) (fun _ => -(1 / (p : ℝ) ^ i.val))) *
          indicatorR (∀ i t, f i = some t → P t) := by
    intro f
    rw [Finset.prod_mul_distrib, prod_elim_indicator]
  simp only [hprod] at h3
  by_cases hB : B
  · have hS' : ∀ f, indicatorR (S f) = indicatorR (∀ i t, f i = some t → P t) -
        if f = (fun _ => none) then 1 else 0 := by
      intro f
      by_cases hf : f = (fun _ => none)
      · have : ¬ S f := fun h => ((hS f).mp h).2.1 hf
        rw [indicatorR_of_not this, ite_eq_left_of_eq_true _ _ (eq_true hf),
          indicatorR_of (fun i t h => by
          rw [hf] at h
          exact absurd h (by simp))]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
        by_cases hQ : ∀ i t, f i = some t → P t
        · rw [indicatorR_of ((hS f).mpr ⟨hB, hf, hQ⟩), indicatorR_of hQ]
          ring
        · rw [indicatorR_of_not (fun h => hQ ((hS f).mp h).2.2), indicatorR_of_not hQ]
          ring
    simp only [hS', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hnone : (∏ i : Fin (d + 1), ((fun _ => none : Fin (d + 1) → Option T) i).elim (1 : ℝ)
        (fun _ => -(1 / (p : ℝ) ^ i.val))) = 1 := Finset.prod_eq_one fun i _ => rfl
    rw [hnone]
    have hand : indicatorR (B ∧ ∃ t, P t) = indicatorR (∃ t, P t) := by
      by_cases h : ∃ t, P t
      · rw [indicatorR_of h, indicatorR_of ⟨hB, h⟩]
      · rw [indicatorR_of_not h, indicatorR_of_not fun h' => h h'.2]
    rw [hand, h3]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  · have h0 : ∀ f, indicatorR (S f) = 0 := fun f =>
      indicatorR_of_not fun h => hB ((hS f).mp h).1
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact (indicatorR_of_not fun h => hB h.1).symm

end B0199.Moment.Means
