module

public import B0167.Statements.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {ι κ : Type}

theorem sum_abs_sub_le_two {S : Finset ι} {P Q : ι → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x ∈ S, P x = 1) (hQ1 : ∑ x ∈ S, Q x = 1) : ∑ x ∈ S, |P x - Q x| ≤ 2 := by
  calc ∑ x ∈ S, |P x - Q x| ≤ ∑ x ∈ S, (P x + Q x) :=
        Finset.sum_le_sum fun x _ => by
          rw [abs_le]
          constructor <;> linarith [hP x, hQ x]
    _ = 2 := by rw [Finset.sum_add_distrib, hP1, hQ1]; norm_num

theorem abs_sum_mul_sub_le {E : Finset ι} {S : Finset κ} (π : ι → ι → ℝ)
    (hπ : ∀ r s, 0 ≤ π r s) (P Q : ι → κ → ℝ) :
    ∑ y ∈ S, |∑ r ∈ E, ∑ s ∈ E, π r s * (P r y - Q s y)| ≤
      ∑ r ∈ E, ∑ s ∈ E, π r s * ∑ y ∈ S, |P r y - Q s y| := by
  calc ∑ y ∈ S, |∑ r ∈ E, ∑ s ∈ E, π r s * (P r y - Q s y)|
      ≤ ∑ y ∈ S, ∑ r ∈ E, ∑ s ∈ E, π r s * |P r y - Q s y| := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul, abs_of_nonneg (hπ r s)]
    _ = ∑ r ∈ E, ∑ s ∈ E, π r s * ∑ y ∈ S, |P r y - Q s y| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]

theorem sum_abs_mixture_le {E : Finset ι} {S : Finset κ} {p q : ι → ℝ} (hp : ∀ r, 0 ≤ p r)
    (hq : ∀ r, 0 ≤ q r) (hp1 : ∑ r ∈ E, p r = 1) (hq1 : ∑ r ∈ E, q r = 1)
    (P Q : ι → κ → ℝ) {a b : ℝ} (hdiag : ∀ r ∈ E, ∑ y ∈ S, |P r y - Q r y| ≤ a)
    (hoff : ∀ r ∈ E, ∀ s ∈ E, r ≠ s → ∑ y ∈ S, |P r y - Q s y| ≤ b) :
    ∑ y ∈ S, |∑ r ∈ E, p r * P r y - ∑ s ∈ E, q s * Q s y| ≤
      a * ∑ r ∈ E, min (p r) (q r) + b * (1 - ∑ r ∈ E, min (p r) (q r)) := by
  set m : ι → ℝ := fun r => min (p r) (q r) with hm
  set δ := ∑ r ∈ E, m r with hδ
  have hm0 : ∀ r, 0 ≤ m r := fun r => le_min (hp r) (hq r)
  have hpm : ∀ r, 0 ≤ p r - m r := fun r => sub_nonneg.2 (min_le_left _ _)
  have hqm : ∀ r, 0 ≤ q r - m r := fun r => sub_nonneg.2 (min_le_right _ _)
  have hθp : ∑ r ∈ E, (p r - m r) = 1 - δ := by rw [Finset.sum_sub_distrib, hp1]
  have hθq : ∑ r ∈ E, (q r - m r) = 1 - δ := by rw [Finset.sum_sub_distrib, hq1]
  have hprod : ∀ r, (p r - m r) * (q r - m r) = 0 := by
    intro r
    rcases le_total (p r) (q r) with h | h
    · have : m r = p r := min_eq_left h
      rw [this, sub_self, zero_mul]
    · have : m r = q r := min_eq_right h
      rw [this, sub_self, mul_zero]
  set D : κ → ℝ := fun y => ∑ r ∈ E, m r * (P r y - Q r y) with hD
  set B : κ → ℝ := fun y => ∑ r ∈ E, (p r - m r) * P r y - ∑ s ∈ E, (q s - m s) * Q s y
    with hB
  have hsplit : ∀ y, ∑ r ∈ E, p r * P r y - ∑ s ∈ E, q s * Q s y = D y + B y := by
    intro y
    simp only [hD, hB, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hDle : ∑ y ∈ S, |D y| ≤ a * δ := by
    calc ∑ y ∈ S, |D y| ≤ ∑ y ∈ S, ∑ r ∈ E, m r * |P r y - Q r y| :=
          Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ => by rw [abs_mul, abs_of_nonneg (hm0 r)])
      _ = ∑ r ∈ E, m r * ∑ y ∈ S, |P r y - Q r y| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r ∈ E, m r * a :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hdiag r hr) (hm0 r)
      _ = a * δ := by rw [← Finset.sum_mul, mul_comm]
  have hθnn : 0 ≤ 1 - δ := by
    rw [← hθp]
    exact Finset.sum_nonneg fun r _ => hpm r
  have hBle : ∑ y ∈ S, |B y| ≤ b * (1 - δ) := by
    rcases hθnn.eq_or_lt with h0 | hθ
    · have hp0 : ∀ r ∈ E, p r - m r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hpm r).1 (hθp.trans h0.symm)
      have hq0 : ∀ r ∈ E, q r - m r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hqm r).1 (hθq.trans h0.symm)
      have hB0 : ∀ y, B y = 0 := by
        intro y
        simp only [hB]
        rw [Finset.sum_eq_zero fun r hr => by rw [hp0 r hr, zero_mul],
          Finset.sum_eq_zero fun r hr => by rw [hq0 r hr, zero_mul], sub_zero]
      rw [← h0, mul_zero]
      exact (Finset.sum_eq_zero fun y _ => by rw [hB0 y, abs_zero]).le
    · set θ := 1 - δ with hθdef
      set π : ι → ι → ℝ := fun r s => (p r - m r) * (q s - m s) / θ with hπ
      have hπ0 : ∀ r s, 0 ≤ π r s := fun r s => div_nonneg (mul_nonneg (hpm r) (hqm s)) hθ.le
      have hrow : ∀ r, ∑ s ∈ E, π r s = p r - m r := by
        intro r
        simp only [hπ]
        rw [← Finset.sum_div, ← Finset.mul_sum, hθq, mul_div_cancel_right₀ _ hθ.ne']
      have hcol : ∀ s, ∑ r ∈ E, π r s = q s - m s := by
        intro s
        simp only [hπ]
        rw [← Finset.sum_div, ← Finset.sum_mul, hθp, mul_div_cancel_left₀ _ hθ.ne']
      have hBeq : ∀ y, B y = ∑ r ∈ E, ∑ s ∈ E, π r s * (P r y - Q s y) := by
        intro y
        have h1 : ∑ r ∈ E, ∑ s ∈ E, π r s * P r y = ∑ r ∈ E, (p r - m r) * P r y :=
          Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, hrow r]
        have h2 : ∑ r ∈ E, ∑ s ∈ E, π r s * Q s y = ∑ s ∈ E, (q s - m s) * Q s y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, hcol s]
        simp only [hB, mul_sub, Finset.sum_sub_distrib, h1, h2]
      have htot : ∑ r ∈ E, ∑ s ∈ E, π r s = θ := by
        rw [Finset.sum_congr rfl fun r _ => hrow r, hθp]
      calc ∑ y ∈ S, |B y| = ∑ y ∈ S, |∑ r ∈ E, ∑ s ∈ E, π r s * (P r y - Q s y)| :=
            Finset.sum_congr rfl fun y _ => by rw [hBeq y]
        _ ≤ ∑ r ∈ E, ∑ s ∈ E, π r s * ∑ y ∈ S, |P r y - Q s y| :=
            abs_sum_mul_sub_le π hπ0 P Q
        _ ≤ ∑ r ∈ E, ∑ s ∈ E, π r s * b := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
            by_cases hrs : r = s
            · have : π r s = 0 := by
                simp only [hπ]
                rw [← hrs, hprod r, zero_div]
              rw [this, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hoff r hr s hs hrs) (hπ0 r s)
        _ = b * θ := by
            rw [← htot, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  calc ∑ y ∈ S, |∑ r ∈ E, p r * P r y - ∑ s ∈ E, q s * Q s y|
      ≤ ∑ y ∈ S, (|D y| + |B y|) :=
        Finset.sum_le_sum fun y _ => by rw [hsplit y]; exact abs_add_le _ _
    _ ≤ a * δ + b * (1 - δ) := by rw [Finset.sum_add_distrib]; linarith

theorem one_le_mul_sum_min {E : Finset ι} {p q : ι → ℝ} {L : ℝ} (hp1 : ∑ r ∈ E, p r = 1)
    (hpE : ∀ r ∈ E, 1 ≤ E.card * L * p r) (hqE : ∀ r ∈ E, 1 ≤ E.card * L * q r) :
    1 ≤ L * ∑ r ∈ E, min (p r) (q r) := by
  have hne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hp1
    exact zero_ne_one hp1
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hne.card_pos
  have hterm : ∀ r ∈ E, 1 / (E.card : ℝ) ≤ L * min (p r) (q r) := by
    intro r hr
    rw [div_le_iff₀ hc]
    rcases le_total (p r) (q r) with h | h
    · rw [min_eq_left h]
      linarith [hpE r hr]
    · rw [min_eq_right h]
      linarith [hqE r hr]
  calc (1 : ℝ) = ∑ r ∈ E, 1 / (E.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc.ne']
    _ ≤ ∑ r ∈ E, L * min (p r) (q r) := Finset.sum_le_sum hterm
    _ = L * ∑ r ∈ E, min (p r) (q r) := (Finset.mul_sum _ _ _).symm

end

end B0167
