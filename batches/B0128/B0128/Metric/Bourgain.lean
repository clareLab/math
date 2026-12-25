module

public import B0128.Statements.Main
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

variable {V : Type*} [DecidableEq V]

noncomputable def setDist (d : V → V → ℝ) (A : Finset V) (v : V) : ℝ :=
  if h : A.Nonempty then A.inf' h (d v) else 0

noncomputable def subsetWeight (T : Finset V) (p : ℝ) (A : Finset V) : ℝ :=
  p ^ A.card * (1 - p) ^ (T.card - A.card)

noncomputable def subsetMean (T : Finset V) (p : ℝ) (g : Finset V → ℝ) : ℝ :=
  ∑ A ∈ T.powerset, subsetWeight T p A * g A

section Weights

variable {T : Finset V} {p : ℝ}

omit [DecidableEq V] in
theorem subsetWeight_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset V) :
    0 ≤ subsetWeight T p A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

omit [DecidableEq V] in
theorem sum_subsetWeight (T : Finset V) (p : ℝ) : ∑ A ∈ T.powerset, subsetWeight T p A = 1 := by
  unfold subsetWeight
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

theorem sum_subsetWeight_disjoint {B : Finset V} (hB : B ⊆ T) :
    ∑ A ∈ T.powerset.filter (fun A => Disjoint A B), subsetWeight T p A = (1 - p) ^ B.card := by
  have hf : T.powerset.filter (fun A => Disjoint A B) = (T \ B).powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hf]
  have hc : (T \ B).card = T.card - B.card := Finset.card_sdiff_of_subset hB
  have hBT : B.card ≤ T.card := Finset.card_le_card hB
  have key : ∀ A ∈ (T \ B).powerset, subsetWeight T p A =
      (1 - p) ^ B.card * (p ^ A.card * (1 - p) ^ ((T \ B).card - A.card)) := by
    intro A hA
    have hA' : A.card ≤ (T \ B).card := Finset.card_le_card (Finset.mem_powerset.1 hA)
    unfold subsetWeight
    rw [show T.card - A.card = B.card + ((T \ B).card - A.card) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem sum_subsetWeight_event {B₁ B₂ : Finset V} (h₁ : B₁ ⊆ T) (h₂ : B₂ ⊆ T)
    (hd : Disjoint B₁ B₂) :
    ∑ A ∈ T.powerset.filter (fun A => Disjoint A B₁ ∧ ¬ Disjoint A B₂), subsetWeight T p A =
      (1 - p) ^ B₁.card - (1 - p) ^ (B₁.card + B₂.card) := by
  have e1 := sum_subsetWeight_disjoint (p := p) h₁
  have e2 := sum_subsetWeight_disjoint (p := p) (Finset.union_subset h₁ h₂)
  rw [Finset.card_union_of_disjoint hd] at e2
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun A => Disjoint A B₂), Finset.filter_filter,
    Finset.filter_filter] at e1
  have hf : T.powerset.filter (fun A => Disjoint A B₁ ∧ Disjoint A B₂) =
      T.powerset.filter (fun A => Disjoint A (B₁ ∪ B₂)) := by
    ext A
    simp only [Finset.mem_filter, Finset.disjoint_union_right]
  rw [hf, e2] at e1
  linarith

theorem one_sub_pow_mul_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m * (1 + m * p) ≤ 1 := by
  have h1 : 1 + m * p ≤ (1 + p) ^ m := one_add_mul_le_pow (by linarith) m
  have h2 : (1 - p) ^ m * (1 + p) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 - p) ^ m * (1 + m * p) ≤ (1 - p) ^ m * (1 + p) ^ m :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
    _ ≤ 1 := h2

theorem event_mass_ge {k m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ (k + 1)) (h₂ : 2 ^ k ≤ m₂) :
    (1 : ℝ) / 10 ≤ (1 - 1 / 2 ^ (k + 2)) ^ m₁ - (1 - 1 / 2 ^ (k + 2)) ^ (m₁ + m₂) := by
  set p : ℝ := 1 / 2 ^ (k + 2) with hp
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hpk : (2 : ℝ) ^ k * p = 1 / 4 := by
    rw [hp, pow_add, mul_one_div, ← div_div, div_self (by positivity)]
    norm_num
  have hp1 : p ≤ 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have hA : (1 : ℝ) / 2 ≤ (1 - p) ^ m₁ := by
    have hb := one_add_mul_le_pow (a := -p) (by linarith) m₁
    have hm : (m₁ : ℝ) ≤ 2 * 2 ^ k := by
      have : m₁ ≤ 2 ^ (k + 1) := h₁.le
      have : (m₁ : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast this
      rw [pow_succ] at this
      linarith
    have : (m₁ : ℝ) * p ≤ 1 / 2 := by nlinarith
    rw [← sub_eq_add_neg] at hb
    linarith [show (1 : ℝ) + m₁ * -p = 1 - m₁ * p by ring]
  have hB : (1 - p) ^ m₂ ≤ 4 / 5 := by
    have hmono : (1 - p) ^ m₂ ≤ (1 - p) ^ (2 ^ k) :=
      pow_le_pow_of_le_one hq0 (by linarith) h₂
    have hc := one_sub_pow_mul_le hp0 hp1 (2 ^ k)
    push_cast at hc
    rw [hpk] at hc
    have : (1 - p) ^ (2 ^ k) ≤ 4 / 5 := by nlinarith [pow_nonneg hq0 (2 ^ k)]
    linarith
  rw [pow_add]
  nlinarith [pow_nonneg hq0 m₂]

end Weights

section SetDist

variable {d : V → V → ℝ}

omit [DecidableEq V] in
theorem abs_setDist_sub_le (hnn : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (A : Finset V) (u w : V) :
    |setDist d A u - setDist d A w| ≤ d u w := by
  unfold setDist
  split_ifs with hA
  · have key : ∀ a b, A.inf' hA (d a) ≤ d a b + A.inf' hA (d b) := by
      intro a b
      obtain ⟨c, hc, hcb⟩ := Finset.exists_mem_eq_inf' hA (d b)
      rw [hcb]
      exact (Finset.inf'_le _ hc).trans (ht a b c)
    rw [abs_sub_le_iff]
    constructor
    · linarith [key u w]
    · linarith [key w u, hs u w]
  · simpa using hnn u w

end SetDist

section Radius

variable (d : V → V → ℝ) (T : Finset V)

noncomputable def radiusSet (z : V) (i : ℕ) : Finset ℝ :=
  (T.image (d z)).filter fun r => 2 ^ i ≤ (T.filter fun w => d z w ≤ r).card

noncomputable def radius (ρ : ℝ) (z : V) (i : ℕ) : ℝ :=
  if h : (radiusSet d T z i).Nonempty then (radiusSet d T z i).min' h else ρ

variable {d T}

omit [DecidableEq V] in
theorem card_ball_lt_of_empty {z : V} {i : ℕ} (hT : T.Nonempty)
    (h : ¬ (radiusSet d T z i).Nonempty) : T.card < 2 ^ i := by
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image T (d z) hT
  by_contra hc
  push Not at hc
  apply h
  refine ⟨d z w₀, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hw₀, ?_⟩⟩
  have : T.filter (fun w => d z w ≤ d z w₀) = T := Finset.filter_true_of_mem fun w hw => hmax w hw
  rw [this]
  exact hc

omit [DecidableEq V] in
theorem le_card_ball_radius {ρ : ℝ} {z : V} {i : ℕ} (h : radius d T ρ z i < ρ) :
    2 ^ i ≤ (T.filter fun w => d z w ≤ radius d T ρ z i).card := by
  unfold radius at h ⊢
  split_ifs at h ⊢ with hne
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  · exact absurd h (lt_irrefl _)

omit [DecidableEq V] in
theorem card_open_ball_radius_lt {ρ : ℝ} {z : V} {i : ℕ} (hT : T.Nonempty) :
    (T.filter fun w => d z w < radius d T ρ z i).card < 2 ^ i := by
  unfold radius
  split_ifs with hne
  · by_contra hc
    push Not at hc
    set a := (radiusSet d T z i).min' hne with ha
    have hO : (T.filter fun w => d z w < a).Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le (Nat.two_pow_pos i) hc
    obtain ⟨w₁, hw₁, hmax⟩ := Finset.exists_max_image _ (d z) hO
    have hw₁' := Finset.mem_filter.1 hw₁
    have hmem : d z w₁ ∈ radiusSet d T z i := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hw₁'.1, hc.trans ?_⟩
      refine Finset.card_le_card fun w hw => ?_
      have hw' := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hw'.1, hmax w hw⟩
    have := Finset.min'_le _ _ hmem
    linarith [hw₁'.2]
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) (card_ball_lt_of_empty hT hne)

omit [DecidableEq V] in
theorem radius_zero_le {ρ : ℝ} {z : V} (hz : z ∈ T) (h0 : d z z = 0) :
    radius d T ρ z 0 ≤ 0 := by
  have hmem : (0 : ℝ) ∈ radiusSet d T z 0 := by
    refine Finset.mem_filter.2 ⟨by rw [← h0]; exact Finset.mem_image_of_mem _ hz, ?_⟩
    rw [pow_zero]
    exact Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, h0.le⟩⟩
  unfold radius
  rw [dite_eq_left ⟨0, hmem⟩]
  exact Finset.min'_le _ _ hmem

omit [DecidableEq V] in
theorem radius_eq_of_card_lt {ρ : ℝ} {z : V} {i : ℕ} (h : T.card < 2 ^ i) :
    radius d T ρ z i = ρ := by
  unfold radius
  rw [dite_eq_right]
  rintro ⟨r, hr⟩
  have := (Finset.mem_filter.1 hr).2
  have := Finset.card_filter_le T fun w => d z w ≤ r
  omega

end Radius

section Lower

variable {d : V → V → ℝ}

theorem event_bound (_hnn : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) {T : Finset V} {z z' : V} {ρ r s : ℝ} {k : ℕ}
    (hzz : d z z' = 2 * ρ) (hsr : s < r) (hr : r ≤ ρ)
    (h₁ : (T.filter fun w => d z w < r).card < 2 ^ (k + 1))
    (h₂ : 2 ^ k ≤ (T.filter fun w => d z' w ≤ s).card) :
    (r - s) / 10 ≤ subsetMean T (1 / 2 ^ (k + 2)) fun A => |setDist d A z - setDist d A z'| := by
  set p : ℝ := 1 / 2 ^ (k + 2) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  set B₁ := T.filter fun w => d z w < r with hB₁
  set B₂ := T.filter fun w => d z' w ≤ s with hB₂
  have hdis : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have a1 := (Finset.mem_filter.1 hw1).2
    have a2 := (Finset.mem_filter.1 hw2).2
    have := ht z w z'
    rw [hs w z'] at this
    linarith
  have hmass := sum_subsetWeight_event (p := p) (Finset.filter_subset _ T)
    (Finset.filter_subset _ T) hdis
  have hge := event_mass_ge h₁ h₂
  rw [← hp, ← hmass] at hge
  have hevent : ∀ A ∈ T.powerset.filter (fun A => Disjoint A B₁ ∧ ¬ Disjoint A B₂),
      r - s ≤ |setDist d A z - setDist d A z'| := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨hAT, hA1, hA2⟩ := hA
    obtain ⟨a₀, ha₀A, ha₀B⟩ := Finset.not_disjoint_iff.1 hA2
    have hne : A.Nonempty := ⟨a₀, ha₀A⟩
    have hz : r ≤ setDist d A z := by
      unfold setDist
      rw [dite_eq_left hne]
      refine Finset.le_inf' _ _ fun a ha => ?_
      by_contra hlt
      push Not at hlt
      exact Finset.disjoint_left.1 hA1 ha (Finset.mem_filter.2 ⟨hAT ha, hlt⟩)
    have hz' : setDist d A z' ≤ s := by
      unfold setDist
      rw [dite_eq_left hne]
      exact (Finset.inf'_le _ ha₀A).trans (Finset.mem_filter.1 ha₀B).2
    rw [le_abs]
    left
    linarith
  have hsr' : 0 ≤ r - s := by linarith
  calc (r - s) / 10 = (r - s) * (1 / 10) := by ring
    _ ≤ (r - s) * ∑ A ∈ T.powerset.filter (fun A => Disjoint A B₁ ∧ ¬ Disjoint A B₂),
          subsetWeight T p A := mul_le_mul_of_nonneg_left hge hsr'
    _ = ∑ A ∈ T.powerset.filter (fun A => Disjoint A B₁ ∧ ¬ Disjoint A B₂),
          subsetWeight T p A * (r - s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => mul_comm _ _
    _ ≤ ∑ A ∈ T.powerset.filter (fun A => Disjoint A B₁ ∧ ¬ Disjoint A B₂),
          subsetWeight T p A * |setDist d A z - setDist d A z'| :=
        Finset.sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_left (hevent A hA) (subsetWeight_nonneg hp0 hp1 A)
    _ ≤ subsetMean T p fun A => |setDist d A z - setDist d A z'| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ =>
          mul_nonneg (subsetWeight_nonneg hp0 hp1 A) (abs_nonneg _)

omit [DecidableEq V] in
theorem subsetMean_nonneg {T : Finset V} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : Finset V → ℝ} (hg : ∀ A, 0 ≤ g A) : 0 ≤ subsetMean T p g :=
  Finset.sum_nonneg fun A _ => mul_nonneg (subsetWeight_nonneg hp0 hp1 A) (hg A)

theorem sum_subsetMean_ge (hnn : ∀ x y, 0 ≤ d x y) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z) {T : Finset V}
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    d x y / 20 ≤ ∑ k ∈ Finset.range (Nat.log 2 T.card + 1),
      subsetMean T (1 / 2 ^ (k + 2)) fun A => |setDist d A x - setDist d A y| := by
  have hT : T.Nonempty := ⟨x, hx⟩
  set ρ := d x y / 2 with hρ
  set q := Nat.log 2 T.card + 1 with hq
  let rad : ℕ → ℝ := fun i => min ρ (max (radius d T ρ x i) (radius d T ρ y i))
  have hclaim : ∀ k, (rad (k + 1) - rad k) / 10 ≤
      subsetMean T (1 / 2 ^ (k + 2)) fun A => |setDist d A x - setDist d A y| := by
    intro k
    have hp0 : (0 : ℝ) ≤ 1 / 2 ^ (k + 2) := by positivity
    have hp1 : (1 : ℝ) / 2 ^ (k + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    by_cases hlt : rad k < rad (k + 1)
    · have hrk : rad k < ρ := lt_of_lt_of_le hlt (min_le_left _ _)
      have hrk' : rad k = max (radius d T ρ x k) (radius d T ρ y k) := by
        simp only [rad] at hrk ⊢
        rcases min_cases ρ (max (radius d T ρ x k) (radius d T ρ y k)) with h | h
        · rw [h.1] at hrk
          exact absurd hrk (lt_irrefl _)
        · exact h.1
      have hmax : max (radius d T ρ x k) (radius d T ρ y k) < ρ := by rw [← hrk']; exact hrk
      have hxk : radius d T ρ x k < ρ := lt_of_le_of_lt (le_max_left _ _) hmax
      have hyk : radius d T ρ y k < ρ := lt_of_le_of_lt (le_max_right _ _) hmax
      have hbx : 2 ^ k ≤ (T.filter fun w => d x w ≤ rad k).card :=
        (le_card_ball_radius hxk).trans (Finset.card_le_card fun w hw => by
          have hw' := Finset.mem_filter.1 hw
          exact Finset.mem_filter.2 ⟨hw'.1, hw'.2.trans (by rw [hrk']; exact le_max_left _ _)⟩)
      have hby : 2 ^ k ≤ (T.filter fun w => d y w ≤ rad k).card :=
        (le_card_ball_radius hyk).trans (Finset.card_le_card fun w hw => by
          have hw' := Finset.mem_filter.1 hw
          exact Finset.mem_filter.2 ⟨hw'.1, hw'.2.trans (by rw [hrk']; exact le_max_right _ _)⟩)
      have hr1 : rad (k + 1) ≤ ρ := min_le_left _ _
      have hr2 : rad (k + 1) ≤ max (radius d T ρ x (k + 1)) (radius d T ρ y (k + 1)) :=
        min_le_right _ _
      rcases le_total (radius d T ρ y (k + 1)) (radius d T ρ x (k + 1)) with hxy | hxy
      · rw [max_eq_left hxy] at hr2
        have h₁ : (T.filter fun w => d x w < rad (k + 1)).card < 2 ^ (k + 1) :=
          lt_of_le_of_lt (Finset.card_le_card fun w hw => by
            have hw' := Finset.mem_filter.1 hw
            exact Finset.mem_filter.2 ⟨hw'.1, lt_of_lt_of_le hw'.2 hr2⟩)
            (card_open_ball_radius_lt hT)
        exact event_bound hnn hs ht (by rw [hρ]; ring) hlt hr1 h₁ hby
      · rw [max_eq_right hxy] at hr2
        have h₁ : (T.filter fun w => d y w < rad (k + 1)).card < 2 ^ (k + 1) :=
          lt_of_le_of_lt (Finset.card_le_card fun w hw => by
            have hw' := Finset.mem_filter.1 hw
            exact Finset.mem_filter.2 ⟨hw'.1, lt_of_lt_of_le hw'.2 hr2⟩)
            (card_open_ball_radius_lt hT)
        have hb := event_bound hnn hs ht (z := y) (z' := x) (by rw [hρ, hs]; ring) hlt hr1 h₁ hbx
        refine hb.trans (le_of_eq ?_)
        unfold subsetMean
        exact Finset.sum_congr rfl fun A _ => by beta_reduce; rw [abs_sub_comm]
    · push Not at hlt
      have : (rad (k + 1) - rad k) / 10 ≤ 0 := by linarith
      exact this.trans (subsetMean_nonneg hp0 hp1 fun A => abs_nonneg _)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range q) => hclaim k
  rw [← Finset.sum_div, Finset.sum_range_sub (fun i => rad i)] at hsum
  have hq' : rad q = ρ := by
    have h1 : T.card < 2 ^ q := Nat.lt_pow_succ_log_self one_lt_two _
    simp only [rad, radius_eq_of_card_lt h1, max_self, min_self]
  have h0' : rad 0 ≤ 0 :=
    (min_le_right _ _).trans (max_le (radius_zero_le hx (h0 x)) (radius_zero_le hy (h0 y)))
  rw [hq'] at hsum
  have : d x y / 20 ≤ (ρ - rad 0) / 10 := by
    rw [hρ]
    linarith
  linarith

end Lower

end B0128
