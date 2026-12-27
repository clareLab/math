module

public import B0154.Sampling.InducedMatchings
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {X α β : Type} [Fintype X] [Fintype α] [Fintype β]

def restrictedMass (p : X → α → β → ℝ) (good : X → α → β → Prop) (u : X) : ℝ :=
  ∑ a, ∑ b, if good u a b then p u a b else 0

def overlapMass (p : X → α → β → ℝ) (good : X → α → β → Prop) (LA : α → X → Prop)
    (LB : β → X → Prop) (u u' : X) : ℝ :=
  ∑ a, ∑ b, (if good u a b then p u a b else 0) * (if LA a u' ∧ LB b u' then 1 else 0)

def isolatedWeight {m : ℕ} (p : X → α → β → ℝ) (good : X → α → β → Prop) (LA : α → X → Prop)
    (LB : β → X → Prop) (x : Fin m → X) (k : Fin m) (a : α) (b : β) : ℝ :=
  if good (x k) a b ∧ ∀ k' ∈ univ.erase k, ¬(LA a (x k') ∧ LB b (x k')) then p (x k) a b else 0

def isolatedMass {m : ℕ} (p : X → α → β → ℝ) (good : X → α → β → Prop) (LA : α → X → Prop)
    (LB : β → X → Prop) (x : Fin m → X) (k : Fin m) : ℝ :=
  ∑ a, ∑ b, isolatedWeight p good LA LB x k a b

omit [Fintype X] in
theorem restrictedMass_nonneg {p : X → α → β → ℝ} (hp : ∀ u a b, 0 ≤ p u a b)
    (good : X → α → β → Prop) (u : X) : 0 ≤ restrictedMass p good u :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by
    split_ifs
    exacts [hp u a b, le_rfl]

omit [Fintype X] in
theorem restrictedMass_le {p : X → α → β → ℝ} (hp : ∀ u a b, 0 ≤ p u a b)
    (good : X → α → β → Prop) (u : X) : restrictedMass p good u ≤ ∑ a, ∑ b, p u a b :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => by
    split_ifs
    exacts [le_rfl, hp u a b]

omit [Fintype X] in
theorem exists_of_restrictedMass_pos {p : X → α → β → ℝ} {good : X → α → β → Prop} {u : X}
    (h : 0 < restrictedMass p good u) : ∃ a b, good u a b := by
  by_contra hc
  push Not at hc
  have : restrictedMass p good u = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (hc a b)
  linarith

omit [Fintype X] [Fintype α] [Fintype β] in
theorem isolatedWeight_nonneg {m : ℕ} {p : X → α → β → ℝ} (hp : ∀ u a b, 0 ≤ p u a b)
    (good : X → α → β → Prop) (LA : α → X → Prop) (LB : β → X → Prop) (x : Fin m → X)
    (k : Fin m) (a : α) (b : β) : 0 ≤ isolatedWeight p good LA LB x k a b := by
  unfold isolatedWeight
  split_ifs
  exacts [hp _ a b, le_rfl]

omit [Fintype X] [Fintype α] [Fintype β] in
theorem isolatedWeight_le {m : ℕ} {p : X → α → β → ℝ} (hp : ∀ u a b, 0 ≤ p u a b)
    (good : X → α → β → Prop) (LA : α → X → Prop) (LB : β → X → Prop) (x : Fin m → X)
    (k : Fin m) (a : α) (b : β) : isolatedWeight p good LA LB x k a b ≤ p (x k) a b := by
  unfold isolatedWeight
  split_ifs
  exacts [le_rfl, hp _ a b]

theorem exists_level_set (μv : X → ℝ) (g : X → ℝ) (hg : ∀ u, 0 ≤ g u) (ℓ : X → ℝ) {t β₂ : ℝ}
    (ht : 0 < t) {n : ℕ} (hn : 0 < n) (hℓ : ∀ u, 0 < g u → 0 ≤ ℓ u ∧ ℓ u < n * t)
    (hβ : β₂ ≤ ∑ u, μv u * g u) :
    ∃ W : Finset X, (∀ u ∈ W, 0 < g u) ∧ (∀ u ∈ W, ∀ u' ∈ W, ℓ u < ℓ u' + t) ∧
      β₂ / n ≤ ∑ u ∈ W, μv u * g u := by
  set s := univ.filter fun u => 0 < g u with hsdef
  have hs : ∑ u, μv u * g u = ∑ u ∈ s, μv u * g u := by
    symm
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    have hu' : ¬0 < g u := fun h => hu (mem_filter.2 ⟨mem_univ u, h⟩)
    rw [le_antisymm (not_lt.1 hu') (hg u), mul_zero]
  have hf : ∀ u ∈ s, ⌊ℓ u / t⌋₊ ∈ range n := by
    intro u hu
    obtain ⟨h0, h1⟩ := hℓ u (mem_filter.1 hu).2
    rw [mem_range, Nat.floor_lt (div_nonneg h0 ht.le), div_lt_iff₀ ht]
    exact h1
  have hne : (range n).Nonempty := nonempty_range_iff.2 hn.ne'
  have hb : (range n).card • (β₂ / n) ≤ ∑ u ∈ s, μv u * g u := by
    rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), ← hs]
    exact hβ
  obtain ⟨j, -, hj⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf hne hb
  refine ⟨s.filter fun u => ⌊ℓ u / t⌋₊ = j, ?_, ?_, hj⟩
  · intro u hu
    exact (mem_filter.1 (mem_filter.1 hu).1).2
  · intro u hu u' hu'
    have e := (mem_filter.1 hu).2
    have e' := (mem_filter.1 hu').2
    obtain ⟨h0', -⟩ := hℓ u' (mem_filter.1 (mem_filter.1 hu').1).2
    have a1 := Nat.lt_floor_add_one (ℓ u / t)
    have a2 := Nat.floor_le (div_nonneg h0' ht.le)
    rw [e] at a1
    rw [e'] at a2
    have key : ℓ u / t - ℓ u' / t < 1 := by linarith
    have h3 := mul_lt_mul_of_pos_right key ht
    rw [sub_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne', one_mul] at h3
    linarith

theorem sub_sum_ite_le {ι : Type} (s : Finset ι) (P : Prop) (Q : ι → Prop) [Decidable P]
    [∀ i, Decidable (Q i)] [Decidable (P ∧ ∀ i ∈ s, ¬Q i)] {r : ℝ} (hr : 0 ≤ r) :
    (if P then r else 0) - ∑ i ∈ s, (if P then r else 0) * (if Q i then 1 else 0) ≤
      if P ∧ ∀ i ∈ s, ¬Q i then r else 0 := by
  by_cases hP : P
  · by_cases hQ : ∀ i ∈ s, ¬Q i
    · rw [ite_eq_left hP, ite_eq_left ⟨hP, hQ⟩]
      have : ∑ i ∈ s, r * (if Q i then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun i hi => by rw [ite_eq_right (hQ i hi), mul_zero]
      rw [this, sub_zero]
    · push Not at hQ
      obtain ⟨i, hi, hq⟩ := hQ
      rw [ite_eq_left hP, ite_eq_right (fun h : P ∧ ∀ i ∈ s, ¬Q i => h.2 i hi hq)]
      have := single_le_sum (f := fun i => r * (if Q i then (1 : ℝ) else 0))
        (fun j _ => mul_nonneg hr (by split_ifs <;> norm_num)) hi
      simp only [ite_eq_left hq, mul_one] at this
      linarith
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1)]
    simp

theorem sum_sum_sum_comm {ι : Type} (s : Finset ι) (f : ι → α → β → ℝ) :
    ∑ i ∈ s, ∑ a, ∑ b, f i a b = ∑ a, ∑ b, ∑ i ∈ s, f i a b := by
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

omit [Fintype X] in
theorem restrictedMass_sub_le_isolatedMass {m : ℕ} {p : X → α → β → ℝ}
    (hp : ∀ u a b, 0 ≤ p u a b) (good : X → α → β → Prop) (LA : α → X → Prop)
    (LB : β → X → Prop) (x : Fin m → X) (k : Fin m) :
    restrictedMass p good (x k) - ∑ k' ∈ univ.erase k, overlapMass p good LA LB (x k) (x k') ≤
      isolatedMass p good LA LB x k := by
  unfold overlapMass isolatedMass isolatedWeight
  rw [sum_sum_sum_comm, restrictedMass, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun b _ => by
    convert sub_sum_ite_le (univ.erase k) (good (x k) a b)
      (fun k' => LA a (x k') ∧ LB b (x k')) (hp _ a b)

set_option maxHeartbeats 1000000 in
theorem hasInducedMatchings_of_candidates (μv : X → ℝ) (hμv : ∀ u, 0 ≤ μv u)
    (hμv1 : ∑ u, μv u ≤ 1) (p : X → α → β → ℝ) (hp : ∀ u a b, 0 ≤ p u a b)
    (hp1 : ∀ u, ∑ a, ∑ b, p u a b ≤ 1) (good : X → α → β → Prop) (πA : α → ℝ) (πB : β → ℝ)
    (hA : ∀ a, 0 ≤ πA a) (hA1 : ∑ a, πA a = 1) (hB : ∀ b, 0 ≤ πB b) (hB1 : ∑ b, πB b = 1)
    (LA : α → X → Prop) (LB : β → X → Prop) (ℓ : X → ℝ) (ρ : α → β → X → ℝ)
    (hρ : ∀ a b u, 0 ≤ ρ a b u) (hρ1 : ∀ a b, ∑ u, ρ a b u ≤ 1) {B₀ K D t β₂ : ℝ} {n m : ℕ}
    (hK : 1 ≤ K) (hD : 0 ≤ D) (ht : 0 < t) (hβ₂ : 0 < β₂) (hn : 0 < n) (hm : 0 < m)
    (h1 : ∀ u a b, good u a b → LA a u ∧ LB b u)
    (h2a : ∀ u a b, good u a b → ∑ b', p u a b' ≤ exp B₀ * πA a)
    (h2b : ∀ u a b, good u a b → ∑ a', p u a' b ≤ exp B₀ * πB b)
    (h3 : ∀ u a b, good u a b → p u a b ≤ K * (πA a * πB b))
    (h4 : ∀ u a b, good u a b → 0 ≤ ℓ u ∧ ℓ u < n * t)
    (h5 : ∀ u a b, good u a b → ∀ u', (∃ a' b', good u' a' b') → ℓ u < ℓ u' + t →
      LA a u' → LB b u' → μv u' ≤ D * ρ a b u')
    (h6 : β₂ ≤ ∑ u, μv u * restrictedMass p good u)
    (hmD : ((m : ℝ) - 1) * (2 / (β₂ / n) * D) ≤ β₂ / n / 4) :
    HasInducedMatchings (Fin ⌈K⌉₊) (Fin ⌈K⌉₊)
      ((β₂ / n / 8) ^ 2 / (16 * (exp B₀ + exp (2 * B₀))) / 2 * (m * (β₂ / n) / 8))
      ((β₂ / n / 8) ^ 2 / (16 * (exp B₀ + exp (2 * B₀))) / 2 * ⌈K⌉₊) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set β' := β₂ / n with hβ'def
  have hβ' : 0 < β' := div_pos hβ₂ hn'
  set g := restrictedMass p good with hgdef
  have hg0 : ∀ u, 0 ≤ g u := restrictedMass_nonneg hp good
  have hg1 : ∀ u, g u ≤ 1 := fun u => (restrictedMass_le hp good u).trans (hp1 u)
  obtain ⟨W, hW1, hW2, hW3⟩ := exists_level_set μv g hg0 ℓ ht hn
    (fun u hu => by
      obtain ⟨a, b, h⟩ := exists_of_restrictedMass_pos hu
      exact h4 u a b h) h6
  set S := W.filter fun u => β' / 2 ≤ g u with hSdef
  set MS := ∑ u ∈ S, μv u with hMSdef
  have hMS : β' / 2 ≤ MS := by
    have e := sum_filter_add_sum_filter_not W (fun u => β' / 2 ≤ g u) (fun u => μv u * g u)
    have i1 : ∑ u ∈ S, μv u * g u ≤ MS :=
      sum_le_sum fun u _ => mul_le_of_le_one_right (hμv u) (hg1 u)
    have i2 : ∑ u ∈ W.filter (fun u => ¬β' / 2 ≤ g u), μv u * g u ≤
        (∑ u ∈ W.filter (fun u => ¬β' / 2 ≤ g u), μv u) * (β' / 2) := by
      rw [sum_mul]
      exact sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (mem_filter.1 hu).2)) (hμv u)
    have i3 : ∑ u ∈ W.filter (fun u => ¬β' / 2 ≤ g u), μv u ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hμv u).trans hμv1
    have i4 : (∑ u ∈ W.filter (fun u => ¬β' / 2 ≤ g u), μv u) * (β' / 2) ≤ β' / 2 :=
      mul_le_of_le_one_left (by linarith) i3
    linarith
  have hMS0 : 0 < MS := by linarith
  set ν : X → ℝ := fun u => if u ∈ S then μv u / MS else 0 with hνdef
  have hν0 : ∀ u, 0 ≤ ν u := fun u => by
    simp only [hνdef]
    split_ifs
    exacts [div_nonneg (hμv u) hMS0.le, le_rfl]
  have hν1 : ∑ u, ν u = 1 := by
    simp only [hνdef]
    rw [sum_ite_mem univ S, univ_inter, ← sum_div, div_self hMS0.ne']
  have hνg : β' / 2 ≤ ∑ u, ν u * g u := by
    have hpt : ∀ u, ν u * (β' / 2) ≤ ν u * g u := fun u => by
      by_cases hu : u ∈ S
      · exact mul_le_mul_of_nonneg_left (mem_filter.1 hu).2 (hν0 u)
      · simp only [hνdef, ite_eq_right hu, zero_mul, le_refl]
    calc β' / 2 = ∑ u, ν u * (β' / 2) := by rw [← sum_mul, hν1, one_mul]
      _ ≤ _ := sum_le_sum fun u _ => hpt u
  have hνg1 : ∑ u, ν u * g u ≤ 1 :=
    (sum_le_sum fun u _ => mul_le_of_le_one_right (hν0 u) (hg1 u)).trans hν1.le
  have hΨ : ∀ u a b, u ∈ S → good u a b →
      ∑ u', ν u' * (if LA a u' ∧ LB b u' then 1 else 0) ≤ 2 / β' * D := by
    intro u a b hu hgood
    have huW := (mem_filter.1 hu).1
    have hpt : ∀ u', ν u' * (if LA a u' ∧ LB b u' then (1 : ℝ) else 0) ≤ D * ρ a b u' / MS := by
      intro u'
      have hnn : 0 ≤ D * ρ a b u' / MS := div_nonneg (mul_nonneg hD (hρ a b u')) hMS0.le
      by_cases hu' : u' ∈ S
      · by_cases hL : LA a u' ∧ LB b u'
        · rw [ite_eq_left hL, mul_one]
          simp only [hνdef, ite_eq_left hu']
          have hu'W := (mem_filter.1 hu').1
          exact (div_le_div_iff_of_pos_right hMS0).2 (h5 u a b hgood u'
            (exists_of_restrictedMass_pos (hW1 u' hu'W)) (hW2 u huW u' hu'W) hL.1 hL.2)
        · rw [ite_eq_right hL, mul_zero]
          exact hnn
      · simp only [hνdef, ite_eq_right hu', zero_mul]
        exact hnn
    have hq : 1 ≤ 2 / β' * MS := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ']
      linarith
    calc ∑ u', ν u' * (if LA a u' ∧ LB b u' then (1 : ℝ) else 0)
        ≤ ∑ u', D * ρ a b u' / MS := sum_le_sum fun u' _ => hpt u'
      _ = D * (∑ u', ρ a b u') / MS := by rw [← sum_div, ← mul_sum]
      _ ≤ D * 1 / MS := (div_le_div_iff_of_pos_right hMS0).2
          (mul_le_mul_of_nonneg_left (hρ1 a b) hD)
      _ ≤ 2 / β' * D := by
          rw [mul_one, div_le_iff₀ hMS0]
          nlinarith [mul_le_mul_of_nonneg_left hq hD]
  have hcross : ∀ k k' : Fin m, k ≠ k' →
      ∑ x : Fin m → X, piWeight ν x * overlapMass p good LA LB (x k) (x k') ≤ 2 / β' * D := by
    intro k k' hk
    have e : ∑ x : Fin m → X, piWeight ν x * overlapMass p good LA LB (x k) (x k') =
        ∑ a, ∑ b, ∑ x : Fin m → X, piWeight ν x * ((if good (x k) a b then p (x k) a b else 0) *
          (if LA a (x k') ∧ LB b (x k') then 1 else 0)) := by
      unfold overlapMass
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    have e' : ∑ a, ∑ b, ∑ x : Fin m → X, piWeight ν x *
        ((if good (x k) a b then p (x k) a b else 0) *
          (if LA a (x k') ∧ LB b (x k') then 1 else 0)) =
        ∑ a, ∑ b, (∑ u, ν u * (if good u a b then p u a b else 0)) *
          ∑ u, ν u * (if LA a u ∧ LB b u then 1 else 0) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_piWeight_mul_apply_mul_apply hν1 hk (fun u => if good u a b then p u a b else 0)
          (fun u => if LA a u ∧ LB b u then 1 else 0)
    rw [e, e']
    have hab : ∀ a b, (∑ u, ν u * (if good u a b then p u a b else 0)) *
        ∑ u, ν u * (if LA a u ∧ LB b u then 1 else 0) ≤
          (∑ u, ν u * (if good u a b then p u a b else 0)) * (2 / β' * D) := by
      intro a b
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun u _ => ?_
      by_cases h : u ∈ S ∧ good u a b
      · refine mul_le_mul_of_nonneg_left (hΨ u a b h.1 h.2) (mul_nonneg (hν0 u) ?_)
        rw [ite_eq_left h.2]
        exact hp u a b
      · have h0 : ν u * (if good u a b then p u a b else 0) = 0 := by
          by_cases hu : u ∈ S
          · have hg' : ¬good u a b := fun hg => h ⟨hu, hg⟩
            rw [ite_eq_right hg', mul_zero]
          · simp only [hνdef, ite_eq_right hu, zero_mul]
        rw [h0, zero_mul, zero_mul]
    have hswap : ∑ a, ∑ b, ∑ u, ν u * (if good u a b then p u a b else 0) =
        ∑ u, ν u * g u := by
      simp only [hgdef, restrictedMass, mul_sum]
      symm
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    calc ∑ a, ∑ b, (∑ u, ν u * (if good u a b then p u a b else 0)) *
          ∑ u, ν u * (if LA a u ∧ LB b u then 1 else 0)
        ≤ ∑ a, ∑ b, (∑ u, ν u * (if good u a b then p u a b else 0)) * (2 / β' * D) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hab a b
      _ = (∑ u, ν u * g u) * (2 / β' * D) := by
          rw [← hswap, sum_mul]
          exact sum_congr rfl fun a _ => by rw [sum_mul]
      _ ≤ 2 / β' * D :=
          mul_le_of_le_one_left (mul_nonneg (div_nonneg zero_le_two hβ'.le) hD) hνg1
  have hqk : ∀ k : Fin m, β' / 4 ≤
      ∑ x : Fin m → X, piWeight ν x * isolatedMass p good LA LB x k := by
    intro k
    have e1 : ∑ x : Fin m → X, piWeight ν x * g (x k) = ∑ u, ν u * g u :=
      sum_piWeight_mul_apply hν1 k g
    have e2 : ∑ k' ∈ univ.erase k, ∑ x : Fin m → X,
        piWeight ν x * overlapMass p good LA LB (x k) (x k') ≤
          ∑ k' ∈ univ.erase k, 2 / β' * D :=
      sum_le_sum fun k' hk' => hcross k k' (ne_of_mem_erase hk').symm
    have e3 : ∑ k' ∈ univ.erase k, 2 / β' * D = ((m : ℝ) - 1) * (2 / β' * D) := by
      rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
    have e4 : ∑ x : Fin m → X, piWeight ν x *
        (g (x k) - ∑ k' ∈ univ.erase k, overlapMass p good LA LB (x k) (x k')) =
          ∑ x : Fin m → X, piWeight ν x * g (x k) - ∑ k' ∈ univ.erase k,
            ∑ x : Fin m → X, piWeight ν x * overlapMass p good LA LB (x k) (x k') := by
      simp only [mul_sub, sum_sub_distrib]
      congr 1
      simp only [mul_sum]
      exact sum_comm
    have e5 : ∑ x : Fin m → X, piWeight ν x *
        (g (x k) - ∑ k' ∈ univ.erase k, overlapMass p good LA LB (x k) (x k')) ≤
          ∑ x : Fin m → X, piWeight ν x * isolatedMass p good LA LB x k :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (restrictedMass_sub_le_isolatedMass hp good LA LB x k) (piWeight_nonneg hν0 x)
    linarith
  have hiso0 : ∀ (x : Fin m → X) k, 0 ≤ isolatedMass p good LA LB x k := fun x k =>
    sum_nonneg fun a _ => sum_nonneg fun b _ => isolatedWeight_nonneg hp good LA LB x k a b
  have hiso1 : ∀ (x : Fin m → X) k, isolatedMass p good LA LB x k ≤ 1 := fun x k =>
    (sum_le_sum fun a _ => sum_le_sum fun b _ => isolatedWeight_le hp good LA LB x k a b).trans
      (hp1 (x k))
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → X) → ℝ, ∀ x, F x =
      ((univ.filter fun k => β' / 8 ≤ isolatedMass p good LA LB x k).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hFpt : ∀ x : Fin m → X, ∑ k, isolatedMass p good LA LB x k ≤ F x + m * (β' / 8) := by
    intro x
    rw [← sum_filter_add_sum_filter_not univ
      (fun k => β' / 8 ≤ isolatedMass p good LA LB x k) (fun k => isolatedMass p good LA LB x k)]
    have i1 : ∑ k ∈ univ.filter (fun k => β' / 8 ≤ isolatedMass p good LA LB x k),
        isolatedMass p good LA LB x k ≤ F x := by
      refine (sum_le_sum fun k _ => hiso1 x k).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, hF]
    have i2 : ∑ k ∈ univ.filter (fun k => ¬β' / 8 ≤ isolatedMass p good LA LB x k),
        isolatedMass p good LA LB x k ≤ m * (β' / 8) := by
      refine (sum_le_sum fun k hk => le_of_lt (not_le.1 (mem_filter.1 hk).2)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := card_filter_le (univ : Finset (Fin m))
        (fun k => ¬β' / 8 ≤ isolatedMass p good LA LB x k)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  have hEF : m * β' / 8 ≤ ∑ x : Fin m → X, piWeight ν x * F x := by
    have i1 : (m : ℝ) * (β' / 4) ≤ ∑ k, ∑ x : Fin m → X,
        piWeight ν x * isolatedMass p good LA LB x k := by
      have := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin m))) => hqk k
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have i2 : ∑ k, ∑ x : Fin m → X, piWeight ν x * isolatedMass p good LA LB x k =
        ∑ x : Fin m → X, piWeight ν x * ∑ k, isolatedMass p good LA LB x k := by
      simp only [mul_sum]
      exact sum_comm
    have i3 : ∑ x : Fin m → X, piWeight ν x * ∑ k, isolatedMass p good LA LB x k ≤
        ∑ x : Fin m → X, piWeight ν x * F x + m * (β' / 8) := by
      calc ∑ x : Fin m → X, piWeight ν x * ∑ k, isolatedMass p good LA LB x k
          ≤ ∑ x : Fin m → X, piWeight ν x * (F x + m * (β' / 8)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hFpt x) (piWeight_nonneg hν0 x)
        _ = ∑ x : Fin m → X, piWeight ν x * F x +
            (∑ x : Fin m → X, piWeight ν x) * (m * (β' / 8)) := by
            rw [sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun x _ => by ring
        _ = _ := by rw [sum_piWeight hν1, one_mul]
    linarith
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [hMSdef, h, sum_empty] at hMS0
      exact absurd hMS0 (lt_irrefl 0)
    · exact h
  obtain ⟨u₀, -⟩ := hSne
  have : Nonempty (Fin m → X) := ⟨fun _ => u₀⟩
  obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset (Fin m → X)) F univ_nonempty
  have hFx : m * β' / 8 ≤ F x := by
    refine hEF.trans ?_
    calc ∑ y : Fin m → X, piWeight ν y * F y ≤ ∑ y : Fin m → X, piWeight ν y * F x :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx y (mem_univ y))
            (piWeight_nonneg hν0 y)
      _ = F x := by rw [← sum_mul, sum_piWeight hν1, one_mul]
  set T := univ.filter fun k => β' / 8 ≤ isolatedMass p good LA LB x k with hTdef
  have hcard : (Fintype.card T : ℝ) = F x := by
    rw [Fintype.card_coe, hF]
  have H := hasInducedMatchings_of_sampling (κ := T) πA πB hA hA1 hB hB1
    (fun a k => LA a (x k.1)) (fun b k => LB b (x k.1)) (β₀ := β' / 8) (C := B₀)
    (by linarith) hK (fun k a b => isolatedWeight p good LA LB x k.1 a b)
    (fun k a b => isolatedWeight_nonneg hp good LA LB x k.1 a b)
    (fun k => (mem_filter.1 k.2).2)
    (fun k a => by
      by_cases hex : ∃ b₀, good (x k.1) a b₀
      · obtain ⟨b₀, hb₀⟩ := hex
        exact (sum_le_sum fun b _ => isolatedWeight_le hp good LA LB x k.1 a b).trans
          (h2a _ a b₀ hb₀)
      · push Not at hex
        have : ∑ b, isolatedWeight p good LA LB x k.1 a b = 0 :=
          sum_eq_zero fun b _ => by
            unfold isolatedWeight
            rw [ite_eq_right fun h => hex b h.1]
        rw [this]
        exact mul_nonneg (exp_pos _).le (hA a))
    (fun k b => by
      by_cases hex : ∃ a₀, good (x k.1) a₀ b
      · obtain ⟨a₀, ha₀⟩ := hex
        exact (sum_le_sum fun a _ => isolatedWeight_le hp good LA LB x k.1 a b).trans
          (h2b _ a₀ b ha₀)
      · push Not at hex
        have : ∑ a, isolatedWeight p good LA LB x k.1 a b = 0 :=
          sum_eq_zero fun a _ => by
            unfold isolatedWeight
            rw [ite_eq_right fun h => hex a h.1]
        rw [this]
        exact mul_nonneg (exp_pos _).le (hB b))
    (fun k a b => by
      unfold isolatedWeight
      split_ifs with h
      · exact h3 _ a b h.1
      · exact mul_nonneg (by linarith) (mul_nonneg (hA a) (hB b)))
    (fun k a b hq k' => by
      have hc : good (x k.1) a b ∧ ∀ k'' ∈ univ.erase k.1, ¬(LA a (x k'') ∧ LB b (x k'')) := by
        by_contra hc
        unfold isolatedWeight at hq
        rw [ite_eq_right hc] at hq
        exact lt_irrefl 0 hq
      constructor
      · rintro ⟨hl, hr⟩
        by_contra hne
        exact hc.2 k'.1 (mem_erase.2 ⟨fun e => hne (Subtype.ext e), mem_univ _⟩) ⟨hl, hr⟩
      · rintro rfl
        exact h1 _ a b hc.1)
  rw [hcard] at H
  refine H.mono ?_ le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end

end B0154
