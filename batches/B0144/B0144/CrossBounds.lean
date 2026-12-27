module

public import B0144.Reduction
public import B0144.RunRotation

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {V : Type*} [Fintype V]

def IsCycleInvariant (π : Equiv.Perm V) (a : V → V → ℝ) : Prop :=
  (∀ v v', 0 ≤ a v v') ∧ (∀ v v', a (π v) v' = a v v') ∧ (∀ v v', a v (π v') = a v v')

theorem weight_left_of_sameCycle {π : Equiv.Perm V} {a : V → V → ℝ}
    (ha : ∀ v v', a (π v) v' = a v v') {x y : V} (h : π.SameCycle x y) (v' : V) :
    a y v' = a x v' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ha, ih]

theorem weight_right_of_sameCycle {π : Equiv.Perm V} {a : V → V → ℝ}
    (ha : ∀ v v', a v (π v') = a v v') {x y : V} (h : π.SameCycle x y) (v : V) :
    a v y = a v x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ha, ih]

theorem sum_weight_mul_perm_left {π : Equiv.Perm V} {a : V → V → ℝ}
    (ha : IsCycleInvariant π a) (ρ : Equiv.Perm V) (hρ : ∀ v, π.SameCycle v (ρ v))
    (h : V → ℝ) (v' : V) : ∑ v, a v v' * h (ρ v) = ∑ v, a v v' * h v := by
  calc ∑ v, a v v' * h (ρ v) = ∑ v, a (ρ v) v' * h (ρ v) :=
        sum_congr rfl fun v _ => by rw [weight_left_of_sameCycle ha.2.1 (hρ v)]
    _ = ∑ v, a v v' * h v := Equiv.sum_comp ρ (fun u => a u v' * h u)

theorem sum_weight_mul_perm_right {π : Equiv.Perm V} {a : V → V → ℝ}
    (ha : IsCycleInvariant π a) (ρ : Equiv.Perm V) (hρ : ∀ v, π.SameCycle v (ρ v))
    (h : V → ℝ) (v : V) : ∑ v', a v v' * h (ρ v') = ∑ v', a v v' * h v' := by
  calc ∑ v', a v v' * h (ρ v') = ∑ v', a v (ρ v') * h (ρ v') :=
        sum_congr rfl fun v' _ => by rw [weight_right_of_sameCycle ha.2.2 (hρ v')]
    _ = ∑ v', a v v' * h v' := Equiv.sum_comp ρ (fun u => a v u * h u)

omit [Fintype V] in
theorem sameCycle_self_apply (π : Equiv.Perm V) (v : V) : π.SameCycle v (π v) :=
  (Equiv.Perm.SameCycle.refl _ _).apply_right

variable (π : Equiv.Perm V) (A B a : V → V → ℝ)

theorem rowVariation_le (ha : IsCycleInvariant π a) (u : V) :
    rowVariation π B a u ≤ 2 * ∑ v', a u v' * meanPairCost π A B u v' := by
  have h1 : ∀ w, a u w * |B (π u) w - B u w| ≤
      a u w * (|A u w - B u w| + |A u w - B (π u) w|) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (ha.1 u w)
    have := abs_sub_le (B (π u) w) (A u w) (B u w)
    rw [abs_sub_comm (B (π u) w) (A u w)] at this
    linarith
  have h2 : ∀ x, a u x * |B (π u) (π x) - B u (π x)| ≤
      a u x * (|A u x - B u (π x)| + |A u x - B (π u) (π x)|) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (ha.1 u x)
    have := abs_sub_le (B (π u) (π x)) (A u x) (B u (π x))
    rw [abs_sub_comm (B (π u) (π x)) (A u x)] at this
    linarith
  have s1 := sum_le_sum fun w (_ : w ∈ univ) => h1 w
  have s2 := sum_le_sum fun x (_ : x ∈ univ) => h2 x
  rw [sum_weight_mul_perm_right ha π (sameCycle_self_apply π)
    (fun y => |B (π u) y - B u y|) u] at s2
  have e : ∑ w, a u w * (|A u w - B u w| + |A u w - B (π u) w|) +
      ∑ x, a u x * (|A u x - B u (π x)| + |A u x - B (π u) (π x)|) =
      4 * ∑ v', a u v' * meanPairCost π A B u v' := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold meanPairCost
    ring
  unfold rowVariation
  linarith

theorem colVariation_le (ha : IsCycleInvariant π a) (u : V) :
    rowVariation π (fun x y => B y x) (fun x y => a y x) u ≤
      2 * ∑ v, a v u * meanPairCost π A B v u := by
  have h1 : ∀ w, a w u * |B w (π u) - B w u| ≤
      a w u * (|A w u - B w u| + |A w u - B w (π u)|) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (ha.1 w u)
    have := abs_sub_le (B w (π u)) (A w u) (B w u)
    rw [abs_sub_comm (B w (π u)) (A w u)] at this
    linarith
  have h2 : ∀ x, a x u * |B (π x) (π u) - B (π x) u| ≤
      a x u * (|A x u - B (π x) u| + |A x u - B (π x) (π u)|) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (ha.1 x u)
    have := abs_sub_le (B (π x) (π u)) (A x u) (B (π x) u)
    rw [abs_sub_comm (B (π x) (π u)) (A x u)] at this
    linarith
  have s1 := sum_le_sum fun w (_ : w ∈ univ) => h1 w
  have s2 := sum_le_sum fun x (_ : x ∈ univ) => h2 x
  rw [sum_weight_mul_perm_left ha π (sameCycle_self_apply π)
    (fun y => |B y (π u) - B y u|) u] at s2
  have e : ∑ w, a w u * (|A w u - B w u| + |A w u - B w (π u)|) +
      ∑ x, a x u * (|A x u - B (π x) u| + |A x u - B (π x) (π u)|) =
      4 * ∑ v, a v u * meanPairCost π A B v u := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold meanPairCost
    ring
  unfold rowVariation
  linarith

variable (z : V → Bool)

theorem rowJump_le (ha : IsCycleInvariant π a) :
    ∑ v, ∑ v', a v v' * (|B (selectiveShift π z v) v' - B (runRotation π z v) v'| +
      |B (selectiveShift π (fun x => !z x) v) v' - B (runRotation π (fun x => !z x) v) v'|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' := by
  have h1 := sum_jump_le π z B a ha.1 ha.2.1
  calc _ = ∑ v, ∑ v', a v v' * |B (selectiveShift π z v) v' - B (runRotation π z v) v'| +
        ∑ v, ∑ v', a v v' * |B (selectiveShift π (fun x => !z x) v) v' -
          B (runRotation π (fun x => !z x) v) v'| := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ ∑ u, rowVariation π B a u := h1
    _ ≤ ∑ u, 2 * ∑ v', a u v' * meanPairCost π A B u v' :=
        sum_le_sum fun u _ => rowVariation_le π A B a ha u
    _ = _ := by rw [mul_sum]

theorem colJump_le (ha : IsCycleInvariant π a) :
    ∑ v, ∑ v', a v v' * (|B v (selectiveShift π z v') - B v (runRotation π z v')| +
      |B v (selectiveShift π (fun x => !z x) v') - B v (runRotation π (fun x => !z x) v')|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' := by
  have h1 := sum_jump_le π z (fun x y => B y x) (fun x y => a y x) (fun u v' => ha.1 v' u)
    (fun u v' => ha.2.2 v' u)
  calc _ = ∑ v', ∑ v, a v v' * |B v (selectiveShift π z v') - B v (runRotation π z v')| +
        ∑ v', ∑ v, a v v' * |B v (selectiveShift π (fun x => !z x) v') -
          B v (runRotation π (fun x => !z x) v')| := by
        rw [sum_comm]
        simp only [mul_add, sum_add_distrib]
    _ ≤ ∑ u, rowVariation π (fun x y => B y x) (fun x y => a y x) u := h1
    _ ≤ ∑ u, 2 * ∑ v, a v u * meanPairCost π A B v u :=
        sum_le_sum fun u _ => colVariation_le π A B a ha u
    _ = _ := by rw [← mul_sum, sum_comm]

variable (N N' : V → V) (hN : ∀ (h : V → ℝ) v, h (N v) + h (N' v) = h v + h (π v))
include hN

omit [Fintype V] in
theorem meanPairCost_eq_of_split_left (v v' : V) :
    |A v v' - B (N v) v'| + |A v v' - B (N v) (π v')| +
      (|A v v' - B (N' v) v'| + |A v v' - B (N' v) (π v')|) = 4 * meanPairCost π A B v v' := by
  have := hN (fun x => |A v v' - B x v'| + |A v v' - B x (π v')|) v
  unfold meanPairCost
  linarith

omit [Fintype V] in
theorem meanPairCost_eq_of_split_right (v v' : V) :
    |A v v' - B v (N v')| + |A v v' - B (π v) (N v')| +
      (|A v v' - B v (N' v')| + |A v v' - B (π v) (N' v')|) = 4 * meanPairCost π A B v v' := by
  have := hN (fun y => |A v v' - B v y| + |A v v' - B (π v) y|) v'
  unfold meanPairCost
  linarith

omit [Fintype V] in
theorem meanPairCost_eq_of_split_both (v v' : V) :
    |A v v' - B (N v) (N v')| + |A v v' - B (N v) (N' v')| +
      (|A v v' - B (N' v) (N v')| + |A v v' - B (N' v) (N' v')|) =
      4 * meanPairCost π A B v v' := by
  have h1 := hN (fun y => |A v v' - B (N v) y| + |A v v' - B (N' v) y|) v'
  have h2 := meanPairCost_eq_of_split_left π A B N N' hN v v'
  linarith

variable (R R' : Equiv.Perm V) (hR : ∀ v, π.SameCycle v (R v)) (hR' : ∀ v, π.SameCycle v (R' v))

theorem sum_rotation_left_le (ha : IsCycleInvariant π a)
    (hrow : ∑ v, ∑ v', a v v' * (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v') :
    ∑ v, ∑ v', a v v' * (|A v v' - B (R v) v'| + |A v v' - B (R v) (π v')| +
      (|A v v' - B (R' v) v'| + |A v v' - B (R' v) (π v')|)) ≤
      8 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' := by
  have hp : ∀ v v', |A v v' - B (R v) v'| + |A v v' - B (R v) (π v')| +
      (|A v v' - B (R' v) v'| + |A v v' - B (R' v) (π v')|) ≤
      4 * meanPairCost π A B v v' +
      (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) +
      (|B (N v) (π v') - B (R v) (π v')| + |B (N' v) (π v') - B (R' v) (π v')|) := by
    intro v v'
    have := meanPairCost_eq_of_split_left π A B N N' hN v v'
    have t1 := abs_sub_le (A v v') (B (N v) v') (B (R v) v')
    have t2 := abs_sub_le (A v v') (B (N v) (π v')) (B (R v) (π v'))
    have t3 := abs_sub_le (A v v') (B (N' v) v') (B (R' v) v')
    have t4 := abs_sub_le (A v v') (B (N' v) (π v')) (B (R' v) (π v'))
    linarith
  have hs : ∑ v, ∑ v', a v v' * (|B (N v) (π v') - B (R v) (π v')| +
      |B (N' v) (π v') - B (R' v) (π v')|) =
      ∑ v, ∑ v', a v v' * (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) :=
    sum_congr rfl fun v _ => sum_weight_mul_perm_right ha π (sameCycle_self_apply π)
      (fun y => |B (N v) y - B (R v) y| + |B (N' v) y - B (R' v) y|) v
  have e : ∑ v, ∑ v', a v v' * (4 * meanPairCost π A B v v' +
      (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) +
      (|B (N v) (π v') - B (R v) (π v')| + |B (N' v) (π v') - B (R' v) (π v')|)) =
      4 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' +
      ∑ v, ∑ v', a v v' * (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) +
      ∑ v, ∑ v', a v v' * (|B (N v) (π v') - B (R v) (π v')| +
        |B (N' v) (π v') - B (R' v) (π v')|) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring
  have hle := sum_le_sum fun v (_ : v ∈ univ) => sum_le_sum fun v' (_ : v' ∈ univ) =>
    mul_le_mul_of_nonneg_left (hp v v') (ha.1 v v')
  linarith

theorem sum_rotation_right_le (ha : IsCycleInvariant π a)
    (hcol : ∑ v, ∑ v', a v v' * (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v') :
    ∑ v, ∑ v', a v v' * (|A v v' - B v (R v')| + |A v v' - B (π v) (R v')| +
      (|A v v' - B v (R' v')| + |A v v' - B (π v) (R' v')|)) ≤
      8 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' := by
  have hp : ∀ v v', |A v v' - B v (R v')| + |A v v' - B (π v) (R v')| +
      (|A v v' - B v (R' v')| + |A v v' - B (π v) (R' v')|) ≤
      4 * meanPairCost π A B v v' +
      (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) +
      (|B (π v) (N v') - B (π v) (R v')| + |B (π v) (N' v') - B (π v) (R' v')|) := by
    intro v v'
    have := meanPairCost_eq_of_split_right π A B N N' hN v v'
    have t1 := abs_sub_le (A v v') (B v (N v')) (B v (R v'))
    have t2 := abs_sub_le (A v v') (B (π v) (N v')) (B (π v) (R v'))
    have t3 := abs_sub_le (A v v') (B v (N' v')) (B v (R' v'))
    have t4 := abs_sub_le (A v v') (B (π v) (N' v')) (B (π v) (R' v'))
    linarith
  have hs : ∑ v, ∑ v', a v v' * (|B (π v) (N v') - B (π v) (R v')| +
      |B (π v) (N' v') - B (π v) (R' v')|) =
      ∑ v, ∑ v', a v v' * (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) := by
    rw [sum_comm, sum_comm (f := fun v v' => a v v' * (|B v (N v') - B v (R v')| +
      |B v (N' v') - B v (R' v')|))]
    exact sum_congr rfl fun v' _ => sum_weight_mul_perm_left ha π (sameCycle_self_apply π)
      (fun x => |B x (N v') - B x (R v')| + |B x (N' v') - B x (R' v')|) v'
  have e : ∑ v, ∑ v', a v v' * (4 * meanPairCost π A B v v' +
      (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) +
      (|B (π v) (N v') - B (π v) (R v')| + |B (π v) (N' v') - B (π v) (R' v')|)) =
      4 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' +
      ∑ v, ∑ v', a v v' * (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) +
      ∑ v, ∑ v', a v v' * (|B (π v) (N v') - B (π v) (R v')| +
        |B (π v) (N' v') - B (π v) (R' v')|) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring
  have hle := sum_le_sum fun v (_ : v ∈ univ) => sum_le_sum fun v' (_ : v' ∈ univ) =>
    mul_le_mul_of_nonneg_left (hp v v') (ha.1 v v')
  linarith

include hR hR' in
theorem sum_rotation_both_le (ha : IsCycleInvariant π a)
    (hrow : ∑ v, ∑ v', a v v' * (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v')
    (hcol : ∑ v, ∑ v', a v v' * (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) ≤
      2 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v') :
    ∑ v, ∑ v', a v v' * (|A v v' - B (R v) (R v')| + |A v v' - B (R v) (R' v')| +
      (|A v v' - B (R' v) (R v')| + |A v v' - B (R' v) (R' v')|)) ≤
      12 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' := by
  have hp : ∀ v v', |A v v' - B (R v) (R v')| + |A v v' - B (R v) (R' v')| +
      (|A v v' - B (R' v) (R v')| + |A v v' - B (R' v) (R' v')|) ≤
      4 * meanPairCost π A B v v' +
      ((|B (N v) (N v') - B (R v) (N v')| + |B (N' v) (N v') - B (R' v) (N v')|) +
        (|B (N v) (N' v') - B (R v) (N' v')| + |B (N' v) (N' v') - B (R' v) (N' v')|)) +
      ((|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
        (|B (R' v) (N v') - B (R' v) (R v')| + |B (R' v) (N' v') - B (R' v) (R' v')|)) := by
    intro v v'
    have := meanPairCost_eq_of_split_both π A B N N' hN v v'
    have t1 := abs_sub_le (A v v') (B (N v) (N v')) (B (R v) (N v'))
    have t2 := abs_sub_le (A v v') (B (N v) (N' v')) (B (R v) (N' v'))
    have t3 := abs_sub_le (A v v') (B (N' v) (N v')) (B (R' v) (N v'))
    have t4 := abs_sub_le (A v v') (B (N' v) (N' v')) (B (R' v) (N' v'))
    have w1 := abs_sub_le (A v v') (B (R v) (N v')) (B (R v) (R v'))
    have w2 := abs_sub_le (A v v') (B (R v) (N' v')) (B (R v) (R' v'))
    have w3 := abs_sub_le (A v v') (B (R' v) (N v')) (B (R' v) (R v'))
    have w4 := abs_sub_le (A v v') (B (R' v) (N' v')) (B (R' v) (R' v'))
    linarith
  have hs2 : ∑ v, ∑ v', a v v' *
      ((|B (N v) (N v') - B (R v) (N v')| + |B (N' v) (N v') - B (R' v) (N v')|) +
        (|B (N v) (N' v') - B (R v) (N' v')| + |B (N' v) (N' v') - B (R' v) (N' v')|)) =
      2 * ∑ v, ∑ v', a v v' * (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have h1 : ∀ v', (|B (N v) (N v') - B (R v) (N v')| + |B (N' v) (N v') - B (R' v) (N v')|) +
        (|B (N v) (N' v') - B (R v) (N' v')| + |B (N' v) (N' v') - B (R' v) (N' v')|) =
        (|B (N v) v' - B (R v) v'| + |B (N' v) v' - B (R' v) v'|) +
        (|B (N v) (π v') - B (R v) (π v')| + |B (N' v) (π v') - B (R' v) (π v')|) :=
      fun v' => hN (fun y => |B (N v) y - B (R v) y| + |B (N' v) y - B (R' v) y|) v'
    simp only [h1, mul_add, sum_add_distrib]
    rw [sum_weight_mul_perm_right ha π (sameCycle_self_apply π)
      (fun y => |B (N v) y - B (R v) y|) v, sum_weight_mul_perm_right ha π
      (sameCycle_self_apply π) (fun y => |B (N' v) y - B (R' v) y|) v]
    ring
  have hs3 : ∑ v, ∑ v', a v v' *
      ((|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
        (|B (R' v) (N v') - B (R' v) (R v')| + |B (R' v) (N' v') - B (R' v) (R' v')|)) =
      2 * ∑ v, ∑ v', a v v' * (|B v (N v') - B v (R v')| + |B v (N' v') - B v (R' v')|) := by
    rw [sum_comm, sum_comm (f := fun v v' => a v v' * (|B v (N v') - B v (R v')| +
      |B v (N' v') - B v (R' v')|)), mul_sum]
    refine sum_congr rfl fun v' _ => ?_
    have r1 := sum_weight_mul_perm_left ha R hR
      (fun x => |B x (N v') - B x (R v')| + |B x (N' v') - B x (R' v')|) v'
    have r2 := sum_weight_mul_perm_left ha R' hR'
      (fun x => |B x (N v') - B x (R v')| + |B x (N' v') - B x (R' v')|) v'
    have e3 : ∀ v, a v v' *
        ((|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
          (|B (R' v) (N v') - B (R' v) (R v')| + |B (R' v) (N' v') - B (R' v) (R' v')|)) =
        a v v' * (|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
        a v v' * (|B (R' v) (N v') - B (R' v) (R v')| +
          |B (R' v) (N' v') - B (R' v) (R' v')|) := fun v => by ring
    rw [sum_congr rfl fun v _ => e3 v, sum_add_distrib, r1, r2]
    ring
  have hle := sum_le_sum fun v (_ : v ∈ univ) => sum_le_sum fun v' (_ : v' ∈ univ) =>
    mul_le_mul_of_nonneg_left (hp v v') (ha.1 v v')
  have e : ∑ v, ∑ v', a v v' * (4 * meanPairCost π A B v v' +
      ((|B (N v) (N v') - B (R v) (N v')| + |B (N' v) (N v') - B (R' v) (N v')|) +
        (|B (N v) (N' v') - B (R v) (N' v')| + |B (N' v) (N' v') - B (R' v) (N' v')|)) +
      ((|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
        (|B (R' v) (N v') - B (R' v) (R v')| + |B (R' v) (N' v') - B (R' v) (R' v')|))) =
      4 * ∑ v, ∑ v', a v v' * meanPairCost π A B v v' +
      ∑ v, ∑ v', a v v' *
        ((|B (N v) (N v') - B (R v) (N v')| + |B (N' v) (N v') - B (R' v) (N v')|) +
          (|B (N v) (N' v') - B (R v) (N' v')| + |B (N' v) (N' v') - B (R' v) (N' v')|)) +
      ∑ v, ∑ v', a v v' *
        ((|B (R v) (N v') - B (R v) (R v')| + |B (R v) (N' v') - B (R v) (R' v')|) +
          (|B (R' v) (N v') - B (R' v) (R v')| + |B (R' v) (N' v') - B (R' v) (R' v')|)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring
  linarith

end B0144
