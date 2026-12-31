module

public import B0198.Sums.Differencing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

lemma indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  unfold indicator
  split <;> simp

lemma indicator_eq {P : Prop} (hp : P) : indicator P = 1 := by simp [indicator, hp]

lemma indicator_zero {P : Prop} (hp : ¬ P) : indicator P = 0 := by simp [indicator, hp]

lemma average_equal {A : Type} [Fintype A] (a : A) :
    (𝔼 b : A, indicator (b = a)) = inverseSize A := by
  classical
  simp [indicator, inverseSize]

lemma average_collision {l : List Axis} (y : Points l) :
    (𝔼 x, indicator (¬ apart l x y)) ≤ inverseSizeSum l := by
  induction l with
  | nil => simp [apart, indicator, inverseSizeSum]
  | cons i l ih =>
    obtain ⟨b, y⟩ := y
    rw [average_cons]
    calc
      _ ≤ 𝔼 a : i.carrier, 𝔼 x : Points l, (indicator (a = b) + indicator (¬ apart l x y)) := by
        apply expect_le_expect
        intro a _
        apply expect_le_expect
        intro x _
        by_cases h : a = b <;> by_cases k : apart l x y <;>
          simp [join, apart, indicator, h, k]
      _ ≤ inverseSizeSum (i :: l) := by
        simp only [expect_add_distrib, Fintype.expect_const, average_equal]
        simpa [inverseSizeSum] using add_le_add_right (ih y) (inverseSize i.carrier)

lemma unit_majorant {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (F : A → B → ℂ) (h : ∀ a b, ‖F a b‖ ≤ 1) : majorant F 1 := by
  intro u v hu hv
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun b _ => ?_)
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hu a)).trans (hv b))).trans (h a b)

lemma triple_collision {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {l : List Axis} (y : Points l) (H w : Points l → A → B → ℂ)
    (K : Points l → Points l → ℝ) (hw : factors l w) (hH : ∀ x a b, ‖H x a b‖ ≤ 1)
    (hn : ∀ x z, 0 ≤ K x z)
    (hK : ∀ x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l H x z) (K x z)) :
    ‖mean l (fun x a b => w x a b * H x a b)‖ ^ (2 ^ l.length) ≤
      (𝔼 x, 𝔼 z, K x z) + 3 * inverseSizeSum l := by
  let L := fun x z => K x z + indicator (¬ apart l x y) + indicator (¬ apart l z y) +
    indicator (¬ apart l x z)
  have hL : ∀ x z, majorant (derivative l H x z) (L x z) := by
    intro x z u v hu hv
    have hu' := unit_majorant (derivative l H x z)
      (fun a b => difference_bound _ (fun t => hH t a b) x z) u v hu hv
    have a := indicator_nonneg (¬ apart l x y)
    have b := indicator_nonneg (¬ apart l z y)
    have c := indicator_nonneg (¬ apart l x z)
    unfold L
    by_cases hx : apart l x y
    · by_cases hz : apart l z y
      · by_cases hxz : apart l x z
        · linarith [hK x z hx hz hxz u v hu hv]
        · rw [indicator_eq hxz]
          linarith [hn x z]
      · rw [indicator_eq hz]
        linarith [hn x z]
    · rw [indicator_eq hx]
      linarith [hn x z]
  refine (differencing l A B H w L hw hL).trans ?_
  simp only [L, expect_add_distrib, Fintype.expect_const]
  rw [average_swap (fun x z => indicator (¬ apart l x z))]
  have t := expect_le (s := univ) univ_nonempty (fun z _ => average_collision (l := l) z)
  linarith [average_collision y]

open Classical

lemma difference_zero (l : List Axis) (x z : Points l) :
    difference l (fun _ => 0) x z = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, z⟩ := z
    simpa only [difference, zero_mul] using ih x z

lemma restricted_difference {l : List Axis} (y x z : Points l) (f : Points l → ℂ) :
    difference l (fun t => if apart l t y then f t else 0) x z =
    if apart l x y ∧ apart l z y then difference l f x z else 0 := by
  induction l with
  | nil => simp [apart]
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, z⟩ := z
    obtain ⟨r, y⟩ := y
    by_cases ha : a = r
    · simp [difference, join, apart, ha, difference_zero]
    by_cases hb : b = r
    · simp [difference, join, apart, hb, difference_zero]
    simp only [difference, join, apart, ne_eq, ha, hb, not_false_eq_true, true_and]
    rw [← ih]
    congr 1
    funext t
    split <;> simp

lemma supported_collision {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {l : List Axis} (y : Points l) (H w : Points l → A → B → ℂ)
    (K : Points l → Points l → ℝ) (hw : factors l w)
    (hs : ∀ x a b, ¬ apart l x y → w x a b = 0) (hH : ∀ x a b, ‖H x a b‖ ≤ 1)
    (hn : ∀ x z, 0 ≤ K x z)
    (hK : ∀ x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l H x z) (K x z)) :
    ‖mean l (fun x a b => w x a b * H x a b)‖ ^ (2 ^ l.length) ≤
      (𝔼 x, 𝔼 z, K x z) + inverseSizeSum l := by
  let L := fun x z => K x z + indicator (¬ apart l x z)
  let F := fun x a b => if apart l x y then H x a b else 0
  have he : (fun x a b => w x a b * H x a b) = fun x a b => w x a b * F x a b := by
    funext x a b
    by_cases hx : apart l x y
    · simp [F, hx]
    · simp [hs x a b hx]
  have hL : ∀ x z, majorant (derivative l F x z) (L x z) := by
    intro x z u v hu hv
    simp only [derivative, F, restricted_difference]
    by_cases hx : apart l x y ∧ apart l z y
    · simp only [hx]
      by_cases hz : apart l x z
      · exact (hK x z hx.1 hx.2 hz u v hu hv).trans
          (le_add_of_nonneg_right (indicator_nonneg _))
      · unfold L
        rw [indicator_eq hz]
        exact (unit_majorant (derivative l H x z)
          (fun a b => difference_bound _ (fun t => hH t a b) x z) u v hu hv).trans
            (le_add_of_nonneg_left (hn x z))
    · simp only [hx, ite_false, mul_zero, expect_const_zero, norm_zero]
      exact add_nonneg (hn x z) (indicator_nonneg _)
  rw [he]
  refine (differencing l A B F w L hw hL).trans ?_
  simp only [L, expect_add_distrib]
  rw [average_swap (fun x z => indicator (¬ apart l x z))]
  exact add_le_add_right (expect_le univ_nonempty fun z _ => average_collision z) _

end B0198.Sums
