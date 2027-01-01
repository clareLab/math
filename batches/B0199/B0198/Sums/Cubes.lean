module

public import B0198.Sums.Boundary
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

variable {A B C E : Type} {l : List Axis}
variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma prefix_bound (D : Points l → A → B → ℂ) :
    ‖mean l D‖ ^ (2 ^ l.length) ≤ 𝔼 x, 𝔼 y, ‖𝔼 a, 𝔼 b, derivative l D x y a b‖ := by
  induction l with
  | nil =>
    simp only [mean, average_nil, List.length_nil, pow_zero, pow_one]
    exact le_rfl
  | cons i l ih =>
    let F := fun (t : i.carrier) (p : Points l × A × B) => D (join t p.1) p.2.1 p.2.2
    have hc := copy_bound F (fun _ => 1) (by simp)
    simp only [average_product, F, one_mul] at hc
    let G := fun (t s : i.carrier) (x : Points l) a b =>
      D (join t x) a b * conj (D (join s x) a b)
    have h : ‖mean (i :: l) D‖ ^ 2 ≤ 𝔼 t, 𝔼 s, ‖mean l (G t s)‖ := by
      unfold mean
      rw [average_cons]
      exact hc.trans (expect_le_expect fun t _ => expect_le_expect fun s _ =>
        Complex.re_le_norm _)
    rw [List.length_cons, pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h _).trans ((power_two_averages _ _).trans ?_)
    simp only [average_cons]
    apply expect_le_expect
    intro t _
    refine (expect_le_expect fun s _ => ih (G t s)).trans (le_of_eq ?_)
    rw [average_swap]
    rfl

lemma first_bound [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (D : Points l → A → B → ℂ) (c : Points l → Points l → A → C)
    (d : Points l → Points l → B → E) :
    ‖mean l D‖ ^ (2 ^ (l.length + 2)) ≤ (Fintype.card (C × E) : ℝ) ^ 3 *
      𝔼 y, 𝔼 r, 𝔼 s, 𝔼 x, 𝔼 a, 𝔼 b,
        (colourBox (derivative l D x y) (c x y) (d x y) r s a b).re := by
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (prefix_bound D) _).trans
    ((power_two_averages _ 2).trans ?_)
  rw [average_swap]
  simp_rw [mul_expect]
  apply expect_le_expect
  intro y _
  refine (expect_le_expect fun x _ =>
    colour_bound (derivative l D x y) (c x y) (d x y)).trans ?_
  simp_rw [mul_expect]
  rw [average_swap]
  exact le_of_eq (expect_congr rfl fun _ _ => average_swap _)

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
lemma replacement {D : Points l → A → B → ℂ} {P : Points l → A → B → Prop}
    (hD : ∀ x a b, ‖D x a b‖ ≤ 1) (hp : ∀ x a b, ¬ P x a b → D x a b = 0)
    (x y : Points l) (a r : A) (b s : B) (c : Points l → A → C) (d : Points l → B → E)
    (u : Points l → A → ℂ) (v : Points l → B → ℂ) (H : ℂ)
    (h : apart l x y → a ≠ r → b ≠ s → c x a = c x r → d x b = d x s →
      boundary l P x y a r b s → box (derivative l D x y) a r b s = u x a * v x b * H) :
    (colourBox (derivative l D x y) (c x) (d x) r s a b).re ≤
      (weight P y r s c d u v x a b * H).re + indicator (¬ apart l x y) +
        indicator (a = r) + indicator (b = s) := by
  classical
  have hn : (colourBox (derivative l D x y) (c x) (d x) r s a b).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    have he : ∀ i j, ‖derivative l D x y i j‖ ≤ 1 :=
      fun i j => difference_bound _ (fun t => hD t i j) x y
    unfold colourBox
    split
    · exact norm_pair (norm_pair (he a b) (he r b)) (norm_pair (he a s) (he r s))
    · simp
  by_cases hx : apart l x y
  · by_cases ha : a = r
    · simpa [weight, indicator, hx, ha] using hn.trans
        (le_add_of_nonneg_right (indicator_nonneg (b = s)))
    by_cases hb : b = s
    · simpa [weight, indicator, hx, ha, hb] using hn
    simp only [weight, colourBox, hx, ne_eq, ha, hb, indicator, not_true_eq_false,
      not_false_eq_true, true_and, ite_false, add_zero]
    by_cases hc : c x a = c x r ∧ d x b = d x s
    · by_cases he : boundary l P x y a r b s
      · simp [hc.1, hc.2, he, h hx ha hb hc.1 hc.2 he]
      · have hz := not_not.mp (mt (boundary_of_nonzero hp) he)
        simp [he, hz]
    · simp [hc, show ¬ (c x a = c x r ∧ d x b = d x s ∧ boundary l P x y a r b s) from
        fun t => hc ⟨t.1, t.2.1⟩]
  · have hm := hn.trans ((le_add_of_nonneg_right (indicator_nonneg (a = r))).trans
      (le_add_of_nonneg_right (indicator_nonneg (b = s))))
    simpa [weight, hx, indicator] using hm

theorem coloured_cubes_bound :
  ∀ (l : List Axis) (A B C E : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (D : Points l → A → B → ℂ) (P : Points l → A → B → Prop)
    (c : Points l → Points l → A → C) (d : Points l → Points l → B → E)
    (H : Points l → Points l → A → B → ℂ)
    (u : Points l → Points l → A → B → A → ℂ)
    (v : Points l → Points l → A → B → B → ℂ)
    (K : Points l → Points l → Points l → ℝ),
    (∀ x a b, ‖D x a b‖ ≤ 1) → (∀ x a b, ¬ P x a b → D x a b = 0) →
    (∀ y x a b, ‖H y x a b‖ ≤ 1) →
    (∀ y x r s a, ‖u y x r s a‖ ≤ 1) → (∀ y x r s b, ‖v y x r s b‖ ≤ 1) →
    (∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b) →
    (∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b →
      box (derivative l D x y) a r b s = u y x r s a * v y x r s b * H y x a b) →
    (∀ y x z, 0 ≤ K y x z) →
    (∀ y x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l (H y) x z) (K y x z)) →
    ∃ T : ℝ, 0 ≤ T ∧
      ‖mean l D‖ ^ (2 ^ (l.length + 2)) ≤ (Fintype.card (C × E) : ℝ) ^ 3 *
        (T + inverseSizeSum l + inverseSize A + inverseSize B) ∧
      T ^ (2 ^ l.length) ≤ (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + inverseSizeSum l := by
  intro l A B C E _ _ _ _ _ _ _ _ D P c d H u v K hD hp hH hu hv hc he hn hK
  let W := fun y r s => weight P y r s (fun x => c x y) (fun x => d x y)
    (fun x => u y x r s) (fun x => v y x r s)
  let F := fun y r s x a b => W y r s x a b * H y x a b
  let T := fun y r s => ‖mean l (F y r s)‖
  refine ⟨𝔼 y, 𝔼 r, 𝔼 s, T y r s, expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => norm_nonneg _, ?_, ?_⟩
  · refine (first_bound D c d).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have step : ∀ y r s, (𝔼 x, 𝔼 a, 𝔼 b,
        (colourBox (derivative l D x y) (c x y) (d x y) r s a b).re) ≤
          T y r s + inverseSizeSum l + inverseSize A + inverseSize B := by
      intro y r s
      have aux : ∀ x a b, (colourBox (derivative l D x y) (c x y) (d x y) r s a b).re ≤
          (F y r s x a b).re + indicator (¬ apart l x y) + indicator (a = r) +
            indicator (b = s) := by
        intro x a b
        exact replacement hD hp x y a r b s (fun t => c t y) (fun t => d t y)
          (fun t => u y t r s) (fun t => v y t r s) (H y x a b) fun h i j k m n =>
            he x y a r b s h i j k m n (hc x y a r b s h i j k m n)
      refine (expect_le_expect fun x _ => expect_le_expect fun a _ =>
        expect_le_expect fun b _ => aux x a b).trans ?_
      simp only [expect_add_distrib, Fintype.expect_const, average_equal, ← average_re]
      exact add_le_add_left (add_le_add_left
        (add_le_add (Complex.re_le_norm _) (average_collision y)) _) _
    simpa only [expect_add_distrib, Fintype.expect_const] using
      expect_le_expect (s := univ) (fun y _ => expect_le_expect (s := univ)
        fun r _ => expect_le_expect (s := univ) fun s _ => step y r s)
  · refine (power_average _ _).trans ?_
    have step : ∀ y, (𝔼 r, 𝔼 s, T y r s) ^ (2 ^ l.length) ≤
        (𝔼 x, 𝔼 z, K y x z) + inverseSizeSum l := by
      intro y
      refine (power_two_averages _ _).trans (expect_le univ_nonempty fun r _ =>
        expect_le univ_nonempty fun s _ => ?_)
      exact supported_collision y (H y) (W y r s) (K y)
        (weight_factors P y r s _ _ _ _ (fun x => hu y x r s) (fun x => hv y x r s))
        (fun x a b hx => by simp [W, weight, hx]) (hH y) (hn y) (hK y)
    simpa only [expect_add_distrib, Fintype.expect_const] using
      expect_le_expect (s := univ) (fun y _ => step y)

theorem coloured_cubes : Statements.ColouredCubes := by
  intro l A B C E _ _ _ _ _ _ _ _ D P c d H u v K hD hp hH hu hv hc he hn hK
  obtain ⟨T, ht, h1, h2⟩ := coloured_cubes_bound l A B C E D P c d H u v K
    hD hp hH hu hv hc he hn hK
  have h : 0 ≤ inverseSizeSum l :=
    (expect_nonneg fun _ _ => indicator_nonneg _).trans
      (average_collision (Classical.arbitrary (Points l)))
  exact ⟨T, ht, h1, h2.trans (add_le_add_right (by linarith) _)⟩

end B0198.Sums
