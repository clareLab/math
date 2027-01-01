module

public import B0198.Sums.Means
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

variable {A B : Type} {l : List Axis}

lemma norm_pair {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z * conj w‖ ≤ 1 := by
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw

lemma difference_bound (f : Points l → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x y : Points l) :
    ‖difference l f x y‖ ≤ 1 := by
  induction l with
  | nil => exact hf x
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    rw [difference]
    exact ih _ (fun z => norm_pair (hf _) (hf _)) x y

lemma factors_pair {w v : Points l → A → B → ℂ} (hw : factors l w) (hv : factors l v) :
    factors l (fun x a b => w x a b * conj (v x a b)) := by
  induction l with
  | nil =>
    obtain ⟨u, t, hu, ht, h⟩ := hw
    obtain ⟨r, s, hr, hs, k⟩ := hv
    refine ⟨fun a => u a * conj (r a), fun b => t b * conj (s b),
      fun a => norm_pair (hu a) (hr a), fun b => norm_pair (ht b) (hs b), ?_⟩
    intro a b
    dsimp only
    rw [h, k, map_mul, mul_mul_mul_comm]
  | cons i l ih =>
    obtain ⟨g, h, hg, hh, he⟩ := hw
    obtain ⟨p, q, hp, hq, pe⟩ := hv
    refine ⟨fun x a b => g x a b * conj (p x a b),
      fun t x a b => h t x a b * conj (q t x a b),
      fun x a b => norm_pair (hg x a b) (hp x a b), fun t => ih (hh t) (hq t), ?_⟩
    intro t x a b
    dsimp only
    rw [he, pe, map_mul, mul_mul_mul_comm]

lemma average_cons {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] {i : Axis}
    (f : Points (i :: l) → R) :
    (𝔼 x, f x) = 𝔼 a : i.carrier, 𝔼 x : Points l, f (join a x) :=
  average_product (X := i.carrier) (Y := Points l) f

lemma average_nil {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] (f : Points [] → R) :
    (𝔼 x, f x) = f () := by
  change (𝔼 x : Unit, f x) = _
  exact (expect_congr rfl (g := fun _ : Unit => f ()) (fun x _ => by cases x; rfl)).trans
    (Fintype.expect_const _)

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem differencing : Statements.Differencing := by
  intro l A B _ _ _ _ F w K hw hK
  induction l with
  | nil =>
    obtain ⟨u, v, hu, hv, he⟩ := hw
    simp only [mean, average_nil, he, List.length_nil, pow_zero, pow_one]
    exact hK () () u v hu hv
  | cons i l ih =>
    obtain ⟨g, h, hg, hh, he⟩ := hw
    let D := fun (t : i.carrier) (p : Points l × A × B) =>
      h t p.1 p.2.1 p.2.2 * F (join t p.1) p.2.1 p.2.2
    have hc := copy_bound D (fun p => g p.1 p.2.1 p.2.2)
      (fun p => hg p.1 p.2.1 p.2.2)
    simp only [average_product, D] at hc
    let G := fun (t s : i.carrier) (x : Points l) a b =>
      F (join t x) a b * conj (F (join s x) a b)
    let W := fun (t s : i.carrier) (x : Points l) a b =>
      h t x a b * conj (h s x a b)
    let M := fun t s => mean l (fun x a b => W t s x a b * G t s x a b)
    have h1 : ‖mean (i :: l) (fun x a b => w x a b * F x a b)‖ ^ 2 ≤
        𝔼 t, 𝔼 s, ‖M t s‖ := by
      simp only [mean, average_cons, he, mul_assoc]
      refine hc.trans (expect_le_expect fun t _ => expect_le_expect fun s _ => ?_)
      refine le_trans (Complex.re_le_norm _) (le_of_eq ?_)
      unfold M mean W G
      simp only [map_mul, mul_mul_mul_comm]
    rw [List.length_cons, pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 _).trans ((power_two_averages _ _).trans ?_)
    simp only [average_cons]
    apply expect_le_expect
    intro t _
    rw [average_swap (fun x s => 𝔼 y, K (join t x) (join s y))]
    apply expect_le_expect
    intro s _
    exact ih (G t s) (W t s) (fun x y => K (join t x) (join s y))
      (factors_pair (hh t) (hh s)) (fun x y => hK (join t x) (join s y))

end B0198.Sums
