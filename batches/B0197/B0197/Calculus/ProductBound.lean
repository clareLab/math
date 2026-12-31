module

public import B0197.Calculus.ParametricSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace B0197

open scoped ContDiff

noncomputable section

def productConstant (m N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
    ∑ p ∈ (Finset.univ : Finset (Fin m)).sym (N - i), ((p : Multiset (Fin m)).countPerms : ℝ)

theorem productConstant_nonneg (m N : ℕ) : 0 ≤ productConstant m N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDeriv_prod_le_pow {m n : ℕ} {g : Fin m → E → ℝ}
    (hg : ∀ t, ContDiff ℝ ∞ (g t)) {x : E} {B : ℝ}
    (hB : ∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (g t) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ t, g t y) x‖ ≤
      (∑ p ∈ (Finset.univ : Finset (Fin m)).sym n, ((p : Multiset (Fin m)).countPerms : ℝ)) *
        B ^ m := by
  refine (norm_iteratedFDeriv_prod_le (u := Finset.univ) (fun t _ => hg t)
    (natCast_le_infinity n)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ t, ‖iteratedFDeriv ℝ ((p : Multiset (Fin m)).count t) (g t) x‖ ≤ ∏ _t : Fin m, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => hB t _
          ((Multiset.count_le_card t _).trans (le_of_eq p.2))
    _ = B ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_iteratedFDeriv_mul_prod_le {m N : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ t, ContDiff ℝ ∞ (g t)) {x : E} {A B : ℝ}
    (hA : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ t, ∀ i ≤ N, ‖iteratedFDeriv ℝ i (g t) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ N (fun y => f y * ∏ t, g t y) x‖ ≤ productConstant m N * A * B ^ m := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hG : ContDiff ℝ ∞ fun y => ∏ t, g t y := contDiff_prod fun t _ => hg t
  refine (norm_iteratedFDeriv_mul_le hf hG x (natCast_le_infinity N)).trans ?_
  rw [productConstant, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := norm_iteratedFDeriv_prod_le_pow (n := N - i) hg
    fun t i' hi' => hB t i' (hi'.trans (Nat.sub_le N i))
  calc (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (N - i) (fun y => ∏ t, g t y) x‖ ≤
        (N.choose i : ℝ) * A * ((∑ p ∈ (Finset.univ : Finset (Fin m)).sym (N - i),
          ((p : Multiset (Fin m)).countPerms : ℝ)) * B ^ m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA i hiN) (Nat.cast_nonneg _)) h1
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA0)
    _ = (N.choose i : ℝ) * (∑ p ∈ (Finset.univ : Finset (Fin m)).sym (N - i),
          ((p : Multiset (Fin m)).countPerms : ℝ)) * A * B ^ m := by ring

end

end B0197
