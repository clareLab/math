module

public import B0179.Statements.Main
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public noncomputable section

namespace B0179

open B0177

namespace Discount

def error (K δ : ℝ) (D n : ℕ) := K * (n + D + 2) * 2 ^ (n + D + 2) * δ

theorem error_nonneg {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (D n : ℕ) :
    0 ≤ error K δ D n := by unfold error; positivity

theorem error_mono {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (D : ℕ) {n m : ℕ} (h : n ≤ m) :
    error K δ D n ≤ error K δ D m := by
  unfold error
  gcongr
  · norm_num

theorem error_add {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (D n : ℕ) :
    8 * error K δ D (n + D) ≤ 2 ^ (D + 4) * error K δ D n := by
  unfold error
  rw [show n + D + D + 2 = n + D + 2 + D by omega, pow_add _ (n + D + 2), pow_add _ D 4]
  push_cast
  have hp : 0 ≤ K * 2 ^ (n + D + 2) * 2 ^ D * δ * (n + 2) := by positivity
  linarith

theorem error_succ {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (D n : ℕ) :
    error K δ D (n + 1) ≤ 4 * error K δ D n := by
  unfold error
  rw [show n + 1 + D + 2 = n + D + 2 + 1 by omega, pow_succ]
  push_cast
  have hp : 0 ≤ K * 2 ^ (n + D + 2) * δ * (n + D + 1) := by positivity
  linarith

theorem finite_bound {b : ℝ} (hb : 8 ≤ b) (x y v c d E : ℕ → ℝ) (t : ℕ)
    (hy : 0 ≤ y t) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ j, 1 ≤ c j) (he : ∀ j, 0 ≤ E j) (hg : ∀ j, 8 * E (j + 1) ≤ b * E j)
    (ht : v t = 0) (hd : ∀ j, j < t → c j * v j = d j + v (j + 1))
    (hf : ∀ j, j < t → b * x j ≤ x (j + 1) + E j)
    (hr : ∀ j, j < t → y (j + 1) + b * d j * x j ≤ b * c j * y j + E j) :
    v 0 * x 0 ≤ y 0 + E 0 := by
  suffices ∀ m j : ℕ, j + m = t → v j * x j ≤ y j + E j from this t 0 (zero_add _)
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    rw [hj, ht, zero_mul]
    exact add_nonneg hy (he _)
  | succ m ih =>
    intro j hj
    have hj' : j < t := by omega
    have hp : 0 < b * c j := mul_pos (by linarith) (lt_of_lt_of_le one_pos (hc j))
    apply (mul_le_mul_iff_right₀ hp).mp
    have hm := mul_le_mul_of_nonneg_left (hf j hj') (hv (j + 1)).1
    have hn := mul_le_mul_of_nonneg_right (hv (j + 1)).2 (he j)
    have h₁ := mul_le_mul_of_nonneg_right (hc j) (mul_nonneg (show 0 ≤ b by linarith) (he j))
    have h₂ := mul_le_mul_of_nonneg_right hb (he j)
    have h₃ := congrArg (fun z => b * z * x j) (hd j hj')
    linarith [ih (j + 1) (by omega), hr j hj', hg j, he j]

theorem infinite_bound {b : ℝ} (hb : 8 ≤ b) (f E : ℕ → ℝ) (hf : BddAbove (Set.range f))
    (he : ∀ j, 0 ≤ E j) (hg : ∀ j, E (j + 1) ≤ 4 * E j)
    (hs : ∀ j, f j ≤ f (j + 1) / b + 8 * E j) : f 0 ≤ 16 * E 0 := by
  let g (j : ℕ) := f j - 16 * E j
  obtain ⟨M, hM⟩ := hf
  have hbg : BddAbove (Set.range g) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (sub_le_self _ (mul_nonneg (by norm_num) (he j))).trans (hM (Set.mem_range_self _))
  let s := sSup (Set.range g)
  have hpos : 0 < b := by linarith
  have htop : s ≤ s / b := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    rw [le_div_iff₀ hpos]
    refine le_trans ?_ (le_csSup hbg (Set.mem_range_self (f := g) (j + 1)))
    have hh := hs j
    rw [← sub_le_iff_le_add, le_div_iff₀ hpos] at hh
    unfold g
    linarith [hg j, mul_le_mul_of_nonneg_right hb (he j)]
  rw [le_div_iff₀ hpos] at htop
  have h0 : s ≤ 0 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right hb h.le]
  exact sub_nonpos.mp ((le_csSup hbg (Set.mem_range_self (f := g) 0)).trans h0)

end Discount

end B0179
