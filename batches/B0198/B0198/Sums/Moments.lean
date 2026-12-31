module

public import B0198.Sums.Truncation
public import B0198.Sums.Collisions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

lemma polynomial_bound (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (1 + (n : ℝ)) ^ h ≤ C * 2 ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt h (r := 2) (by norm_num)).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨(N : ℝ) ^ h + 2, by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n + 1
  · have u := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n + 1))).mp (hN (n + 1) hn)
    rw [Nat.cast_add, Nat.cast_one, add_comm, pow_succ] at u
    nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) h)
      (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  · have ht : 1 + (n : ℝ) ≤ N := by exact_mod_cast (show 1 + n ≤ N by omega)
    exact (pow_le_pow_left₀ (by positivity) ht _).trans
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

lemma small_square {f g : ℕ → ℝ} (hf : ∀ X, 0 ≤ f X)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ X in atTop, f X ^ 2 ≤ g X) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_of_upper hf fun ε hε => ?_
  filter_upwards [h, hg.eventually (gt_mem_nhds (pow_pos hε 2))] with X hfX hgX
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hfX.trans_lt hgX)

lemma indicator_square (P : Prop) : indicator P ^ 2 = indicator P := by
  unfold indicator
  split <;> simp

lemma indicator_product (P Q : Prop) :
    indicator (P ∧ Q) * indicator Q = indicator (P ∧ Q) := by
  by_cases h : Q <;> simp [indicator, h]

theorem restricted_moments : Statements.RestrictedMoments := by
  intro Ω _ P G r b h hp hb hex hm he
  obtain ⟨A, hA⟩ := hex
  obtain ⟨B, hB⟩ := hm
  obtain ⟨C, hC⟩ := he
  obtain ⟨L, hL, hl⟩ := polynomial_bound (2*h)
  let f := fun X x => (1 + (r X x : ℝ)) ^ h
  let g := fun X x => f X x * indicator (G X x ∧ P X x)
  let e := fun X x => indicator (¬ G X x)
  have hf : ∀ X x, 0 ≤ f X x := by intros; unfold f; positivity
  have good : Tendsto (fun X => 𝔼 x, g X x) atTop (𝓝 0) := by
    have hu : Tendsto (fun X => (L*C) * mass P X) atTop (𝓝 0) := by
      simpa using hp.const_mul (L*C)
    refine small_square (fun X => expect_nonneg fun x _ =>
      mul_nonneg (hf X x) (indicator_nonneg _)) hu ?_
    filter_upwards [hC] with X hx
    have hcs := expect_mul_sq_le_sq_mul_sq univ (g X) (fun x => indicator (P X x))
    have hg : ∀ x, g X x * indicator (P X x) = g X x := by
      intro x
      simp only [g, mul_assoc, indicator_product]
    simp only [hg, indicator_square] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_
      (expect_nonneg fun _ _ => indicator_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hL)
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    simp only [g, f, mul_pow, indicator_square, ← pow_mul, mul_comm h 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl _) (indicator_nonneg _)
  have bad : Tendsto (fun X => 𝔼 x, f X x * e X x) atTop (𝓝 0) := by
    have ht : Tendsto (fun X => |B| * 2 ^ (2*h) * A / b X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb
    refine small_square (fun X => expect_nonneg fun x _ =>
      mul_nonneg (hf X x) (indicator_nonneg _)) ht ?_
    filter_upwards [hA, hB, hb.eventually (eventually_ge_atTop (1 : ℝ))] with X ha hm' bx
    have hcs := expect_mul_sq_le_sq_mul_sq univ (f X) (e X)
    simp only [e, f, indicator_square, ← pow_mul, mul_comm h 2] at hcs
    have h1 : B * (1 + b X) ^ (2*h) ≤ |B| * (2 * b X) ^ (2*h) := by
      have hb' : 0 ≤ b X := by linarith
      gcongr
      · exact le_abs_self _
      · linarith
    refine hcs.trans ((mul_le_mul_of_nonneg_right (hm'.trans h1)
      (expect_nonneg fun _ _ => indicator_nonneg _)).trans ?_)
    rw [le_div_iff₀ (by linarith : 0 < b X), mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ |B| * 2 ^ (2*h)))
    unfold mass
    rw [pow_succ]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using good.add bad)
    (fun X => expect_nonneg fun x _ => mul_nonneg (hf X x) (indicator_nonneg _)) ?_
  intro X
  dsimp only
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hG : G X x <;> by_cases hP : P X x <;>
    simp [g, f, e, indicator, hG, hP]; positivity

end B0198.Sums
