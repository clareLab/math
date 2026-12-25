module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Selberg.Boundary

theorem abel_identity (z f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range N, z k * f k = (∑ k ∈ range N, z k) * f N -
      ∑ k ∈ range N, (∑ j ∈ range (k + 1), z j) * (f (k + 1) - f k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih,
      sum_range_succ (fun k => (∑ j ∈ range (k + 1), z j) * (f (k + 1) - f k)) N,
      sum_range_succ z N]
    ring

theorem abel_tendsto {z f : ℕ → ℂ} {B : ℝ} (hz : ∀ N, ‖∑ k ∈ range N, z k‖ ≤ B)
    (hf : Tendsto f atTop (𝓝 0)) {g : ℕ → ℝ} (hg : Summable g)
    (hfg : ∀ k, ‖f (k + 1) - f k‖ ≤ g k) :
    ∃ l : ℂ, Tendsto (fun N => ∑ k ∈ range N, z k * f k) atTop (𝓝 l) ∧
      ‖l‖ ≤ B * ∑' k, g k := by
  set Z : ℕ → ℂ := fun N => ∑ k ∈ range N, z k
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hz 0)
  have hterm : ∀ k, ‖Z (k + 1) * (f (k + 1) - f k)‖ ≤ B * g k := fun k => by
    rw [norm_mul]
    exact mul_le_mul (hz _) (hfg k) (norm_nonneg _) hB
  have hsum : Summable fun k => Z (k + 1) * (f (k + 1) - f k) :=
    Summable.of_norm_bounded (hg.mul_left B) hterm
  have hsn : Summable fun k => ‖Z (k + 1) * (f (k + 1) - f k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hg.mul_left B)
  have h1 : Tendsto (fun N => Z N * f N) atTop (𝓝 0) := by
    have : Tendsto (fun N => ‖Z N * f N‖) atTop (𝓝 0) := by
      have hb : ∀ N, ‖Z N * f N‖ ≤ B * ‖f N‖ := fun N => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hz N) (norm_nonneg _)
      have hfn : Tendsto (fun N => B * ‖f N‖) atTop (𝓝 0) := by
        have := (tendsto_norm_zero.comp hf).const_mul B
        simpa using this
      exact squeeze_zero (fun N => norm_nonneg _) hb hfn
    exact tendsto_zero_iff_norm_tendsto_zero.mpr this
  refine ⟨0 - ∑' k, Z (k + 1) * (f (k + 1) - f k), ?_, ?_⟩
  · exact (h1.sub (Summable.hasSum hsum).tendsto_sum_nat).congr fun N =>
      (abel_identity z f N).symm
  · rw [zero_sub, norm_neg]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hsn (hg.mul_left B)

theorem abel_tsum_bound {z f : ℕ → ℂ} {B : ℝ} (hz : ∀ N, ‖∑ k ∈ range N, z k‖ ≤ B)
    (hf : Tendsto f atTop (𝓝 0)) {g : ℕ → ℝ} (hg : Summable g)
    (hfg : ∀ k, ‖f (k + 1) - f k‖ ≤ g k) (hs : Summable fun k => z k * f k) :
    ‖∑' k, z k * f k‖ ≤ B * ∑' k, g k := by
  obtain ⟨l, hl, hb⟩ := abel_tendsto hz hf hg hfg
  rwa [tendsto_nhds_unique (Summable.hasSum hs).tendsto_sum_nat hl]

theorem pair_cancel_sum {g : ℕ → ℝ} (hg : ∀ r, g (2 * r) + g (2 * r + 1) = 0)
    (hb : ∀ m, |g m| ≤ 1) (M : ℕ) : |∑ m ∈ range M, g m| ≤ 1 := by
  have h0 : ∀ r, ∑ m ∈ range (2 * r), g m = 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, zero_add,
        hg r]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' M
  · rw [h0]
    simp
  · rw [sum_range_succ, h0, zero_add]
    exact hb _

theorem block_sum {g : ℕ → ℝ} {L : ℕ} (hL : 0 < L) (q : ℕ) :
    ∑ n ∈ range (L * q), g (n / L) = L * ∑ m ∈ range q, g m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have : ∀ x ∈ range L, g ((L * q + x) / L) = g q := fun x hx => by
      congr 1
      rw [add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (mem_range.mp hx), zero_add]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

theorem block_bound {g : ℕ → ℝ} {L : ℕ} (hL : 0 < L) {B : ℝ}
    (hB : ∀ M, |∑ m ∈ range M, g m| ≤ B) (hb : ∀ m, |g m| ≤ 1) (M : ℕ) :
    |∑ n ∈ range M, g (n / L)| ≤ L * B + L := by
  have hM : M = L * (M / L) + M % L := (Nat.div_add_mod M L).symm
  rw [hM, sum_range_add, block_sum hL]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hB _) (Nat.cast_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun x _ => hb _).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.mod_lt M hL).le

def etaSeq (i n : ℕ) : ℝ := (-1) ^ (n / 2 ^ i)

theorem etaSeq_sq (i n : ℕ) : etaSeq i n * etaSeq i n = 1 := by
  rw [etaSeq, ← pow_add, ← two_mul, pow_mul]
  simp

theorem abs_etaSeq (i n : ℕ) : |etaSeq i n| = 1 := by
  simp [etaSeq]

theorem etaSeq_sum_bound (i M : ℕ) : |∑ n ∈ range M, etaSeq i n| ≤ 2 ^ i * 1 + 2 ^ i := by
  have h := block_bound (g := fun m => (-1 : ℝ) ^ m) (L := 2 ^ i) (by positivity) (B := 1)
    (pair_cancel_sum (fun r => by rw [pow_succ, pow_mul]; simp) (fun m => by simp)) (fun m => by simp)
    M
  simpa [etaSeq] using h

theorem div_two_pow_succ (r k : ℕ) : (2 * r + 1) / 2 ^ (k + 1) = 2 * r / 2 ^ (k + 1) := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem etaSeq_mul_sum_bound {i j : ℕ} (hij : i < j) (M : ℕ) :
    |∑ n ∈ range M, etaSeq i n * etaSeq j n| ≤ 2 ^ i * 1 + 2 ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
  have hdiv : ∀ n, n / 2 ^ (i + (k + 1)) = n / 2 ^ i / 2 ^ (k + 1) := fun n => by
    rw [pow_add, Nat.div_div_eq_div_mul]
  have hg : ∀ r, (fun m : ℕ => (-1 : ℝ) ^ m * (-1) ^ (m / 2 ^ (k + 1))) (2 * r) +
      (fun m : ℕ => (-1 : ℝ) ^ m * (-1) ^ (m / 2 ^ (k + 1))) (2 * r + 1) = 0 := fun r => by
    simp only
    rw [div_two_pow_succ, pow_succ (-1 : ℝ) (2 * r), pow_mul]
    simp
  have h := block_bound (g := fun m : ℕ => (-1 : ℝ) ^ m * (-1) ^ (m / 2 ^ (k + 1)))
    (L := 2 ^ i) (by positivity) (B := 1) (pair_cancel_sum hg (fun m => by simp))
    (fun m => by simp) M
  simpa [etaSeq, hdiv] using h

def primeIndexed (ψ : ℕ → ℝ) (k : ℕ) : ℂ := if k.Prime then (ψ (Nat.count Nat.Prime k) : ℂ) else 0

theorem primeIndexed_sum (ψ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range K, primeIndexed ψ k = ((∑ n ∈ range (Nat.count Nat.Prime K), ψ n : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.count_succ, primeIndexed]
    by_cases hK : K.Prime
    · simp [hK, sum_range_succ]
    · simp [hK]

theorem primeIndexed_bound {ψ : ℕ → ℝ} {B : ℝ} (h : ∀ M, |∑ n ∈ range M, ψ n| ≤ B) (K : ℕ) :
    ‖∑ k ∈ range K, primeIndexed ψ k‖ ≤ B := by
  rw [primeIndexed_sum, Complex.norm_real, Real.norm_eq_abs]
  exact h _

end Selberg.Boundary
