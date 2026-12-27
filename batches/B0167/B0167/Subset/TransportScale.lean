module

public import B0167.Subset.ChainExpectation
public import B0167.Subset.Kernel
public import B0167.Subset.Tail
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

def scale (n m j : ℕ) : ℕ := ⌈(2 : ℝ) ^ (j - 1) * n / m⌉₊

theorem le_scale (n m j : ℕ) : (2 : ℝ) ^ (j - 1) * n / m ≤ scale n m j := Nat.le_ceil _

theorem scale_lt {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (scale n m j : ℝ) < (2 : ℝ) ^ (j - 1) * n / m + 1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem one_le_scale {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (j : ℕ) : 1 ≤ scale n m j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) * n / m := by
    rw [le_div_iff₀ hm0, one_mul]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h2 : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ one_le_two
    nlinarith
  have := (le_scale n m j)
  exact_mod_cast h1.trans this

theorem two_pow_le_scale_mul {m : ℕ} (hm : 1 ≤ m) (hn : 0 < n) (j : ℕ) :
    (2 : ℝ) ^ (j - 1) ≤ (m : ℝ) / n * scale n m j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := le_scale n m j
  rw [div_le_iff₀ hm0] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  linarith

theorem exists_scale_gt {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ j, 1 ≤ j ∧ n < 2 * scale n m j := by
  refine ⟨n + 1, by omega, ?_⟩
  have hn : 0 < n := by omega
  have h1 := two_pow_le_scale_mul (n := n) hm hn (n + 1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast this
  simp only [Nat.add_sub_cancel] at h1
  have h3 : (m : ℝ) / n ≤ 1 := (div_le_one hn0).2 hmn'
  have h4 : (n : ℝ) + 1 ≤ scale n m (n + 1) := by
    have h5 : (m : ℝ) / n * scale n m (n + 1) ≤ scale n m (n + 1) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) h3
    linarith
  have : (n : ℝ) < 2 * scale n m (n + 1) := by linarith
  exact_mod_cast this

def topLevel (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : ℕ :=
  Nat.find (exists_scale_gt (n := n) hm hmn)

theorem topLevel_spec {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    1 ≤ topLevel n m hm hmn ∧ n < 2 * scale n m (topLevel n m hm hmn) :=
  Nat.find_spec (exists_scale_gt (n := n) hm hmn)

theorem scale_le_of_lt_topLevel {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < topLevel n m hm hmn) : 2 * scale n m j ≤ n := by
  have := Nat.find_min (exists_scale_gt (n := n) hm hmn) hj
  push Not at this
  exact this hj1

def chainKernel (v : Fin n → Pt n) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (j : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if h : 1 ≤ j ∧ 2 * scale n m j ≤ n then
    clusterKernel (Classical.choose (sum_clusterKernel_mul_le (v := v) (K := scale n m j)
      (one_le_scale hm hmn j) (by omega) (by omega)))
  else fun _ _ => (n : ℝ)⁻¹

theorem chainKernel_spec (v : Fin n → Pt n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {j : ℕ}
    (h : 1 ≤ j ∧ 2 * scale n m j ≤ n) :
    (∀ x y, chainKernel v m hm hmn j x y ≤ ((scale n m j : ℕ) : ℝ)⁻¹) ∧
      (∀ x y, 0 ≤ chainKernel v m hm hmn j x y) ∧
      (∀ x, ∑ y, chainKernel v m hm hmn j x y = 1) ∧
      (∀ y, ∑ x, chainKernel v m hm hmn j x y = 1) ∧
      ∑ x, ∑ y, chainKernel v m hm hmn j x y * ‖v x - v y‖ ^ 2 ≤
        36 * ∑ x, radius v (scale n m j) x ^ 2 := by
  have hspec := Classical.choose_spec (sum_clusterKernel_mul_le (v := v) (K := scale n m j)
    (one_le_scale hm hmn j) (by omega) (by omega))
  set cl := Classical.choose (sum_clusterKernel_mul_le (v := v) (K := scale n m j)
    (one_le_scale hm hmn j) (by omega) (by omega))
  have e : chainKernel v m hm hmn j = clusterKernel cl := by
    unfold chainKernel
    exact dite_eq_left h
  rw [e]
  refine ⟨clusterKernel_le (one_le_scale hm hmn j) hspec.1, clusterKernel_nonneg cl,
    sum_clusterKernel cl, fun y => ?_, hspec.2⟩
  simp_rw [clusterKernel_symm cl _ y]
  exact sum_clusterKernel cl y

theorem chainKernel_top (v : Fin n → Pt n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x y : Fin n) :
    chainKernel v m hm hmn (topLevel n m hm hmn) x y = (n : ℝ)⁻¹ := by
  have e : chainKernel v m hm hmn (topLevel n m hm hmn) = fun _ _ => (n : ℝ)⁻¹ := by
    unfold chainKernel
    refine dite_eq_right ?_
    have := (topLevel_spec (n := n) hm hmn).2
    omega
  rw [e]

theorem isStochasticFrom_chainKernel (v : Fin n → Pt n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (J : ℕ) : IsStochasticFrom (chainKernel v m hm hmn) J := by
  intro i _ _
  by_cases h : 1 ≤ i ∧ 2 * scale n m i ≤ n
  · obtain ⟨-, h0, h1, h2, -⟩ := chainKernel_spec v hm hmn h
    exact ⟨h0, h1, h2⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e : chainKernel v m hm hmn i = fun _ _ => (n : ℝ)⁻¹ := by
      unfold chainKernel
      exact dite_eq_right h
    rw [e]
    refine ⟨fun _ _ => inv_nonneg.2 hn.le, fun _ => ?_, fun _ => ?_⟩ <;>
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'

end

end B0167
