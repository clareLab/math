module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0207

noncomputable section

open Real

def gridBump (h : ℝ) (j : ℤ) (s : ℝ) : ℝ :=
  smoothTransition (s / h - j) - smoothTransition (s / h - j - 1)

theorem gridBump_nonneg (h : ℝ) (j : ℤ) (s : ℝ) : 0 ≤ gridBump h j s :=
  sub_nonneg.mpr (smoothTransition.monotone (by linarith))

theorem gridBump_le_one (h : ℝ) (j : ℤ) (s : ℝ) : gridBump h j s ≤ 1 := by
  have := smoothTransition.le_one (s / h - j)
  have := smoothTransition.nonneg (s / h - j - 1)
  unfold gridBump
  linarith

theorem gridBump_eq_zero {h : ℝ} {j : ℤ} {s : ℝ} (hs : s / h ≤ j ∨ j + 2 ≤ s / h) :
    gridBump h j s = 0 := by
  unfold gridBump
  rcases hs with hs | hs
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]

theorem abs_sub_of_gridBump_ne_zero {h : ℝ} (hh : 0 < h) {j : ℤ} {s : ℝ}
    (hne : gridBump h j s ≠ 0) : |s - h * (j + 1)| ≤ h := by
  have h1 : (j : ℝ) < s / h := by
    by_contra hc
    exact hne (gridBump_eq_zero (Or.inl (not_lt.mp hc)))
  have h2 : s / h < j + 2 := by
    by_contra hc
    exact hne (gridBump_eq_zero (Or.inr (not_lt.mp hc)))
  rw [lt_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  rw [abs_le]
  constructor <;> nlinarith

theorem gridBump_zero_ne_zero {h : ℝ} {j : ℤ} (hne : gridBump h j 0 ≠ 0) :
    j = -1 := by
  have h1 : (j : ℝ) < 0 / h := by
    by_contra hc
    exact hne (gridBump_eq_zero (Or.inl (not_lt.mp hc)))
  have h2 : 0 / h < (j : ℝ) + 2 := by
    by_contra hc
    exact hne (gridBump_eq_zero (Or.inr (not_lt.mp hc)))
  rw [zero_div] at h1 h2
  have : (j : ℝ) < 0 := h1
  have : (-2 : ℝ) < j := by linarith
  have a1 : j < 0 := by exact_mod_cast ‹(j : ℝ) < 0›
  have a2 : -2 < j := by exact_mod_cast this
  omega

theorem sum_gridBump (h : ℝ) (a : ℤ) (N : ℕ) (s : ℝ) :
    ∑ k ∈ Finset.range N, gridBump h (a + k) s =
      smoothTransition (s / h - a) - smoothTransition (s / h - a - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, gridBump]
    push_cast
    ring_nf

theorem contDiff_gridBump {n : ℕ} (h : ℝ) (j : ℤ) (k : Fin n) :
    ContDiff ℝ 2 fun x : Fin n → ℝ => gridBump h j (x k) := by
  unfold gridBump
  have hk : ContDiff ℝ 2 fun x : Fin n → ℝ => x k := contDiff_apply ℝ (fun _ : Fin n => ℝ) k
  exact (smoothTransition.contDiff.comp ((hk.div_const h).sub contDiff_const)).sub
    (smoothTransition.contDiff.comp (((hk.div_const h).sub contDiff_const).sub contDiff_const))

def gridShift (N : ℕ) (j : ℕ) : ℤ := -(N : ℤ) - 2 + j

def gridWeight {n : ℕ} (h : ℝ) (N : ℕ) (l : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ k, gridBump h (gridShift N (l k)) (x k)

def gridCenter {n : ℕ} (h : ℝ) (N : ℕ) (l : Fin n → ℕ) : Fin n → ℝ :=
  fun k => h * (gridShift N (l k) + 1)

def gridIndices (n N : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (2 * N + 4)

theorem gridWeight_nonneg {n : ℕ} (h : ℝ) (N : ℕ) (l : Fin n → ℕ) (x : Fin n → ℝ) :
    0 ≤ gridWeight h N l x :=
  Finset.prod_nonneg fun k _ => gridBump_nonneg h _ (x k)

theorem sum_range_gridBump (h : ℝ) (N : ℕ) (s : ℝ) :
    ∑ j ∈ Finset.range (2 * N + 4), gridBump h (gridShift N j) s =
      smoothTransition (s / h + N + 2) - smoothTransition (s / h - N - 2) := by
  simp only [gridShift]
  rw [sum_gridBump]
  push_cast
  ring_nf

theorem sum_gridWeight {n : ℕ} (h : ℝ) (N : ℕ) (x : Fin n → ℝ) :
    ∑ l ∈ gridIndices n N, gridWeight h N l x =
      ∏ k, (smoothTransition (x k / h + N + 2) - smoothTransition (x k / h - N - 2)) := by
  rw [gridIndices]
  simp only [gridWeight]
  rw [← Finset.prod_univ_sum (t := fun _ => Finset.range (2 * N + 4))
    (f := fun k j => gridBump h (gridShift N j) (x k))]
  exact Finset.prod_congr rfl fun k _ => sum_range_gridBump h N (x k)

theorem sum_gridWeight_le_one {n : ℕ} (h : ℝ) (N : ℕ) (x : Fin n → ℝ) :
    ∑ l ∈ gridIndices n N, gridWeight h N l x ≤ 1 := by
  rw [sum_gridWeight]
  refine Finset.prod_le_one₀ (fun k _ => ?_) fun k _ => ?_
  · exact sub_nonneg.mpr (smoothTransition.monotone (by linarith))
  · have := smoothTransition.le_one (x k / h + N + 2)
    have := smoothTransition.nonneg (x k / h - N - 2)
    linarith

theorem sum_gridWeight_eq_one {n : ℕ} {h : ℝ} (hh : 0 < h) {N : ℕ} {M : ℝ} (hN : M ≤ h * N)
    {x : Fin n → ℝ} (hx : ∀ k, |x k| ≤ M) : ∑ l ∈ gridIndices n N, gridWeight h N l x = 1 := by
  rw [sum_gridWeight]
  refine Finset.prod_eq_one fun k _ => ?_
  have hxk := abs_le.mp (hx k)
  have h1 : x k / h ≤ N := by
    rw [div_le_iff₀ hh]
    linarith
  have h2 : -(N : ℝ) ≤ x k / h := by
    rw [le_div_iff₀ hh]
    linarith
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    sub_zero]

theorem gridWeight_zero {n : ℕ} {h : ℝ} {N : ℕ} {l : Fin n → ℕ}
    (hl : gridWeight h N l 0 ≠ 0) : gridCenter h N l = 0 := by
  funext k
  have hk : gridBump h (gridShift N (l k)) 0 ≠ 0 := by
    intro h0
    exact hl (Finset.prod_eq_zero (Finset.mem_univ k) h0)
  rw [gridCenter, gridBump_zero_ne_zero hk]
  simp

theorem abs_sub_sum_gridWeight_le {n : ℕ} {h : ℝ} (hh : 0 < h) {N : ℕ} {M : ℝ}
    (hN : M ≤ h * N) {x : Fin n → ℝ} (hx : ∀ k, |x k| ≤ M) (k : Fin n) :
    |x k - ∑ l ∈ (gridIndices n N).filter (fun l => gridWeight h N l 0 = 0),
      gridWeight h N l x * gridCenter h N l k| ≤ h := by
  classical
  have hfull : ∑ l ∈ (gridIndices n N).filter (fun l => gridWeight h N l 0 = 0),
      gridWeight h N l x * gridCenter h N l k =
        ∑ l ∈ gridIndices n N, gridWeight h N l x * gridCenter h N l k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h0
    · rfl
    · rw [gridWeight_zero h0]
      simp
  rw [hfull]
  have hone := sum_gridWeight_eq_one hh hN hx
  have hx' : x k = ∑ l ∈ gridIndices n N, gridWeight h N l x * x k := by
    rw [← Finset.sum_mul, hone, one_mul]
  rw [hx', ← Finset.sum_sub_distrib]
  calc |∑ l ∈ gridIndices n N,
        (gridWeight h N l x * x k - gridWeight h N l x * gridCenter h N l k)|
      ≤ ∑ l ∈ gridIndices n N,
        |gridWeight h N l x * x k - gridWeight h N l x * gridCenter h N l k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ gridIndices n N, gridWeight h N l x * h := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (gridWeight_nonneg h N l x)]
        by_cases hw : gridWeight h N l x = 0
        · rw [hw, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (gridWeight_nonneg h N l x)
          have hk : gridBump h (gridShift N (l k)) (x k) ≠ 0 := by
            intro h0
            exact hw (Finset.prod_eq_zero (Finset.mem_univ k) h0)
          exact abs_sub_of_gridBump_ne_zero hh hk
    _ = h := by rw [← Finset.sum_mul, hone, one_mul]

theorem abs_gridCenter_le {n : ℕ} {h : ℝ} (hh : 0 < h) {N : ℕ} {l : Fin n → ℕ}
    (hl : l ∈ gridIndices n N) (k : Fin n) : |gridCenter h N l k| ≤ h * (N + 2) := by
  simp only [gridIndices, Fintype.mem_piFinset, Finset.mem_range] at hl
  have h2 : ((l k : ℕ) : ℝ) + 1 ≤ 2 * N + 4 := by exact_mod_cast hl k
  have h0 : (0 : ℝ) ≤ l k := Nat.cast_nonneg _
  rw [gridCenter, gridShift, abs_mul, abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem contDiff_gridWeight {n : ℕ} (h : ℝ) (N : ℕ) (l : Fin n → ℕ) :
    ContDiff ℝ 2 (gridWeight h N l) := by
  unfold gridWeight
  exact contDiff_prod fun k _ => contDiff_gridBump h _ k

theorem hasCompactSupport_gridWeight {n : ℕ} {h : ℝ} (hh : 0 < h) (N : ℕ) (l : Fin n → ℕ) :
    HasCompactSupport (gridWeight h N l) := by
  refine HasCompactSupport.intro (K := Set.Icc (fun k => h * gridShift N (l k))
    (fun k => h * (gridShift N (l k) + 2))) isCompact_Icc fun x hx => ?_
  simp only [Set.mem_Icc, not_and_or, Pi.le_def, not_forall, not_le] at hx
  rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ k) (gridBump_eq_zero (Or.inl ?_))
    rw [div_le_iff₀ hh]
    linarith
  · refine Finset.prod_eq_zero (Finset.mem_univ k) (gridBump_eq_zero (Or.inr ?_))
    rw [le_div_iff₀ hh]
    linarith

theorem exists_bounds_gridWeight {n : ℕ} {h : ℝ} (hh : 0 < h) (N : ℕ) (l : Fin n → ℕ) :
    ∃ γ₁ γ₂ : ℝ, (∀ x, ‖fderiv ℝ (gridWeight h N l) x‖ ≤ γ₁) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (gridWeight h N l)) x‖ ≤ γ₂ := by
  have hc := contDiff_gridWeight h N l
  have hs := hasCompactSupport_gridWeight hh N l
  obtain ⟨γ₁, h1⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  have hc1 : ContDiff ℝ 1 (fderiv ℝ (gridWeight h N l)) := hc.fderiv_right (by norm_num)
  obtain ⟨γ₂, h2⟩ := (hc1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  exact ⟨γ₁, γ₂, h1, h2⟩

end

end B0207
