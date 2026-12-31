module

public import B0197.Flatness.Cells
public import B0197.Profile.Dichotomy

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem eventually_cellEnergy_lt (hk : 0 < k) {b : ℕ → Test k} (hb : ∀ n, b n ∈ testBall k)
    {c : ℕ → Heis k × ℤ}
    (hnc : ∀ (s r : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ IsComparable (c ∘ ψ) (listedSystem b s r ∘ ψ))
    (J : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q : CellIndex k, |q.1 + (c n).2| ≤ J →
      heisDist (cellCenter q) (c n).1 ≤ R * 2 ^ (c n).2 → cellEnergy (b n) q < ε := by
  have : Fact (0 < k) := ⟨hk⟩
  by_contra hcon
  rw [not_eventually] at hcon
  have hcon' : ∃ᶠ n in atTop, ∃ q : CellIndex k, |q.1 + (c n).2| ≤ J ∧
      heisDist (cellCenter q) (c n).1 ≤ R * 2 ^ (c n).2 ∧ ε ≤ cellEnergy (b n) q := by
    refine hcon.mono fun n hn => ?_
    push Not at hn
    exact hn
  obtain ⟨φ₁, hφ₁, hbad⟩ := extraction_of_frequently_atTop hcon'
  choose q hqJ hqR hqE using hbad
  set s : ℕ := ⌈ε⁻¹⌉₊
  have hs : 1 / ((s : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := Nat.le_ceil ε⁻¹
    have h2 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have hs0 : 0 < 1 / ((s : ℝ) + 1) := by positivity
  have hlist : ∀ n, ∃ r : ℕ, (r : ℝ) * (1 / ((s : ℝ) + 1)) < cellCount k ∧
      listedCell (b (φ₁ n)) (1 / ((s : ℝ) + 1)) r = q n := fun n =>
    exists_listedCell_eq hk (hb (φ₁ n)) hs0 (hs.trans (hqE n))
  choose r hrN hrq using hlist
  set M : ℕ := ⌈cellCount k * ((s : ℝ) + 1)⌉₊
  have hrM : ∀ n, r n < M := fun n => by
    have h1 := hrN n
    have h2 : (r n : ℝ) < cellCount k * ((s : ℝ) + 1) := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)] at h1
      exact h1
    have h3 : (r n : ℝ) < M := h2.trans_le (Nat.le_ceil _)
    exact_mod_cast h3
  have hoff : ∀ n, -(J : ℤ) ≤ (q n).1 + (c (φ₁ n)).2 ∧ (q n).1 + (c (φ₁ n)).2 ≤ J := fun n =>
    abs_le.1 (hqJ n)
  let f : ℕ → Finset.range M ×ˢ Finset.Icc (-(J : ℤ)) J := fun n =>
    ⟨(r n, (q n).1 + (c (φ₁ n)).2),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (hrM n), Finset.mem_Icc.2 (hoff n)⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber f
  have hfr : ∃ᶠ n in atTop, f n = t :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht)
  obtain ⟨φ₂, hφ₂, hφ₂t⟩ := extraction_of_frequently_atTop hfr
  have hr : ∀ n, r (φ₂ n) = (t : ℕ × ℤ).1 := fun n =>
    congrArg (fun u : Finset.range M ×ˢ Finset.Icc (-(J : ℤ)) J => (u : ℕ × ℤ).1) (hφ₂t n)
  have ha : ∀ n, (q (φ₂ n)).1 + (c (φ₁ (φ₂ n))).2 = (t : ℕ × ℤ).2 := fun n =>
    congrArg (fun u : Finset.range M ×ˢ Finset.Icc (-(J : ℤ)) J => (u : ℕ × ℤ).2) (hφ₂t n)
  set c' := listedSystem b s (t : ℕ × ℤ).1
  have hc' : ∀ n, c' (φ₁ (φ₂ n)) = (cellCenter (q (φ₂ n)), -(q (φ₂ n)).1) := fun n => by
    simp only [c', listedSystem]
    rw [← hr n, hrq (φ₂ n)]
  have hmem : ∀ n, relativeCenter c c' (φ₁ (φ₂ n)) ∈ closedBall (1 : Heis k) R := fun n => by
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, relativeCenter, relativeShift, hc' n,
      heisDist_one_dilation_eq hk (zpow_pos two_pos _), ← heisDist_eq_one_left, zpow_neg,
      inv_mul_le_iff₀ (zpow_pos two_pos _), mul_comm]
    exact hqR (φ₂ n)
  obtain ⟨q₀, -, φ₃, hφ₃, hlim⟩ := (isCompact_closedBall (1 : Heis k) R).tendsto_subseq hmem
  refine hnc s (t : ℕ × ℤ).1 (φ₁ ∘ φ₂ ∘ φ₃) (hφ₁.comp (hφ₂.comp hφ₃))
    ⟨⟨(t : ℕ × ℤ).2, fun n => ?_⟩, q₀, hlim⟩
  show (c (φ₁ (φ₂ (φ₃ n)))).2 - (c' (φ₁ (φ₂ (φ₃ n)))).2 = _
  rw [hc' (φ₃ n), ← ha (φ₃ n)]
  ring

theorem scale_le_of_abs_le {i m : ℤ} {J : ℕ} (h : |i + m| ≤ J) :
    scale i ≤ (2 : ℝ) ^ (J : ℤ) * 2 ^ m := by
  rw [← zpow_add₀ two_ne_zero, scale]
  have := (abs_le.1 h).1
  exact zpow_le_zpow_right₀ one_le_two (by omega)

theorem eventually_layerComponent_sq_le (hk : 0 < k) {b : ℕ → Test k}
    (hb : ∀ n, b n ∈ testBall k) {c : ℕ → Heis k × ℤ}
    (hnc : ∀ (s r : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ IsComparable (c ∘ ψ) (listedSystem b s r ∘ ψ))
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (J : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |i + (c n).2| ≤ J → ∀ x : Heis k,
      heisDist (c n).1 x ≤ R * 2 ^ (c n).2 → layerComponent i p (b n i) x ^ 2 ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_cell_layerComponent_sq_le hk p
  filter_upwards [eventually_cellEnergy_lt hk hb hnc J
    ((√(2 * k) + 4) * (2 : ℝ) ^ (J : ℤ) + R) (ε := ε / (C + 1)) (by positivity)]
    with n hn i hi x hx
  obtain ⟨q, hq1, hqd, hqf⟩ := hC (b n) i x
  have hsc := scale_le_of_abs_le hi
  have hm := zpow_pos (two_pos : (0 : ℝ) < 2) (c n).2
  have hd : heisDist (cellCenter q) (c n).1 ≤
      ((√(2 * k) + 4) * (2 : ℝ) ^ (J : ℤ) + R) * 2 ^ (c n).2 := by
    have h1 := heisDist_triangle hk (cellCenter q) x (c n).1
    rw [heisDist_comm x] at h1
    have h2 : (√(2 * k) + 4) * scale i ≤ (√(2 * k) + 4) * ((2 : ℝ) ^ (J : ℤ) * 2 ^ (c n).2) :=
      mul_le_mul_of_nonneg_left hsc (by positivity)
    nlinarith
  have hE := hn q (by rw [hq1]; exact hi) hd
  calc layerComponent i p (b n i) x ^ 2 ≤ C * cellEnergy (b n) q := hqf
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hE.le hC0
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end

end B0197
