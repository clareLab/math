module

public import B0185.Arrays.Expectation

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem T_le_array (hP : IsLaw P) {k : ℕ} (hk : 0 < k) {u : ℝ} (h : ArrayPasses P k u) :
    T P ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * u)) := by
  obtain ⟨r, -, -, -, hr⟩ := array_extension hP hk h
  exact (T_le r).trans hr

theorem T_zero_of_arrays (hP : IsLaw P) {c : ℝ}
    (h : ∀ᶠ k : ℕ in atTop, ArrayPasses P k (c / k)) : T P = 0 := by
  have hcont : Continuous fun t : ℝ =>
      2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * t)) :=
    continuous_const.mul ((continuous_entropyModulus _).comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have hlim : Tendsto (fun k : ℕ =>
      2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * (c / k)))) atTop (𝓝 0) := by
    have h0 := (hcont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat c)
    simp only [mul_zero, Real.sqrt_zero, entropyModulus_zero] at h0
    exact h0
  have hev : ∀ᶠ k : ℕ in atTop,
      T P ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * (c / k))) := by
    filter_upwards [h, eventually_gt_atTop 0] with k hk hk0
    exact T_le_array hP hk0 hk
  exact le_antisymm (ge_of_tendsto hlim hev) (T_nonneg P)

theorem cellCount_pos (hP : IsLaw P) : 1 ≤ cellCount P := by
  obtain ⟨z, -⟩ := exists_pos_of_isLaw hP
  exact Fintype.card_pos_iff.mpr ⟨z⟩

theorem T_zero_of_arrayTests (hP : IsLaw P) (h : ArrayTests P) : T P = 0 := by
  refine T_zero_of_arrays hP (c := 50 * cellCount P) ?_
  filter_upwards [eventually_ge_atTop 4] with k hk
  exact h k hk

theorem T_zero_of_sharpArrayTests (hP : IsLaw P) (h : SharpArrayTests P) : T P = 0 := by
  refine T_zero_of_arrays hP (c := 4) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact h k hk

theorem arrayTests_of_linearTests (hP : IsLaw P) (h : LinearTests P) : ArrayTests P := by
  intro k hk
  obtain ⟨a, ha, hd⟩ := linear_array hP (by omega) (h k hk)
  refine ⟨a, ha, hd.trans ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd1 : (1 : ℝ) ≤ cellCount P := by exact_mod_cast cellCount_pos hP
  rw [div_le_div_iff₀ hk' hk']
  nlinarith

theorem T_zero_of_linearTests (hP : IsLaw P) (h : LinearTests P) : T P = 0 :=
  T_zero_of_arrayTests hP (arrayTests_of_linearTests hP h)

omit [Fintype A] [Fintype B] in
theorem T_zero_of_independent
    (h : ∀ δ : ℝ, 0 < δ → ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.costT < δ) :
    T P = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (T_nonneg P)
  obtain ⟨r, -, hr⟩ := h δ hδ
  linarith [T_le r]

end B0185
