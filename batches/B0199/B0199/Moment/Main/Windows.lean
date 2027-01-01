module

public import B0199.Moment.DetectionDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0199.Moment

open Filter Topology

theorem eventually_rpow_le_mul {a a' c : ℝ} (h : a < a') (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, b ^ a ≤ c * b ^ a' := by
  have h1 := (tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (1 / c)
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with b hb hb0
  have e : b ^ a' = b ^ a * b ^ (a' - a) := by
    rw [← Real.rpow_add hb0]
    congr 1
    ring
  have h0 : 0 ≤ b ^ a := (Real.rpow_pos_of_pos hb0 a).le
  rw [e]
  calc b ^ a = b ^ a * (c * (1 / c)) := by field_simp
    _ ≤ b ^ a * (c * b ^ (a' - a)) := by gcongr
    _ = c * (b ^ a * b ^ (a' - a)) := by ring

theorem eventually_rpow_le_self {a : ℝ} (h : a < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, b ^ a ≤ c * b := by
  filter_upwards [eventually_rpow_le_mul h hc] with b hb
  rwa [Real.rpow_one] at hb

theorem rpow_mono_of_one_le {b : ℝ} (hb : 1 ≤ b) {a a' : ℝ} (h : a ≤ a') : b ^ a ≤ b ^ a' :=
  Real.rpow_le_rpow_of_exponent_le hb h

theorem windowList_spec (m : ℕ) :
    ∀ I ∈ windowList m, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      (1 / ((m : ℝ) + 1)) * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  intro I hI
  simp only [windowList, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hI
  rcases hI with ⟨i, hi, rfl⟩ | rfl | rfl
  · have hk1 : (1 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by
      have : 1 ≤ m - 2 := by omega
      exact_mod_cast this
    have hkm : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have : ((m - 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 2
      linarith
    have hik : (i : ℝ) + 1 ≤ ((m - 2 : ℕ) : ℝ) := by
      have : i + 1 ≤ m - 2 := by omega
      exact_mod_cast this
    set k : ℝ := ((m - 2 : ℕ) : ℝ)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_rpow_le_self (show (0.45 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 0.9 by norm_num),
      eventually_rpow_le_mul (show (0.35 : ℝ) < 0.45 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with b hb1 h45 h35
    have hge : b ^ (0.35 : ℝ) ≤ b ^ (0.45 : ℝ) := rpow_mono_of_one_le hb1 (by norm_num)
    have hl : 0 ≤ (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k := div_nonneg (by linarith) (by linarith)
    have hp : 0 ≤ b ^ (0.35 : ℝ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · show b ^ (0.35 : ℝ) ≤ b ^ (0.35 : ℝ) + i * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k)
      have : 0 ≤ (i : ℝ) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) := by positivity
      linarith
    · show b ^ (0.35 : ℝ) + (i + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) ≤ 0.9 * b
      have h1 : ((i : ℝ) + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) ≤
          k * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) := mul_le_mul_of_nonneg_right hik hl
      have h2 : k * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) =
          b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ) := by field_simp
      linarith
    · show 1 / ((m : ℝ) + 1) * b ^ (0.35 : ℝ) ≤
        b ^ (0.35 : ℝ) + (i + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) -
          (b ^ (0.35 : ℝ) + i * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k))
      have e : b ^ (0.35 : ℝ) + (i + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) -
          (b ^ (0.35 : ℝ) + i * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k)) =
          (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k := by ring
      rw [e, le_div_iff₀ (by linarith)]
      have h3 : 1 / ((m : ℝ) + 1) * k ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hm]
        exact hkm
      nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_rpow_le_self (show (0.76 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 0.9 by norm_num),
      eventually_rpow_le_mul (show (0.72 : ℝ) < 0.76 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with b hb1 h1 h2
    have h3 : b ^ (0.35 : ℝ) ≤ b ^ (0.72 : ℝ) := rpow_mono_of_one_le hb1 (by norm_num)
    have hp : 0 ≤ b ^ (0.35 : ℝ) := by positivity
    refine ⟨h3, h1, ?_⟩
    show 1 / ((m : ℝ) + 1) * b ^ (0.35 : ℝ) ≤ b ^ (0.76 : ℝ) - b ^ (0.72 : ℝ)
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_rpow_le_self (show (0.9 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 0.9 by norm_num),
      eventually_rpow_le_mul (show (0.84 : ℝ) < 0.9 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with b hb1 h1 h2
    have h3 : b ^ (0.35 : ℝ) ≤ b ^ (0.84 : ℝ) := rpow_mono_of_one_le hb1 (by norm_num)
    have hp : 0 ≤ b ^ (0.35 : ℝ) := by positivity
    refine ⟨h3, h1, ?_⟩
    show 1 / ((m : ℝ) + 1) * b ^ (0.35 : ℝ) ≤ b ^ (0.9 : ℝ) - b ^ (0.84 : ℝ)
    nlinarith

theorem lowIntervals_spec :
    ∀ I ∈ lowIntervals, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      1 * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  intro I hI
  simp only [lowIntervals, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_rpow_le_self (show (0.35 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 0.1 by norm_num)] with b hb h
    refine ⟨?_, ?_, ?_⟩
    · show b ^ (0.35 : ℝ) ≤ 0.15 * b
      linarith
    · show 0.25 * b ≤ 0.9 * b
      linarith
    · show 1 * b ^ (0.35 : ℝ) ≤ 0.25 * b - 0.15 * b
      linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_rpow_le_self (show (0.35 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 0.1 by norm_num)] with b hb h
    refine ⟨?_, ?_, ?_⟩
    · show b ^ (0.35 : ℝ) ≤ 0.6 * b
      linarith
    · show 0.7 * b ≤ 0.9 * b
      linarith
    · show 1 * b ^ (0.35 : ℝ) ≤ 0.7 * b - 0.6 * b
      linarith

end B0199.Moment
