module

public import SelbergDefinitions.Interpolation.Pieces
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

namespace Levels

variable (D : Levels) (P : ℝ)

def idx (i : ℕ) (x : ℝ) : ℕ := ⌊(x - P) / D.len P i⌋₊

variable {D P}

theorem expo_mono (hP : 1 ≤ P) {i i' : ℕ} (h : i ≤ i') : D.expo P i ≤ D.expo P i' :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right (D.mono.monotone h) (logb_nonneg one_lt_two hP))

theorem len_pos (hP : 0 < P) (i : ℕ) : 0 < D.len P i := div_pos hP (by positivity)

theorem len_eq_mul (hP : 1 ≤ P) (i : ℕ) : D.len P i = 2 ^ D.gap P i * D.len P (i+1) := by
  have h : D.expo P i ≤ D.expo P (i+1) := expo_mono hP (Nat.le_add_right i 1)
  unfold len gap
  rw [show D.expo P (i+1) = D.expo P i + (D.expo P (i+1) - D.expo P i) by omega, pow_add]
  rw [Nat.add_sub_cancel_left]
  field_simp

theorem count_mul_len (i : ℕ) : (D.count P i : ℝ) * D.len P i = P := by
  unfold count len
  push_cast
  field_simp

theorem mem_piece_iff (hP : 0 < P) {x : ℝ} (hx : P ≤ x) (i j : ℕ) :
    x ∈ D.piece P i j ↔ D.idx P i x = j := by
  have hl := len_pos (D := D) hP i
  unfold piece left idx
  rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hx) hl.le), le_div_iff₀ hl, div_lt_iff₀ hl,
    Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem idx_lt_count (hP : 0 < P) {x : ℝ} (hx : x < 2 * P) (i : ℕ) : D.idx P i x < D.count P i := by
  have hl := len_pos (D := D) hP i
  unfold idx
  apply (Nat.floor_lt' (by unfold count; positivity)).mpr
  rw [div_lt_iff₀ hl]
  have := count_mul_len (D := D) (P := P) i
  linarith

theorem idx_succ_div (hP : 1 ≤ P) (i : ℕ) (x : ℝ) :
    D.idx P (i+1) x / 2 ^ D.gap P i = D.idx P i x := by
  unfold idx
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [len_eq_mul (D := D) hP i]
  push_cast
  have hl := len_pos (D := D) (zero_lt_one.trans_le hP) (i+1)
  field_simp

theorem reached_ancestors (hP : 1 ≤ P) {x : ℝ} :
    ∀ i, D.Reached P i (D.idx P i x) → ∀ i' < i, D.Splits P i' (D.idx P i' x)
  | 0, _, i', h => absurd h (Nat.not_lt_zero _)
  | i+1, h, i', hi' => by
    obtain ⟨_, h2, h3⟩ := h
    rw [idx_succ_div hP] at h2 h3
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | rfl
    · exact reached_ancestors hP i h2 i' h'
    · exact h3

theorem exists_unique_retained (hP : 1 ≤ P) {x : ℝ} (hx : x ∈ Set.Ico P (2 * P)) :
    ∃! ij : ℕ × ℕ, D.Retained P ij.1 ij.2 ∧ x ∈ D.piece P ij.1 ij.2 := by
  classical
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let Q : ℕ → Prop := fun i => i = D.M ∨ ¬ D.Splits P i (D.idx P i x)
  have hQ : ∃ i, Q i := ⟨D.M, Or.inl rfl⟩
  let i₀ := Nat.find hQ
  have hi₀ : Q i₀ := Nat.find_spec hQ
  have hmin : ∀ i < i₀, ¬ Q i := fun i h => Nat.find_min hQ h
  have hle : i₀ ≤ D.M := Nat.find_min' hQ (Or.inl rfl)
  have hreach : ∀ i ≤ i₀, D.Reached P i (D.idx P i x) := by
    intro i
    induction i with
    | zero => intro _; exact idx_lt_count hP0 hx.2 0
    | succ i ih =>
      intro hi
      refine ⟨idx_lt_count hP0 hx.2 _, ?_, ?_⟩
      · rw [idx_succ_div hP]; exact ih (Nat.le_of_succ_le hi)
      · rw [idx_succ_div hP]
        have := hmin i hi
        simp only [Q, not_or, not_not] at this
        exact this.2
  refine ⟨(i₀, D.idx P i₀ x), ⟨⟨hle, hreach i₀ le_rfl, fun h => ?_⟩, ?_⟩, ?_⟩
  · rcases hi₀ with h' | h'
    · exact absurd h' (Nat.ne_of_lt h)
    · exact h'
  · exact (mem_piece_iff hP0 hx.1 _ _).mpr rfl
  · rintro ⟨i, j⟩ ⟨⟨hiM, hr, hns⟩, hmem⟩
    have hj : D.idx P i x = j := (mem_piece_iff hP0 hx.1 _ _).mp hmem
    subst hj
    rcases lt_trichotomy i i₀ with h | h | h
    · have := hmin i h
      simp only [Q, not_or, not_not] at this
      exact absurd this.2 (hns (lt_of_lt_of_le h hle))
    · simp [h]
    · have hs := reached_ancestors hP i hr i₀ h
      rcases hi₀ with h' | h'
      · omega
      · exact absurd hs h'

theorem admissible_of_reached (_hP : 1 ≤ P) (h0 : ∀ j < D.count P 0, D.Admissible P 0 j) :
    ∀ i j, D.Reached P i j → D.Admissible P i j
  | 0, j, h => h0 j h
  | _+1, j, h => h.2.2 j h.1 rfl

theorem left_ge (hP : 0 < P) (i j : ℕ) : P ≤ D.left P i j := by
  unfold left
  have := len_pos (D := D) hP i
  nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem right_le (hP : 0 < P) {i j : ℕ} (hj : j < D.count P i) :
    D.left P i j + D.len P i ≤ 2 * P := by
  unfold left
  have hl := len_pos (D := D) hP i
  have hc := count_mul_len (D := D) (P := P) i
  have : ((j:ℝ) + 1) ≤ D.count P i := by exact_mod_cast hj
  nlinarith

theorem rpow_expo_le (hP : 1 ≤ P) (i : ℕ) : (2:ℝ) ^ D.expo P i ≤ P ^ D.u i := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hnn : 0 ≤ D.u i := D.nonneg.trans (D.mono.monotone (Nat.zero_le i))
  have h1 : (D.expo P i : ℝ) ≤ D.u i * Real.logb 2 P :=
    Nat.floor_le (mul_nonneg hnn (logb_nonneg one_lt_two hP))
  calc (2:ℝ) ^ D.expo P i = (2:ℝ) ^ (D.expo P i : ℝ) := (rpow_natCast _ _).symm
    _ ≤ (2:ℝ) ^ (D.u i * Real.logb 2 P) := rpow_le_rpow_of_exponent_le one_le_two h1
    _ = P ^ D.u i := by
      rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb two_pos (by norm_num) hP0]

end Levels

end Selberg.Interpolation
