module

public import B0179.Machine.Run

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

variable {M : Machine} {m T : ℕ} {β : ℝ}

theorem Computes.output_last (h : M.Computes m T β) :
    M.output 32 (M.initial m) (T + T + 1) = 32 * β := by
  have H (j : ℕ) (hj : j ≤ T) :
      M.output 32 (M.initial m) (T + (T - j)) = 32 ^ j * β := by
    induction hj using Nat.decreasingInduction with
    | self => simpa using h.value
    | of_succ j hj ih =>
      rw [show T + (T - j) = T + (T - (j + 1)) + 1 by omega, output,
        h.divide j hj, ih, Label.factor, show Label.divide.increment = 0 by rfl, pow_succ]
      ring
  have h₀ := H 0 (Nat.zero_le _)
  rw [Nat.sub_zero, pow_zero, one_mul] at h₀
  rw [output, h.exit, h₀, Label.factor, show Label.plain.increment = 0 by rfl, zero_mul, add_zero]

theorem output_integral (M : Machine) (m j : ℕ) :
    ∃ d : ℕ, (d : ℝ) = 32 ^ j * M.output 32 (M.initial m) j := by
  induction j with
  | zero => exact ⟨0, by simp [output]⟩
  | succ j ih =>
    obtain ⟨d, hd⟩ := ih
    rw [output]
    cases (M.edgeAt (M.initial m) j).label
    case plain => use 1024 * d; simp [Label.factor, Label.increment, hd, pow_succ]; ring
    case add =>
      use 1024 * d + 32 ^ (j + 1) * 32 ^ (j + 1)
      simp [Label.factor, Label.increment, hd, pow_succ]
      ring
    case halve => use 512 * d; simp [Label.factor, Label.increment, hd, pow_succ]; ring
    use d
    simp [Label.factor, Label.increment, hd, pow_succ]
    ring

structure Multiplicity (M : Machine) (m t : ℕ) (β : ℝ) where
  start : ℕ
  result : ℕ
  primary : ℕ → ℕ
  secondary : ℕ → ℕ
  ratio : (result : ℝ) = β * start
  entry : primary 0 = 32 ^ m * start
  final : secondary t = 32 * (32 ^ m * result)
  primary_step : ∀ j < t, primary (j + 1) = 32 * primary j
  secondary_step : ∀ j < t, match (M.edgeAt (M.initial m) j).label with
    | .plain => secondary (j + 1) = 32 * secondary j
    | .add => secondary (j + 1) = 32 * secondary j + 32 * primary j
    | .halve => secondary (j + 1) = 16 * secondary j
    | .divide => secondary j = 32 * secondary (j + 1)

theorem Computes.multiplicity (h : M.Computes m T β) (C : ℝ) :
    ∃ d : Multiplicity M m (T + T + 1) β, C < d.start := by
  let t := T + T + 1
  obtain ⟨c, hc⟩ := exists_nat_gt C
  choose w hw using M.output_integral m
  let P := 32 ^ (t + 1) * c
  let Z := w t * c
  let X (j : ℕ) := 32 ^ j * (32 ^ m * P)
  let Y (j : ℕ) := w j * 32 ^ (t + 1 - j) * c * 32 ^ m
  have hz : (Z : ℝ) = β * P := by
    simp only [Z, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hw]
    rw [show M.output 32 (M.initial m) t = 32 * β from h.output_last, pow_succ]
    ring
  have hy (j : ℕ) (hj : j ≤ t) :
      (Y j : ℝ) = M.output 32 (M.initial m) j * (32 ^ m * P) := by
    simp only [Y, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hw]
    have hp : (32 : ℝ) ^ (t + 1) = 32 ^ j * 32 ^ (t + 1 - j) := by
      rw [← pow_add, show j + (t + 1 - j) = t + 1 by omega]
    rw [hp]
    ring
  refine ⟨⟨P, Z, X, Y, hz, by simp [X], ?_, ?_, ?_⟩, ?_⟩
  · have H := hy t le_rfl
    rw [show M.output 32 (M.initial m) t = 32 * β from h.output_last] at H
    have H' : (Y t : ℝ) = 32 * (32 ^ m * Z) := by rw [H, hz]; ring
    exact_mod_cast H'
  · intro j _
    unfold X
    ring
  · intro j hj
    have H := hy (j + 1) hj
    rw [output, add_mul, mul_assoc, ← hy j hj.le] at H
    have hx : (X j : ℝ) = 32 ^ j * (32 ^ m * P) := by simp [X]
    cases hl : (M.edgeAt (M.initial m) j).label <;>
      simp only [hl, Label.factor, Label.increment] at H
    · have h' : (Y (j + 1) : ℝ) = 32 * Y j := by linarith
      exact_mod_cast h'
    · rw [pow_succ] at H
      have h' : (Y (j + 1) : ℝ) = 32 * Y j + 32 * X j := by linarith
      exact_mod_cast h'
    · have h' : (Y (j + 1) : ℝ) = 16 * Y j := by linarith
      exact_mod_cast h'
    · have h' : (Y j : ℝ) = 32 * Y (j + 1) := by linarith
      exact_mod_cast h'
  · exact hc.trans_le (by exact_mod_cast (show c ≤ P from Nat.le_mul_of_pos_left c
      (by positivity)))

end B0179.Machine
