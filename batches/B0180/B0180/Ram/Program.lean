module

public import B0180.Ram.Value
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements B0180.Statements.WordRam

theorem pow_le_two_pow {n K c w : ℕ} (hc : 1 ≤ c)
    (hw : (K + c) * (Nat.log 2 (n + 2) + 1) ≤ w) :
    2 ^ (c - 1) * (n + 2) ^ K ≤ 2 ^ (w - 1) := by
  set L := Nat.log 2 (n + 2)
  have h1 : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (n + 2) ^ K ≤ 2 ^ (K * (L + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1.le K
  have h3 : c - 1 + K * (L + 1) ≤ w - 1 := by
    rw [add_mul] at hw
    have hc' : c ≤ c * (L + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
    omega
  calc 2 ^ (c - 1) * (n + 2) ^ K ≤ 2 ^ (c - 1) * 2 ^ (K * (L + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 ^ (c - 1 + K * (L + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) h3

theorem polyTime_of_spec {width : ℕ → ℕ} {A : ℕ} {body : Statement}
    (h : ∀ d : ℕ, 2 ≤ d → ∃ K c T : ℕ, width d = K + c ∧
      1 ≤ K ∧ 2 * d + 2 * A + 4 < 2 ^ (c - 1) ∧
      ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)) (mem : ℕ → ℤ),
        mem 0 = d → mem 1 = n → (∀ i x, mem (2 + i.1 * n + x.1) = ((s i x).1 : ℤ)) →
        (∀ a, 2 + d * n ≤ a → mem a = 0) →
        Spec A ((n + 2) ^ K) (2 + 2 * d * n) body (fun σ => σ = ⟨mem, fun _ _ => 0⟩)
          (fun σ => ∃ t : Fin d → Equiv.Perm (Fin n),
            (∀ i x, σ.memory (2 + d * n + i.1 * n + x.1) = ((t i x).1 : ℤ)) ∧
            PairwiseCommuting t ∧ CorrectionEstimates s t n)
          (T * (n + 1) ^ 3)) :
    CorrectionProgram width := by
  refine ⟨program A body, fun d hd => ?_⟩
  obtain ⟨K, c, T, heq, hK, hc, hspec⟩ := h d hd
  refine ⟨T + 9, fun n s w cfg hw hpc hst h0 h1 hin hz => ?_⟩
  rw [heq] at hw
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      simp at hc
    · exact h
  have hpow := pow_le_two_pow (n := n) hc1 hw
  set M := (n + 2) ^ K with hMdef
  have hnM : n + 2 ≤ M := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) hK
  have hM1 : 1 ≤ M := by omega
  have hb : (M + 1) * (A + 1) ≤ (2 * A + 2) * M := by
    calc (M + 1) * (A + 1) ≤ (M + M) * (A + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * A + 2) * M := by ring
  have hdn : 2 * d * n ≤ 2 * d * M := Nat.mul_le_mul_left _ (by omega)
  have e1 : 2 + 2 * d * n + (M + 1) * (A + 1) ≤ (2 * d + 2 * A + 4) * M := by
    calc 2 + 2 * d * n + (M + 1) * (A + 1) ≤ (2 * d * M + 2 * M) + (2 * A + 2) * M :=
          Nat.add_le_add (by omega) hb
      _ = (2 * d + 2 * A + 4) * M := by ring
  have e2 : (2 * d + 2 * A + 4) * M < 2 ^ (c - 1) * M := Nat.mul_lt_mul_of_pos_right hc hM1
  have hnat : 2 + 2 * d * n + (M + 1) * (A + 1) < 2 ^ (w - 1) :=
    lt_of_le_of_lt e1 (lt_of_lt_of_le e2 hpow)
  have hc2 : 1 ≤ 2 ^ (c - 1) := Nat.one_le_two_pow
  have hd2 : d < 2 ^ (w - 1) := by
    have : 2 ^ (c - 1) ≤ 2 ^ (c - 1) * M := Nat.le_mul_of_pos_right _ hM1
    omega
  have hn2 : n < 2 ^ (w - 1) := by
    have : M ≤ 2 ^ (c - 1) * M := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hwZ : ((2 + 2 * d * n : ℕ) : ℤ) + ((M : ℕ) + 1) * (A + 1) < 2 ^ (w - 1) := by
    exact_mod_cast hnat
  have hdZ : (d : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hd2
  have hnZ : (n : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hn2
  obtain ⟨k, hk, hhalt, σ', ⟨t, hout, hpc', hE, hO⟩, hmem⟩ :=
    run_program_of_spec hwZ hdZ hnZ hst hpc h0 h1 hz (hspec n s cfg.memory h0 h1 hin hz)
  refine ⟨k, ?_, hhalt, t, fun i x => ?_, hpc', hE, hO⟩
  · have hp : 1 ≤ (n + 1) ^ 3 := pow_pos (Nat.succ_pos n) 3
    calc k ≤ T * (n + 1) ^ 3 + 9 := hk
      _ ≤ T * (n + 1) ^ 3 + 9 * (n + 1) ^ 3 := by omega
      _ = (T + 9) * (n + 1) ^ 3 := by ring
  · have hi : i.1 * n + x.1 < d * n := by
      calc i.1 * n + x.1 < i.1 * n + n := by omega
        _ = (i.1 + 1) * n := by ring
        _ ≤ d * n := Nat.mul_le_mul_right n i.2
    have e : 2 * d * n = 2 * (d * n) := mul_assoc 2 d n
    rw [hmem _ (by omega), hout i x]

end B0180.Ram
