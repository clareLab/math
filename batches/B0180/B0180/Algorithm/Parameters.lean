module

public import B0180.Algorithm.Main
public import B0180.Ram.CommandExecution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements Expression

def squaring : Statement := .assign 0 (var 0 * var 0)

def initParams (c : ℕ) : Statement :=
  .seq (.assign 0 (size + 2))
    (.seq (.forRange 3 (dimension * .const (c : ℤ)) squaring)
      (.seq (.assign 1 (2 * var 0 + 1)) (.assign 2 (2 + 2 * dimension * size))))

variable {d n : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

theorem ZeroInitialized.write {σ : State} (h : ZeroInitialized d n σ) (k : ℕ) (v : ℤ) :
    ZeroInitialized d n (σ.write 0 k v) :=
  ⟨h.1, fun j hj i => by rw [write_ne v (Or.inl hj)]; exact h.2 j hj i⟩

theorem read_write_var {σ : State} {k k' : ℕ} (v : ℤ) (h : k' ≠ k) :
    (σ.write 0 k v).arrays 0 k' = σ.arrays 0 k' :=
  write_ne v (Or.inr h)

theorem initParams_bounds {c : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) :
    1024 ≤ (n + 2) ^ 2 ^ (d * c) ∧
      ((n + 2) ^ 2 ^ (d * c) + 2) ^ 2 ≤ (n + 2) ^ (2 ^ (d * c + 1) + 2) ∧
      2 + 2 * (d * n) ≤ (n + 2) ^ 2 ^ (d * c) ∧ d * c + 1 ≤ (n + 2) ^ 2 ^ (d * c) := by
  have hcd : 4 ≤ d * c := by nlinarith
  have h2 : 2 ^ 4 ≤ 2 ^ (d * c) := Nat.pow_le_pow_right (by norm_num) hcd
  have hQ2 : 2 ^ 2 ^ (d * c) ≤ (n + 2) ^ 2 ^ (d * c) := Nat.pow_le_pow_left (by omega) _
  have hQ1 : 1024 ≤ (n + 2) ^ 2 ^ (d * c) := by
    have : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ (d * c) := Nat.pow_le_pow_right (by norm_num) h2
    have e : (2 : ℕ) ^ 2 ^ 4 = 65536 := by norm_num
    omega
  have hd1 : d < 2 ^ d := Nat.lt_two_pow_self
  have hd2 : 2 ^ (d + 1) ≤ 2 ^ (d * c) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hd3 : d + 2 ≤ 2 ^ (d * c) := by
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega
  obtain ⟨hb1, -, -⟩ := pow_bounds (n := n) (d := d) (K := 2 ^ (d * c)) hd3
  refine ⟨hQ1, ?_, hb1, ?_⟩
  · have e : (n + 2) ^ (2 ^ (d * c + 1) + 2) = ((n + 2) ^ 2 ^ (d * c) * (n + 2)) ^ 2 := by
      rw [pow_add, pow_succ 2 (d * c), pow_mul]
      ring
    rw [e]
    exact Nat.pow_le_pow_left (by nlinarith) 2
  · have h4 : d * c < 2 ^ (d * c) := Nat.lt_two_pow_self
    have h5 : 2 ^ (d * c) ≤ 2 ^ 2 ^ (d * c) := Nat.pow_le_pow_right (by norm_num)
      (Nat.lt_two_pow_self).le
    omega

def InitParamsState (s : Fin d → Equiv.Perm (Fin n)) (i : ℕ) (σ : State) : Prop :=
  σ.arrays 0 3 = i ∧ Input s σ ∧ ZeroInitialized d n σ ∧
    σ.arrays 0 0 = (((n + 2) ^ 2 ^ i : ℕ) : ℤ)

theorem spec_squaring {A M c Q : ℕ} (hA : 0 < A) (hQ : (n + 2) ^ 2 ^ (d * c) = Q)
    (hM : Q * Q + 4 * Q + 4 ≤ M) {i : ℕ} (hi : i < d * c) :
    Spec A M (2 + 2 * d * n) squaring (InitParamsState s i)
      (fun σ => σ.arrays 0 3 = i ∧ InitParamsState s (i + 1) (σ.write 0 3 (i + 1))) 22 := by
  have hpow : ∀ j ≤ d * c, (n + 2) ^ 2 ^ j ≤ Q := fun j hj => hQ ▸
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hj)
  have hQM : Q ≤ M := by nlinarith
  refine Spec.assign' hA (by omega) (by decide) fun σ ⟨h3, hin, hz, h0⟩ => ?_
  have hpi := hpow i (by omega)
  have hpi1 := hpow (i + 1) (by omega)
  have e : ((((n + 2) ^ 2 ^ i : ℕ) : ℤ) * (((n + 2) ^ 2 ^ i : ℕ) : ℤ)) =
      (((n + 2) ^ 2 ^ (i + 1) : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ 2 i, pow_mul]
    ring
  have hv : (var 0 * var 0).value σ = (((n + 2) ^ 2 ^ (i + 1) : ℕ) : ℤ) := by
    rw [value_mul, value_var, h0, e]
  refine ⟨?_, ?_⟩
  · rw [safe_mul]
    have sv := safe_var' (A := A) (M := M) (base := 2 + 2 * d * n) hA (by omega) h0
      (show (n + 2) ^ 2 ^ i ≤ M by omega)
    refine ⟨sv, sv, ?_⟩
    rw [← value_mul, hv, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (show (n + 2) ^ 2 ^ (i + 1) ≤ M by omega)
  · refine ⟨(read_write_var _ (by decide)).trans h3, ?_, (hin.write _ _ _).write _ _ _,
      (hz.write _ _).write _ _, ?_⟩
    · rw [write_self, Nat.cast_succ]
    · rw [read_write_var _ (show (0 : ℕ) ≠ 3 by decide), write_self, hv]

theorem spec_initParams {A M c Q : ℕ} (hA : 0 < A) (hQ : (n + 2) ^ 2 ^ (d * c) = Q)
    (hM : Q * Q + 4 * Q + 4 ≤ M) (hQb : 2 + 2 * (d * n) ≤ Q) (hQN : d * c + 1 ≤ Q)
    (hd : 1 ≤ d) (hc : 1 ≤ c) :
    Spec A M (2 + 2 * d * n) (initParams c) (fun σ => Input s σ ∧ ZeroInitialized d n σ)
      (fun σ => Input s σ ∧ ZeroInitialized d n σ ∧ σ.arrays 0 0 = (Q : ℤ) ∧
        σ.arrays 0 1 = 2 * (Q : ℤ) + 1 ∧ σ.arrays 0 2 = ((2 + 2 * d * n : ℕ) : ℤ))
      (100 + 52 * (d * c)) := by
  have hQM : Q ≤ M := by nlinarith
  have hQM' : (Q : ℤ) * Q + 4 * Q + 4 ≤ M := by exact_mod_cast hM
  have hQ0 : (0 : ℤ) ≤ Q := Int.natCast_nonneg Q
  have hQb' : 2 + 2 * ((d : ℤ) * n) ≤ Q := by exact_mod_cast hQb
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hdn : (n : ℤ) ≤ d * n := by nlinarith
  have hcdc : c ≤ d * c := Nat.le_mul_of_pos_left c (by omega)
  have hdc : d ≤ d * c := Nat.le_mul_of_pos_right d (by omega)
  have hdQ : (d : ℤ) ≤ Q := by exact_mod_cast (show d ≤ Q by omega)
  have hQQ : (0 : ℤ) ≤ Q * Q := by positivity
  have hbase : 2 + 2 * d * n = 2 + 2 * (d * n) := by ring
  have s1 := Spec.assign' (A := A) (M := M) (base := 2 + 2 * d * n) (k := 0) (e := size + 2)
    (P := fun σ => Input s σ ∧ ZeroInitialized d n σ)
    (Q := fun σ => InitParamsState s 0 (σ.write 0 3 0)) hA (by omega) (by decide)
    fun σ ⟨hin, hz⟩ => by
    refine ⟨?_, ?_⟩
    · rw [safe_add]
      refine ⟨safe_size hin (by omega) (by omega) (by omega), (safe_ofNat 2).2 (by omega), ?_⟩
      rw [value_size hin, value_ofNat, abs_of_nonneg (by positivity)]
      have : n + 2 ≤ M := by omega
      exact_mod_cast this
    · refine ⟨write_self _ _ _, (hin.write _ _ _).write _ _ _, (hz.write _ _).write _ _, ?_⟩
      rw [read_write_var _ (show (0 : ℕ) ≠ 3 by decide), write_self, value_add, value_size hin,
        value_ofNat]
      push_cast
      ring
  have s2 := Spec.forRange' (A := A) (M := M) (base := 2 + 2 * d * n) (k := 3) (N := d * c)
    (T := 22) (n := dimension * .const (c : ℤ)) (body := squaring)
    (P := fun σ => InitParamsState s 0 (σ.write 0 3 0))
    (I := InitParamsState s) hA (by omega) (by omega) (by simp [Expression.depth, dimension])
    (fun σ h => h)
    (fun i σ hi ⟨h3, hin, _, _⟩ => ⟨h3, by
      rw [safe_mul]
      refine ⟨safe_dimension hin (by omega) (by omega), (safe_const _).2 ?_, ?_⟩
      · rw [abs_of_nonneg (Int.natCast_nonneg c)]
        exact_mod_cast (show c ≤ M by omega)
      · rw [value_dimension hin, value_const, abs_of_nonneg (by positivity)]
        exact_mod_cast (show d * c ≤ M by omega), by
      rw [value_mul, value_dimension hin, value_const, Nat.cast_mul]⟩)
    (fun i hi => spec_squaring hA hQ hM hi)
  have s3 := Spec.assign' (A := A) (M := M) (base := 2 + 2 * d * n) (k := 1)
    (e := 2 * var 0 + 1) (P := InitParamsState s (d * c))
    (Q := fun σ => Input s σ ∧ ZeroInitialized d n σ ∧ σ.arrays 0 0 = (Q : ℤ) ∧
      σ.arrays 0 1 = 2 * (Q : ℤ) + 1) hA (by omega) (by decide) fun σ ⟨_, hin, hz, h0⟩ => by
    rw [hQ] at h0
    have hv : (2 * var 0 + 1).value σ = 2 * (Q : ℤ) + 1 := by
      rw [value_add, value_mul, value_var, h0, value_ofNat, value_ofNat]
      push_cast
      ring
    refine ⟨?_, hin.write _ _ _, hz.write _ _, ?_, ?_⟩
    · rw [safe_add, safe_mul]
      refine ⟨⟨(safe_ofNat 2).2 (by omega),
        safe_var' (A := A) (M := M) hA (by omega) h0 hQM, ?_⟩, (safe_ofNat 1).2 (by omega), ?_⟩
      · rw [value_ofNat, value_var, h0, abs_of_nonneg (by positivity)]
        push_cast
        linarith
      · rw [value_mul, value_ofNat, value_var, h0, value_ofNat, abs_of_nonneg (by positivity)]
        push_cast
        linarith
    · rw [read_write_var _ (show (0 : ℕ) ≠ 1 by decide), h0]
    · rw [write_self, hv]
  have s4 := Spec.assign' (A := A) (M := M) (base := 2 + 2 * d * n) (k := 2)
    (e := 2 + 2 * dimension * size)
    (P := fun σ => Input s σ ∧ ZeroInitialized d n σ ∧ σ.arrays 0 0 = (Q : ℤ) ∧
      σ.arrays 0 1 = 2 * (Q : ℤ) + 1)
    (Q := fun σ => Input s σ ∧ ZeroInitialized d n σ ∧ σ.arrays 0 0 = (Q : ℤ) ∧
        σ.arrays 0 1 = 2 * (Q : ℤ) + 1 ∧ σ.arrays 0 2 = ((2 + 2 * d * n : ℕ) : ℤ))
    hA (by omega) (by decide) fun σ ⟨hin, hz, h0, h1⟩ => by
    have hv : (2 + 2 * dimension * size).value σ = ((2 + 2 * d * n : ℕ) : ℤ) := by
      rw [value_add, value_mul, value_mul, value_dimension hin, value_size hin, value_ofNat]
      push_cast
      ring
    refine ⟨?_, hin.write _ _ _, hz.write _ _, ?_, ?_, ?_⟩
    · rw [safe_add, safe_mul, safe_mul]
      refine ⟨(safe_ofNat 2).2 (by omega), ⟨⟨(safe_ofNat 2).2 (by omega),
        safe_dimension hin (by omega) (by omega), ?_⟩,
        safe_size hin (by omega) (by omega) (by omega), ?_⟩, ?_⟩
      · rw [value_ofNat, value_dimension hin, abs_of_nonneg (by positivity)]
        push_cast
        linarith
      · rw [value_mul, value_ofNat, value_dimension hin, value_size hin,
          abs_of_nonneg (by positivity)]
        push_cast
        linarith
      · rw [value_ofNat, value_mul, value_mul, value_ofNat, value_dimension hin, value_size hin,
          abs_of_nonneg (by positivity)]
        push_cast
        linarith
    · rw [read_write_var _ (show (0 : ℕ) ≠ 2 by decide), h0]
    · rw [read_write_var _ (show (1 : ℕ) ≠ 2 by decide), h1]
    · rw [write_self, hv]
  refine (s1.seq (s2.seq (s3.seq s4))).of_le ?_
  simp only [length_var, size, dimension, length_memory, Expression.length]
  omega

theorem bounded_of_start {A Q : ℕ} {σ : State} (hin : Input s σ) (hz : ZeroInitialized d n σ)
    (h0 : σ.arrays 0 0 = Q) (h1 : σ.arrays 0 1 = 2 * (Q : ℤ) + 1)
    (h2 : σ.arrays 0 2 = ((2 + 2 * d * n : ℕ) : ℤ)) (hd : d ≤ Q) (hn : n ≤ Q) :
    Bounded A Q (2 + 2 * d * n) σ := by
  refine ⟨fun j hj _ i => ?_, fun i hi => ?_, h0, h1, h2⟩
  · rw [hz.2 j (by omega) i, abs_zero]
    exact Int.natCast_nonneg Q
  · rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · rw [hin.dim, Nat.abs_cast]
        exact_mod_cast hd
      · rw [hin.size, Nat.abs_cast]
        exact_mod_cast hn
    · rcases Nat.lt_or_ge i (2 + d * n) with hi3 | hi3
      · have hn0 : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            omega
          · exact h
        have ha : (i - 2) / n < d := (Nat.div_lt_iff_lt_mul hn0).2 (by
          have : i - 2 < d * n := by omega
          exact this)
        have hx : (i - 2) % n < n := Nat.mod_lt _ hn0
        have e : i = 2 + (i - 2) / n * n + (i - 2) % n := by
          have := Nat.div_add_mod (i - 2) n
          rw [Nat.mul_comm] at this
          omega
        rw [e, hin.perm ⟨_, ha⟩ ⟨_, hx⟩, Nat.abs_cast]
        exact_mod_cast (((s ⟨_, ha⟩ ⟨_, hx⟩).2).le.trans hn)
      · rw [hz.1 i hi3, abs_zero]
        exact Int.natCast_nonneg Q

theorem polyTime_of_command (alg : Command) (A c : ℕ) (hA : 3 ≤ A) (hc : 2 ≤ c)
    (hw : alg.wf A 0 = true)
    (h : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ T : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
      ¬ PairwiseCommuting s → ∀ σ : State, Input s σ → ZeroInitialized d n σ →
        (∀ (i : Fin d) (x : Fin n),
          (alg.exec ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) σ).memory
            (2 + d * n + i.1 * n + x.1) = ((correction s i x).1 : ℤ)) ∧
        alg.cost ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) σ ≤ T * (n + 1) ^ 3) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 2 * A + 10) := by
  refine polyTime_of_general (.seq (initParams c) (alg.toStatement 0)) A (by omega)
    fun d _ hd => ?_
  obtain ⟨T, hT⟩ := h d hd
  refine ⟨2 ^ (d * c + 1) + 2, 2 * d + 2 * A + 6, T + 100 + 52 * (d * c), by omega, ?_,
    fun n s hpc => ?_⟩
  · have : 2 * d + 2 * A + 5 < 2 ^ (2 * d + 2 * A + 5) := Nat.lt_two_pow_self
    rw [show 2 * d + 2 * A + 6 - 1 = 2 * d + 2 * A + 5 by omega]
    omega
  obtain ⟨hQ1, hQM, hQb, hQN⟩ := initParams_bounds (n := n) hc hd
  have hp : Params A ((n + 2) ^ (2 ^ (d * c + 1) + 2)) ((n + 2) ^ 2 ^ (d * c))
      (2 + 2 * d * n) := ⟨hQ1, hQM, by omega, by
        rw [show 2 + 2 * d * n = 2 + 2 * (d * n) by ring]; exact hQb, hA⟩
  have hpro := spec_initParams (s := s) (A := A) (M := (n + 2) ^ (2 ^ (d * c + 1) + 2)) (c := c)
    (by omega) rfl (by nlinarith [hQM]) hQb hQN (by omega) (by omega)
  refine (Spec.seq (T₂ := T * (n + 1) ^ 3) hpro ?_).of_le ?_
  · rintro σ ⟨hin, hz, h0, h1, h2⟩
    have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n (by omega)
    have hdc : d ≤ d * c := Nat.le_mul_of_pos_right d (by omega)
    have hb := bounded_of_start (A := A) hin hz h0 h1 h2 (by omega) (by omega)
    obtain ⟨g, -, hstep⟩ := Command.correct hp alg 0 σ hw hb
    obtain ⟨hout, hcost⟩ := hT n s hpc σ hin hz
    exact ⟨_, _, hstep, hcost, fun i x => by rw [State.sys_memory]; exact hout i x⟩
  · have hX : 1 ≤ (n + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero n))
    have : (T + 100 + 52 * (d * c)) * (n + 1) ^ 3 =
        T * (n + 1) ^ 3 + (100 + 52 * (d * c)) * (n + 1) ^ 3 := by ring
    rw [this]
    have : 100 + 52 * (d * c) ≤ (100 + 52 * (d * c)) * (n + 1) ^ 3 :=
      Nat.le_mul_of_pos_right _ hX
    omega

end B0180.Ram
