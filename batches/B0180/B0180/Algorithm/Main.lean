module

public import B0180.Algorithm.Copy
public import B0180.Ram.Monotone
public import B0180.Ram.Frame
public import B0180.Cover.ConstantUpper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements Expression

def mainProgram (general : Statement) : Statement :=
  .seq commuteTest (.ite (var 3) general copyOutput)

theorem pow_bounds {n d K : ℕ} (hK : d + 2 ≤ K) :
    2 + 2 * (d * n) ≤ (n + 2) ^ K ∧ d + 3 ≤ (n + 2) ^ K ∧ n + 3 ≤ (n + 2) ^ K := by
  have h1 : (n + 2) ^ (d + 2) ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) hK
  have h2 : 2 ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have h3 : d < 2 ^ d := Nat.lt_two_pow_self
  have h4 : (n + 2) ^ 2 * (d + 1) ≤ (n + 2) ^ K := by
    calc (n + 2) ^ 2 * (d + 1) ≤ (n + 2) ^ 2 * (n + 2) ^ d := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 2) ^ (d + 2) := by ring
      _ ≤ (n + 2) ^ K := h1
  have h5 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [h5] at h4
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (n * n * d), Nat.zero_le (n * d)]

theorem changeCount_self {d n : ℕ} (s : Fin d → Equiv.Perm (Fin n)) : changeCount s s = 0 :=
  Nat.card_eq_zero.2 (Or.inl ⟨fun p => p.2 rfl⟩)

theorem defectCount_eq_zero {d n : ℕ} {s : Fin d → Equiv.Perm (Fin n)}
    (h : PairwiseCommuting s) : defectCount s = 0 := by
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun p => p.2.2 ?_⟩)
  have := congrArg (fun g : Equiv.Perm (Fin n) => g p.1.1) (h p.1.2.1 p.1.2.2)
  simpa [Equiv.Perm.mul_apply] using this

def ZeroInitialized (d n : ℕ) (σ : State) : Prop :=
  (∀ a, 2 + d * n ≤ a → σ.memory a = 0) ∧ ∀ j, j ≠ 0 → ∀ i, σ.arrays j i = 0

theorem commuteTest_writesArray {j : ℕ} (hj : j ≠ 0) : commuteTest.writesArray j = false := by
  simp [commuteTest, commuteMiddle, commuteInner, commuteBody, Statement.forRange,
    Statement.assign, Statement.writesArray, Ne.symm hj]

theorem zeroInitialized_commuteTest {d n A M base k : ℕ} {σ σ' : State}
    (h : BigStep A M base commuteTest σ k σ') (hz : ZeroInitialized d n σ) :
    ZeroInitialized d n σ' :=
  ⟨fun a ha => by rw [h.memory_eq rfl]; exact hz.1 a ha, fun j hj i => by
    rw [h.arrays_eq j (commuteTest_writesArray hj)]; exact hz.2 j hj i⟩

theorem polyTime_of_general {width : ℕ → ℕ} (general : Statement) (A : ℕ) (hA : 0 < A)
    (h : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ K c T : ℕ,
      width d = K + d + 2 + c ∧ 2 * d + 2 * A + 4 < 2 ^ (c - 1) ∧
      ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)), ¬ PairwiseCommuting s →
        Spec A ((n + 2) ^ K) (2 + 2 * d * n) general
          (fun σ => Input s σ ∧ ZeroInitialized d n σ)
          (fun σ => ∀ (i : Fin d) (x : Fin n),
            σ.memory (2 + d * n + i.1 * n + x.1) = ((correction s i x).1 : ℤ))
          (T * (n + 1) ^ 3)) :
    CorrectionProgram width := by
  refine polyTime_of_spec (A := A) (body := mainProgram general) fun d hd => ?_
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, c, T, heq, hc, hgen⟩ := h d hd
  refine ⟨K + d + 2, c, T + 200 * (d + 1) ^ 2 + 130 * (d + 1) + 20, heq,
    by omega, hc, fun n s mem h0 h1 hin hz => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := pow_bounds (n := n) (d := d) (K := K + d + 2) (by omega)
  have hbase : 2 + 2 * d * n = 2 + 2 * (d * n) := by ring
  have hKM : (n + 2) ^ K ≤ (n + 2) ^ (K + d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hinput : Input s ⟨mem, fun _ _ => 0⟩ := ⟨h0, h1, hin⟩
  have hzero : ZeroInitialized d n ⟨mem, fun _ _ => 0⟩ := ⟨hz, fun _ _ _ => rfl⟩
  have htest := (spec_commuteTest (s := s) (A := A) (M := (n + 2) ^ (K + d + 2))
    (base := 2 + 2 * d * n) hA hb1 hb2 hb3 hbase).frame (R := ZeroInitialized d n)
    fun _ _ _ hstep hR => zeroInitialized_commuteTest hstep hR
  have hcopy := spec_copyOutput (s := s) (A := A) (M := (n + 2) ^ (K + d + 2))
    (base := 2 + 2 * d * n) hA hb1 hb2 hb3 hbase
  have hflag : ∀ σ : State, FlagIs σ (¬ PairwiseCommuting s) →
      (PairwiseCommuting s → σ.arrays 0 3 = ((0 : ℕ) : ℤ)) ∧
        (¬ PairwiseCommuting s → σ.arrays 0 3 = ((1 : ℕ) : ℤ)) := fun σ hf =>
    ⟨fun hpc => by rw [hf.2 (not_not.2 hpc)]; rfl, fun hpc => by rw [hf.1 hpc]; rfl⟩
  refine (Spec.seq (htest.pre fun σ hσ => by subst hσ; exact ⟨hinput, hzero⟩)
    (Spec.ite' (T₁ := T * (n + 1) ^ 3) (T₂ := 130 * (d + 1) * (n + 1)) (by decide)
      (fun σ ⟨⟨_, hf⟩, _⟩ => ?_) ?_ ?_)).of_le ?_
  · by_cases hpc : PairwiseCommuting s
    · exact safe_var' hA (by omega) ((hflag σ hf).1 hpc) (by omega)
    · exact safe_var' hA (by omega) ((hflag σ hf).2 hpc) (by omega)
  · by_cases hpc : PairwiseCommuting s
    · rintro σ ⟨⟨⟨-, hf⟩, -⟩, hne⟩
      exact absurd (hf.2 (not_not.2 hpc)) hne
    · refine (((hgen n s hpc).mono_bound hKM).pre
        fun σ ⟨⟨⟨hin, _⟩, hR⟩, _⟩ => ⟨hin, hR⟩).post ?_
      intro σ hout
      obtain ⟨hcomm, hE, hO⟩ := correction_spec (by omega) s
      rw [Fintype.card_fin] at hE
      exact ⟨correction s, hout, hcomm, hE, fun x => by
        have := hO x
        rw [Fintype.card_fin] at this
        exact this⟩
  · by_cases hpc : PairwiseCommuting s
    · refine (hcopy.pre fun σ ⟨⟨⟨hin, _⟩, _⟩, _⟩ => hin).post ?_
      rintro σ ⟨-, hout⟩
      refine ⟨s, hout, hpc, ?_, fun x => ?_⟩
      · rw [changeCount_self, zero_pow (by omega)]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · have hb := card_defect_le s
        rw [defectCount_eq_zero hpc, mul_zero] at hb
        have hz' : signedDefectCount s = 0 := by
          rw [signedDefectCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
          exact Nat.eq_zero_of_le_zero hb
        rw [defectCount_eq_zero hpc, zero_mul, hz', zero_mul]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · rintro σ ⟨⟨⟨-, hf⟩, -⟩, h0⟩
      have h1 := hf.1 hpc
      exact absurd (h0.symm.trans h1) zero_ne_one
  · have hX : 1 ≤ (n + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero n))
    have hY : n + 1 ≤ (n + 1) ^ 3 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : 200 * (d + 1) ^ 2 * (n + 1) ≤ 200 * (d + 1) ^ 2 * (n + 1) ^ 3 :=
      Nat.mul_le_mul_left _ hY
    have e2 : 130 * (d + 1) * (n + 1) ≤ 130 * (d + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ hY
    have e3 : (T + 200 * (d + 1) ^ 2 + 130 * (d + 1) + 20) * (n + 1) ^ 3 =
        T * (n + 1) ^ 3 + 200 * (d + 1) ^ 2 * (n + 1) ^ 3 + 130 * (d + 1) * (n + 1) ^ 3 +
          20 * (n + 1) ^ 3 := by ring
    have hmax : max (T * (n + 1) ^ 3) (130 * (d + 1) * (n + 1)) ≤
        T * (n + 1) ^ 3 + 130 * (d + 1) * (n + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    show 200 * (d + 1) ^ 2 * (n + 1) +
        (7 + 1 + max (T * (n + 1) ^ 3) (130 * (d + 1) * (n + 1)) + 1) ≤
      (T + 200 * (d + 1) ^ 2 + 130 * (d + 1) + 20) * (n + 1) ^ 3
    omega

end B0180.Ram
