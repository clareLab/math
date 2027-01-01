module

public import B0184.Lists.Record
public import B0184.Counter.Main

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace PositionLists

variable {m : ℕ} (g : PositionLists m) {p : ℝ}

def firstRecord := g.record g.A g.left

def secondRecord (z : g.Sample) := g.record g.B g.right (g.exchange z)

def records (z : g.Sample) := (g.firstRecord z, g.secondRecord z)

theorem eq_of_records {z w : g.Ω × Bits m} (hz : 0 < parityWeight g true z)
    (hw : 0 < parityWeight g true w)
    (e : g.records (true, true, z) = g.records (true, true, w)) : z.2 = w.2 := by
  simp only [records, firstRecord, secondRecord, exchange, Equiv.coe_fn_mk, record_on,
    Prod.mk.injEq, Nat.pair_eq_pair, Nat.add_right_cancel_iff, code_injective.eq_iff] at e
  obtain ⟨⟨a, ha⟩, b, hb⟩ := e
  rw [← a] at ha
  rw [← b] at hb
  have hs := S_eq_of_labels g (pos_of_parityWeight g hz) (pos_of_parityWeight g hw) a b
  have bit : ∀ t : g.Ω × Bits m, 0 < parityWeight g true t → t.2 (g.S t.1) = false := by
    intro t ht
    cases h : t.2 (g.S t.1)
    · rfl
    · simp [parityWeight, h] at ht
  funext i
  by_cases hi : i ∈ g.left (g.A z.1)
  · by_cases hj : i ∈ g.right (g.B z.1)
    · have h : i = g.S z.1 := by
        simpa [g.unique z.1 (pos_of_parityWeight g hz)] using mem_inter.2 ⟨hi, hj⟩
      rw [h, bit z hz, hs, bit w hw]
    · simpa [outside, hj] using congrFun hb i
  · simpa [outside, hi] using congrFun ha i

theorem entropy_records (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    entropy (g.flagWeight p) g.records =
      2 * binEntropy p + m * log 2 +
        p * (1 - p) * (entropy g.μ g.A + entropy g.μ g.B) +
        p ^ 2 * (entropy g.μ (fun ω => (g.A ω, g.B ω)) - log 2) := by
  have ht := isLaw_parityWeight g true
  have hf := isLaw_parityWeight g false
  have hx : ∀ a b, g.records (true, a) ≠ g.records (false, b) := by
    rintro ⟨b, z⟩ ⟨c, w⟩ h
    have := (Prod.mk.inj h).1
    simp [firstRecord, record_on, record_off, Nat.pair_eq_pair] at this
  have hy : ∀ b z w, g.records (b, true, z) ≠ g.records (b, false, w) := by
    intro b z w h
    have := (Prod.mk.inj h).2
    simp [secondRecord, exchange, record_on, record_off, Nat.pair_eq_pair] at this
  have e0 : entropy (parityWeight g false) (fun z => g.records (false, false, z)) =
      m * log 2 := by
    rw [← g.entropy_uniform_string]
    exact entropy_congr hf.1 fun _ _ _ _ => by
      simp [records, firstRecord, secondRecord, exchange, record_off,
        Nat.pair_eq_pair, code_injective.eq_iff]
  have eA : entropy (parityWeight g false) (fun z => g.records (true, false, z)) =
      entropy g.μ g.A + m * log 2 := by
    rw [← entropy_parity_pair_false g g.A]
    apply entropy_congr hf.1
    intro z w _ _
    simp [records, firstRecord, secondRecord, exchange, record_on, record_off,
      Nat.pair_eq_pair, code_injective.eq_iff]
    intro a b
    rw [a, b]
  have eB : entropy (parityWeight g false) (fun z => g.records (false, true, z)) =
      entropy g.μ g.B + m * log 2 := by
    rw [← entropy_parity_pair_false g g.B]
    apply entropy_congr hf.1
    intro z w _ _
    simp [records, firstRecord, secondRecord, exchange, record_on, record_off,
      Nat.pair_eq_pair, code_injective.eq_iff]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · rintro ⟨a, b⟩
      simp [a, b]
  have eAB : entropy (parityWeight g true) (fun z => g.records (true, true, z)) =
      entropy g.μ (fun ω => (g.A ω, g.B ω)) + (m - 1 : ℝ) * log 2 := by
    rw [← entropy_parity_pair_true g (fun ω => (g.A ω, g.B ω))
      (fun _ _ h h' e => S_eq_of_labels g h h' (Prod.mk.inj e).1 (Prod.mk.inj e).2)]
    apply entropy_congr ht.1
    intro z w hz hw
    constructor
    · intro e
      have h := g.eq_of_records hz hw e
      simp [records, firstRecord, secondRecord, exchange, record_on, Nat.pair_eq_pair] at e
      exact Prod.ext (Prod.ext e.1.1 e.2.1) h
    · simp only [Prod.mk.injEq]
      rintro ⟨⟨a, b⟩, c⟩
      simp [records, firstRecord, secondRecord, exchange, record_on, a, b, c]
  rw [flagWeight, entropy_binaryMix hp (isLaw_binaryMix hp ht hf)
    (isLaw_binaryMix hp hf hf) g.records hx, entropy_binaryMix hp ht hf _ (hy true),
    entropy_binaryMix hp hf hf _ (hy false), e0, eA, eB, eAB]
  ring

theorem entropy_flags_ge (hp : 0 < p) (h1 : p < 1) :
    binEntropy (p ^ 2) - p ^ 2 ≤ 2 * p * binEntropy p := by
  have h := binEntropy_le (show p ^ 2 < 1 by nlinarith)
  rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at h
  have hn := Real.log_nonpos (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub p, negMulLog, negMulLog]
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ p * (1 - p) from mul_nonneg hp.le (by linarith)) hn]

end PositionLists

end B0184
