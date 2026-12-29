module

public import B0178.Configuration.PrismFlow
public import B0178.Configuration.RootsOfUnity
public import B0178.Valuation.Multiplication

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K]

theorem chainExponent_step {s : List Bool} (k : Fin s.length)
    (h : 0 < chainExponent (s.take k.val)) :
    chainExponent (s.take k.val) < chainExponent (s.take (k.val + 1)) := by
  rw [chainExponent_take_succ]
  split <;> omega

theorem chainExponent_take_pos (s : List Bool) (i : ℕ) (hi : i ≤ s.length) :
    0 < chainExponent (s.take i) := by
  induction i with
  | zero => simp [chainExponent]
  | succ i ih =>
    have h := ih (by omega)
    exact h.trans (chainExponent_step ⟨i, hi⟩ h)

theorem chainExponent_take_lt (s : List Bool) {i j : ℕ} (h : i < j) (hj : j ≤ s.length) :
    chainExponent (s.take i) < chainExponent (s.take j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h' := chainExponent_step (s := s) ⟨j, hj⟩ (chainExponent_take_pos s j (by omega))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
    · exact h'
    · exact (ih hlt (by omega)).trans h'

def powerExponent (k : Fin ((chainKinds l).length - 1)) : ℕ :=
  chainExponent ((chainKinds l).take (k.val + 1))

theorem powerExponent_bounds (hl : 1 ≤ l) (k : Fin ((chainKinds l).length - 1)) :
    1 < powerExponent k ∧ powerExponent k < l := by
  have hk : k.val + 1 < (chainKinds l).length := by omega
  have h₁ := chainExponent_take_lt (chainKinds l) (Nat.succ_pos k.val) hk.le
  have h₂ := chainExponent_take_lt (chainKinds l) hk le_rfl
  rw [List.take_length, chainExponent_chainKinds hl] at h₂
  exact ⟨h₁, h₂⟩

theorem powerExponent_strictMono (l : ℕ) : StrictMono (@powerExponent l) := by
  intro i j h
  exact chainExponent_take_lt (chainKinds l) (Nat.succ_lt_succ h) (by omega)

def prismAssignment (t : PrismParam N → K) : PrismPoint N l → K
  | power q k => t q ^ powerExponent k
  | x => prismFlow t 1 x

theorem prismAssignment_ofParam (t : PrismParam N → K) (q : PrismParam N) :
    prismAssignment (l := l) t (ofParam q) = t q := by
  rw [← prismFlow_ofParam (l := l) t 1 q]
  cases q <;> rfl

theorem prismAssignment_chainOut (t : PrismParam N → K) (hl : 1 ≤ l) (q : PrismParam N)
    (ht : t q ^ l = 1) (k : Fin (chainKinds l).length) :
    prismAssignment t (chainOut q k) = t q ^ chainExponent ((chainKinds l).take (k.val + 1)) := by
  unfold chainOut
  split_ifs with h
  · rfl
  · rw [show k.val + 1 = (chainKinds l).length by omega, List.take_length,
      chainExponent_chainKinds hl, ht]
    rfl

theorem prismAssignment_mul (t : PrismParam N → K) (hl : 1 ≤ l) (q : PrismParam N)
    (ht : t q ^ l = 1) (k : Fin (chainKinds l).length) :
    prismAssignment t (chainOut q k) =
      prismAssignment t (chainIn₁ q k) * prismAssignment t (chainIn₂ q k) := by
  have hi : prismAssignment t (chainIn₁ q k) =
      t q ^ chainExponent ((chainKinds l).take k.val) := by
    by_cases h : k.val = 0
    · simp [chainIn₁, h, prismAssignment_ofParam, chainExponent]
    · let j : Fin (chainKinds l).length := ⟨k.val - 1, by omega⟩
      have hj : j.val + 1 = k.val := by simp [j]; omega
      have hx : chainIn₁ q k = chainOut q j := by simp [chainIn₁, h, j]
      rw [hx, prismAssignment_chainOut t hl q ht j, hj]
  rw [prismAssignment_chainOut t hl q ht, chainExponent_take_succ, chainIn₂, hi]
  split
  · rw [prismAssignment_ofParam, pow_succ]
  · rw [hi, two_mul, pow_add]

theorem satisfiesPrismEquations_prismAssignment (t : PrismParam N → K) (h : ringChar K ∣ N) :
    SatisfiesPrismEquations (prismAssignment (l := l) t) := by
  have he := satisfiesPrismEquations_prismFlow (l := l) t (u := 1)
    (by rw [nsmul_eq_mul, mul_one, CharP.cast_eq_zero_iff K (ringChar K)]; exact h)
  intro c i
  have h' := he c i
  unfold xVertex at h' ⊢
  split_ifs at h' ⊢ <;> exact h'

end B0178
