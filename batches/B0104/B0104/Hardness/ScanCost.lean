module

public import B0104.Hardness.Scan

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd
open B0016.Statements (encNats)

def ScanBound (p : ScanState) : Prop :=
  p.parity ≤ 1 ∧ p.pending ≤ 1 ∧ p.nonempty ≤ 1 ∧ p.failure ≤ 1 ∧ p.clauses ≤ p.length ∧
    (encNats p.stack).length + 4 * p.index + 2 * p.parity ≤ 2 * p.length

theorem scanBound_start : ScanBound ScanState.start := by
  simp [ScanBound, ScanState.start, encNats_nil]

theorem pairStep_length (p : ScanState) (a b : Bool) : (pairStep p a b).length = p.length := by
  cases a <;> cases b
  · simp only [pairStep]
    split_ifs <;> rfl
  all_goals rfl

theorem scanStep_length (p : ScanState) (b : Bool) : (scanStep p b).length = p.length + 1 := by
  unfold scanStep
  split_ifs
  · rfl
  · exact pairStep_length _ _ _

theorem scanBound_step (p : ScanState) (b : Bool) (h : ScanBound p) :
    ScanBound (scanStep p b) := by
  obtain ⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ := p
  simp only [ScanBound] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hpar : parity = 0 ∨ parity = 1 := by omega
  have hpen : pending = 0 ∨ pending = 1 := by omega
  rcases hpar with rfl | rfl
  · cases b <;> simp [scanStep, ScanBound, bitValue] <;> omega
  · rcases hpen with rfl | rfl <;> cases b
    · by_cases hi : index = 0
      · subst hi
        simp [scanStep, ScanBound, pairStep, encNats_cons_length]
        omega
      · simp [scanStep, ScanBound, pairStep, hi]
        omega
    · simp [scanStep, ScanBound, pairStep, encNats_cons_length]
      omega
    · simp [scanStep, ScanBound, pairStep, encNats_cons_length]
      omega
    · simp [scanStep, ScanBound, pairStep]
      omega

theorem foldl_scan_length : ∀ (x : List Bool) (p : ScanState),
    (x.foldl scanStep p).length = p.length + x.length
  | [], p => rfl
  | b :: x, p => by
    rw [List.foldl_cons, foldl_scan_length x, scanStep_length, List.length_cons]
    omega

theorem foldl_scanBound : ∀ (x : List Bool) (p : ScanState), ScanBound p →
    ScanBound (x.foldl scanStep p)
  | [], _, h => h
  | b :: x, p, h => foldl_scanBound x _ (scanBound_step p b h)

theorem cost_bitCmd (p : ScanState) (bs : List Bool) (b : Bool) (h : ScanBound p) :
    cost (bitCmd b) (p.toSt bs) ≤ 20 * p.length + 40 := by
  obtain ⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ := p
  simp only [ScanBound] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hpar : parity = 0 ∨ parity = 1 := by omega
  have hpen : pending = 0 ∨ pending = 1 := by omega
  rcases hpar with rfl | rfl <;> rcases hpen with rfl | rfl <;> cases b <;>
    (by_cases hi : index = 0) <;>
    simp [bitCmd, pairCmd, literalCmd, cost, eval, mov, setC, ScanState.toSt,
      ScanState.registers, bitValue, hi] <;> omega

theorem bitCost_scan : ∀ (bs : List Bool) (p : ScanState), ScanBound p →
    bitCost (eval (bitCmd false)) (eval (bitCmd true)) (cost (bitCmd false))
      (cost (bitCmd true)) bs (p.toSt bs) ≤ bs.length * (20 * (p.length + bs.length) + 42) + 1
  | [], _, _ => by simp [bitCost]
  | b :: bs, p, h => by
    simp only [bitCost]
    have e : ({ p.toSt (b :: bs) with inp := bs } : St Register Store) = p.toSt bs := rfl
    rw [e]
    have e1 : (if b then eval (bitCmd true) else eval (bitCmd false)) (p.toSt bs) =
        (scanStep p b).toSt bs := by
      cases b <;> exact eval_bitCmd p bs _
    have e2 : (if b then cost (bitCmd true) else cost (bitCmd false)) (p.toSt bs) ≤
        20 * p.length + 40 := by
      cases b <;> exact cost_bitCmd p bs _ h
    rw [e1]
    have ih := bitCost_scan bs (scanStep p b) (scanBound_step p b h)
    rw [scanStep_length] at ih
    have e3 : (bs.length + 1) * (20 * (p.length + (bs.length + 1)) + 42) =
        bs.length * (20 * (p.length + 1 + bs.length) + 42) +
          (20 * (p.length + 1 + bs.length) + 42) := by ring
    simp only [List.length_cons]
    omega

theorem cost_scanCmd (x : List Bool) :
    cost scanCmd (init x) ≤ x.length * (20 * x.length + 42) + 1 := by
  rw [init_eq]
  show bitCost (eval (bitCmd false)) (eval (bitCmd true)) (cost (bitCmd false))
    (cost (bitCmd true)) x (ScanState.start.toSt x) ≤ _
  have h := bitCost_scan x ScanState.start scanBound_start
  rw [show ScanState.start.length = 0 from rfl, Nat.zero_add] at h
  exact h

theorem cost_errorCmd (q : ScanState) (h : ScanBound q) :
    cost errorCmd (q.toSt []) ≤ 2 * q.length + 30 := by
  obtain ⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ := q
  simp only [ScanBound] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [errorCmd, cost, eval, mov, ScanState.toSt, ScanState.registers]
  omega

end B0104
