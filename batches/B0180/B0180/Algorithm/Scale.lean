module

public import B0180.Algorithm.Defect
public import B0180.Cover.CoverMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

def countCommand : Command :=
  .seq (.assign 10 0) (.loop 11 inputSize (.assign 10 (.var 10 + .get 1 (.var 11))))

def powerCommand : Command := .seq (.assign 12 1) (.loop 13 inputDim (.assign 12 (.var 12 * 2)))

def scaleStep : Command :=
  .cond (.lt inputSize (.var 14 * .var 12)) .skip
    (.seq (.assign 14 (.var 14 * .var 12)) (.assign 15 (.var 13 + 1)))

def scaleCommand : Command :=
  .seq (.assign 14 (.var 10)) (.seq (.assign 15 0) (.loop 13 inputSize scaleStep))

def scalePhase : Command := .seq countCommand (.seq powerCommand scaleCommand)

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {σ : State}

def defectIndicator (s : Fin d → Equiv.Perm (Fin n)) (y : ℕ) : ℕ :=
  if h : y < n then (if IsDefect s ⟨y, h⟩ then 1 else 0) else 0

theorem defectIndicator_le_one (s : Fin d → Equiv.Perm (Fin n)) (y : ℕ) :
      defectIndicator s y ≤ 1 := by
  unfold defectIndicator
  split_ifs <;> omega

theorem sum_defectIndicator_le (s : Fin d → Equiv.Perm (Fin n)) (y : ℕ) :
    ∑ i ∈ range y, defectIndicator s i ≤ y :=
  (sum_le_sum fun i _ => defectIndicator_le_one s i).trans (by simp)

theorem card_defect_eq_sum (s : Fin d → Equiv.Perm (Fin n)) :
    (univ.filter (IsDefect s)).card = ∑ i ∈ range n, defectIndicator s i := by
  rw [card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [defectIndicator, i.2]

theorem card_defect_le_n (s : Fin d → Equiv.Perm (Fin n)) :
    (univ.filter (IsDefect s)).card ≤ n := by
  rw [card_defect_eq_sum]
  exact sum_defectIndicator_le s n

def GlobalFrame (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop :=
  (Input s σ ∧ InverseTable s σ) ∧ DefectTable s σ

theorem GlobalFrame.write {σ : State} (h : GlobalFrame s σ) (k : ℕ) (v : ℤ) :
    GlobalFrame s (σ.write 1 k v) :=
  ⟨⟨h.1.1.write _ _ _, inverseTable_write_var h.1.2 _ _⟩, fun y' => by
    rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 y'⟩

theorem defectTable_value {σ : State} (h : DefectTable s σ) {y : ℕ} (hy : y < n) :
    σ.arrays 3 y = (defectIndicator s y : ℤ) := by
  have := h ⟨y, hy⟩
  by_cases hb : IsDefect s ⟨y, hy⟩
  · rw [this.1 hb]
    simp [defectIndicator, hy, hb]
  · rw [this.2 hb]
    simp [defectIndicator, hy, hb]

theorem triple_countCommand (hb : Sizes d n Q base) :
    Triple Q base countCommand (GlobalFrame s)
      (fun σ => GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ))
      (100 + n * 200) := by
  have hq := hb.q
  have h1 : Triple Q base (.assign 10 0) (GlobalFrame s)
      (fun σ => GlobalFrame s σ ∧ σ.arrays 1 10 = ((0 : ℕ) : ℤ)) 8 :=
    (Triple.assign fun σ h => ⟨h.write _ _, by rw [write_var_self]; rfl⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
  have h2 := Triple.loop_sum (Q := Q) (base := base) (b := .assign 10 (.var 10 + .get 1 (.var 11)))
    (k := 11) (f := 10) (e := inputSize) (N := n) (F := GlobalFrame s) (T := 100)
    (c := defectIndicator s) (a := 0) (by decide)
    (fun σ h => by rw [val_inputSize h.1.1 hb, Int.toNat_natCast]) (fun σ i h => h.write _ _)
    fun i hi => (Triple.assign fun σ ⟨hF, h11, h10⟩ => by
      have hs := sum_defectIndicator_le s i
      have hc := defectIndicator_le_one s i
      have hget : (Term.get 1 (.var 11)).val Q base σ = (defectIndicator s i : ℤ) :=
        (Term.val_get_nat 1 (Term.val_var_nat h11) (by omega)).trans (defectTable_value hF.2 hi)
      rw [Term.val_add_nat (Term.val_var_nat h10) hget (by omega)]
      exact ⟨hF.write _ _, write_var_self _ _ _⟩).mono (fun _ h => h) (fun _ h => h) (by
        simp only [Term.toExpression_add, Term.toExpression_var, Term.toExpression_get,
          Expression.length, length_wrapExpression, length_systemCell]
        omega)
  refine (h1.seq h2).mono (fun _ h => h) (fun σ ⟨hF, h10⟩ => ⟨hF, ?_⟩) ?_
  · rw [h10, card_defect_eq_sum, Nat.zero_add]
  · simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    omega

def ScaleBase (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop :=
  (GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ)) ∧
    σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ)

theorem triple_powerCommand (hb : Sizes d n Q base) (hQ : (n + 1) * 2 ^ d ≤ Q) :
    Triple Q base powerCommand
      (fun σ => GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ))
      (ScaleBase s) (100 + d * 200) := by
  have h2d : 2 ^ d ≤ Q := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hQ
  have h1 : Triple Q base (.assign 12 1)
      (fun σ => GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ))
      (fun σ => (GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ)) ∧
        σ.arrays 1 12 = ((2 ^ 0 : ℕ) : ℤ)) 8 :=
    (Triple.assign fun σ ⟨hF, h10⟩ => ⟨⟨hF.write _ _, (write_var_ne (by decide) _).trans h10⟩,
      by rw [write_var_self]; simp⟩).mono (fun _ h => h) (fun _ h => h) (by
        simp [Expression.length])
  have h2 := Triple.loop (Q := Q) (base := base) (k := 13) (e := inputDim) (N := d)
    (b := .assign 12 (.var 12 * 2)) (T := 100)
    (P := fun σ => (GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ)) ∧
      σ.arrays 1 12 = ((2 ^ 0 : ℕ) : ℤ))
    (I := fun t σ => (GlobalFrame s σ ∧ σ.arrays 1 10 = ((univ.filter (IsDefect s)).card : ℤ)) ∧
      σ.arrays 1 12 = ((2 ^ t : ℕ) : ℤ))
    (fun σ h => by rw [val_inputDim h.1.1.1.1 hb, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => (Triple.assign fun σ ⟨τ, ⟨⟨hF, h10⟩, h12⟩, hσ⟩ => by
      subst hσ
      have h12' : (τ.write 1 13 t).arrays 1 12 = ((2 ^ t : ℕ) : ℤ) :=
        (write_var_ne (by decide) _).trans h12
      have hpow : 2 ^ t * 2 ≤ Q := by
        have : 2 ^ (t + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht
        rw [pow_succ] at this
        omega
      rw [Term.val_mul_nat (Term.val_var_nat h12') (Term.val_ofNat 2) hpow]
      refine ⟨⟨(hF.write _ _).write _ _, (write_var_ne (by decide) _).trans
        ((write_var_ne (by decide) _).trans h10)⟩, ?_⟩
      rw [write_var_self, pow_succ]).mono (fun _ h => h) (fun _ h => h) (by
        simp only [Term.toExpression_mul, Term.toExpression_var, Term.toExpression_ofNat,
          Expression.length, length_wrapExpression]
        omega)
  refine (h1.seq h2).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

abbrev ScaleProp (s : Fin d → Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  2 ^ (j * d) * (univ.filter (IsDefect s)).card ≤ n

theorem scaleProp_anti {j : ℕ} (h : ScaleProp s (j + 1)) : ScaleProp s j := by
  unfold ScaleProp at *
  have : 2 ^ (j * d) ≤ 2 ^ ((j + 1) * d) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact le_trans (Nat.mul_le_mul_right _ this) h

theorem scaleProp_zero : ScaleProp s 0 := by
  unfold ScaleProp
  simpa using card_defect_le_n s

theorem scaleProp_greatest (k : ℕ) : ScaleProp s (Nat.findGreatest (ScaleProp s) k) :=
  Nat.findGreatest_spec (Nat.zero_le k) scaleProp_zero

def ScaleState (s : Fin d → Equiv.Perm (Fin n)) (k : ℕ) (σ : State) : Prop :=
  ScaleBase s σ ∧
    σ.arrays 1 14 = ((2 ^ (Nat.findGreatest (ScaleProp s) k * d) *
      (univ.filter (IsDefect s)).card : ℕ) : ℤ) ∧
    σ.arrays 1 15 = (Nat.findGreatest (ScaleProp s) k : ℤ)

theorem ScaleBase.write {σ : State} (h : ScaleBase s σ) {k : ℕ} (hk : k ≠ 10) (hk' : k ≠ 12)
    (v : ℤ) : ScaleBase s (σ.write 1 k v) :=
  ⟨⟨h.1.1.write _ _, (write_var_ne hk.symm v).trans h.1.2⟩, (write_var_ne hk'.symm v).trans h.2⟩

theorem triple_scaleStep (hb : Sizes d n Q base) (hQ : (n + 1) * 2 ^ d ≤ Q) {k : ℕ}
    (hk : k < n) :
    Triple Q base scaleStep (fun σ => ∃ τ, ScaleState s k τ ∧ σ = τ.write 1 13 k)
      (ScaleState s (k + 1)) 1000 := by
  intro σ ⟨τ, ⟨hB, h14, h15⟩, hσ⟩
  subst hσ
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.findGreatest (ScaleProp s) k := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (univ.filter (IsDefect s)).card := ⟨_, rfl⟩
  rw [← hK, ← hBdef] at h14
  rw [← hK] at h15
  have hP : 2 ^ (K * d) * B ≤ n := by rw [hK, hBdef]; exact scaleProp_greatest k
  have hB' := hB.write (k := 13) (by decide) (by decide) (k : ℤ)
  have h14' := (write_var_ne (show (14 : ℕ) ≠ 13 by decide) (k : ℤ)).trans h14
  have h12' := (write_var_ne (show (12 : ℕ) ≠ 13 by decide) (k : ℤ)).trans hB.2
  have hq : 2 ^ (K * d) * B * 2 ^ d ≤ Q :=
    le_trans (Nat.mul_le_mul_right _ hP) (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) hQ)
  have hprod := Term.val_mul_nat (Q := Q) (base := base) (Term.val_var_nat h14')
    (Term.val_var_nat h12') hq
  have hsize := val_inputSize (hB.1.1.1.1.write 1 13 k) hb
  have e : 2 ^ (K * d) * B * 2 ^ d = 2 ^ ((K + 1) * d) * B := by ring
  have hsucc : Nat.findGreatest (ScaleProp s) (k + 1) = if ScaleProp s (k + 1) then k + 1 else K :=
    by rw [hK]; exact Nat.findGreatest_succ k
  refine ⟨?_, ?_⟩
  · unfold ScaleState
    rw [hsucc, scaleStep, Command.exec_cond, Term.val_lt, hsize, hprod]
    rw [hBdef] at h14'
    by_cases hlt : n < 2 ^ (K * d) * B * 2 ^ d
    · have hlt' : ((n : ℕ) : ℤ) < ((2 ^ (K * d) * B * 2 ^ d : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [ite_eq_left hlt', ite_eq_left (one_ne_zero : (1 : ℤ) ≠ 0), Command.exec_skip]
      have hnot : ¬ ScaleProp s (k + 1) := by
        intro hk1
        have hKk : K = k := by rw [hK]; exact Nat.findGreatest_eq (scaleProp_anti hk1)
        unfold ScaleProp at hk1
        rw [← hBdef] at hk1
        rw [e, hKk] at hlt
        omega
      rw [ite_eq_right hnot]
      exact ⟨hB', h14', (write_var_ne (show (15 : ℕ) ≠ 13 by decide) (k : ℤ)).trans h15⟩
    · have hlt' : ¬ (((n : ℕ) : ℤ) < ((2 ^ (K * d) * B * 2 ^ d : ℕ) : ℤ)) := by
        exact_mod_cast hlt
      rw [ite_eq_right hlt', ite_eq_right (not_not.2 rfl : ¬ ((0 : ℤ) ≠ 0)),
        Command.exec_seq, Command.exec_assign, Command.exec_assign, hprod]
      have hPK : ScaleProp s (K + 1) := by
        unfold ScaleProp
        rw [← hBdef, ← e]
        omega
      have hKk : K = k := by
        by_contra hne
        have hKle : K ≤ k := by rw [hK]; exact Nat.findGreatest_le k
        exact Nat.findGreatest_is_greatest (P := ScaleProp s) (n := k) (k := K + 1)
          (by rw [← hK]; omega) (by omega) hPK
      rw [hKk] at hPK
      rw [ite_eq_left hPK]
      refine ⟨(hB'.write (by decide) (by decide) _).write (by decide) (by decide) _, ?_, ?_⟩
      · rw [write_var_ne (show (14 : ℕ) ≠ 15 by decide), write_var_self, e, hKk, hBdef]
      · rw [write_var_self, Term.val_add_nat (Term.val_var_nat
          ((write_var_ne (show (13 : ℕ) ≠ 14 by decide) _).trans (write_var_self _ _ _)))
          (Term.val_ofNat 1) (by have := hb.q; omega)]
  · rw [scaleStep, Command.cost_cond]
    simp only [Command.cost, inputSize, Term.toExpression_input,
      Term.toExpression_ofNat, Term.toExpression_mul, Term.toExpression_add, Term.toExpression_lt,
      Term.toExpression_var, Expression.length, length_wrapExpression, length_systemCell]
    split_ifs <;> omega

theorem scaleIndex_eq (s : Fin d → Equiv.Perm (Fin n)) :
    scaleIndex s = Nat.findGreatest (ScaleProp s) n := by
  unfold scaleIndex ScaleProp
  simp only [Fintype.card_fin]

theorem triple_scaleCommand (hb : Sizes d n Q base) (hQ : (n + 1) * 2 ^ d ≤ Q) :
    Triple Q base scaleCommand (ScaleBase s)
      (fun σ => ScaleBase s σ ∧ σ.arrays 1 15 = (scaleIndex s : ℤ)) (100 + n * 1100) := by
  have h1a : Triple Q base (.assign 14 (.var 10)) (ScaleBase s)
      (fun σ => ScaleBase s σ ∧ σ.arrays 1 14 = ((univ.filter (IsDefect s)).card : ℤ)) 14 :=
    (Triple.assign fun σ h => ⟨h.write (by decide) (by decide) _, by
      rw [write_var_self, Term.val_var, h.1.2]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have h1b : Triple Q base (.assign 15 0)
      (fun σ => ScaleBase s σ ∧ σ.arrays 1 14 = ((univ.filter (IsDefect s)).card : ℤ))
      (ScaleState s 0) 8 :=
    (Triple.assign fun σ h => ⟨h.1.write (by decide) (by decide) _, by
      rw [write_var_ne (by decide), h.2]; simp, by rw [write_var_self]; simp⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have h2 := Triple.loop (Q := Q) (base := base) (k := 13) (e := inputSize) (N := n)
    (b := scaleStep) (T := 1000) (P := ScaleState s 0) (I := ScaleState s)
    (fun σ h => by rw [val_inputSize h.1.1.1.1.1 hb, Int.toNat_natCast]) (fun σ h => h)
    fun k hk => triple_scaleStep hb hQ hk
  refine (h1a.seq (h1b.seq h2)).mono (fun _ h => h)
    (fun σ (h : ScaleState s n σ) => ⟨h.1, by rw [h.2.2, scaleIndex_eq]⟩) ?_
  simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

theorem triple_scalePhase (hb : Sizes d n Q base) (hQ : (n + 1) * 2 ^ d ≤ Q) :
    Triple Q base scalePhase (GlobalFrame s)
      (fun σ => ScaleBase s σ ∧ σ.arrays 1 15 = (scaleIndex s : ℤ))
      (300 + n * 1300 + d * 200) :=
  ((triple_countCommand hb).seq ((triple_powerCommand hb hQ).seq
    (triple_scaleCommand hb hQ))).mono (fun _ h => h) (fun _ h => h) (by omega)

end B0180.Ram
