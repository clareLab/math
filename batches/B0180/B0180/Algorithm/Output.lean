module

public import B0180.Algorithm.ScaleCost
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements

variable {d n Q base j K u : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

def Answers (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (σ : State) : Prop :=
  ∀ (i : Fin d) (p : Fin n), Covered s K j u p →
    σ.arrays 31 (i.1 * n + p.1) = ((coverMap s K i p).1 : ℤ)

def PartialCover (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (σ : State) : Prop :=
  Coverage s K j u σ ∧ Answers s K j u σ

theorem PartialCover.write {σ : State} (h : PartialCover s K j u σ) (k : ℕ) (v : ℤ) :
    PartialCover s K j u (σ.write 1 k v) := by
  refine ⟨⟨sourceFlags_write_var h.1.1 _, fun y p => ?_⟩, fun i p hp => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.1.2 y p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2 i p hp

theorem PartialCover.exec {σ : State} (h : PartialCover s K j u σ) {cmd : Command}
    (h8 : cmd.writesArray 8 = false) (h28 : cmd.writesArray 28 = false)
    (h29 : cmd.writesArray 29 = false) :
    PartialCover s K j u (cmd.exec Q base σ) := by
  refine ⟨⟨h.1.1.exec h8, fun y p => ?_⟩, fun i p hp => ?_⟩
  · rw [Command.exec_array_eq cmd 28 h28]
    exact h.1.2 y p
  · rw [Command.exec_array_eq cmd 29 h29]
    exact h.2 i p hp

theorem PartialCover.advance {σ : State} {j' u' : ℕ} (h : PartialCover s K j u σ)
    (he : ∀ y, Processed s K j u y ↔ Processed s K j' u' y) :
    PartialCover s K j' u' σ := by
  have hc : ∀ p, Covered s K j u p ↔ Covered s K j' u' p := by
    intro p
    exact exists_congr fun y => and_congr_left fun _ => he y
  exact ⟨⟨fun p => (h.1.1 p).congr (hc p), fun y p => (h.1.2 y p).congr
    (and_congr_left fun _ => he y)⟩, fun i p hp => h.2 i p ((hc p).2 hp)⟩

def answerAddress : Term := 2 + inputDim * inputSize + .var 125

def writeAnswer : Command :=
  .cond (.get 8 (.var 125 % inputSize))
    (.output answerAddress (.get 29 (.var 125))) (.output answerAddress (.var 125 % inputSize))

def writeAnswers : Command := .loop 125 (inputDim * inputSize) writeAnswer

def OutputPrefix (s : Fin d → Equiv.Perm (Fin n)) (K m : ℕ) (σ : State) : Prop :=
  Input s σ ∧ PartialCover s K (K + 1) 0 σ ∧
    ∀ (i : Fin d) (p : Fin n), i.1 * n + p.1 < m →
      σ.memory (2 + d * n + i.1 * n + p.1) = ((coverMap s K i p).1 : ℤ)

theorem triple_writeAnswer (hb : Sizes d n Q base) {m : ℕ} (hm : m < d * n) :
    Triple Q base writeAnswer
      (fun σ => ∃ τ, OutputPrefix s K m τ ∧ σ = τ.write 1 125 m)
      (OutputPrefix s K (m + 1)) 350 := by
  rintro _ ⟨τ, ⟨hin, hcov, hout⟩, rfl⟩
  let σ := τ.write 1 125 m
  have e : σ.arrays 1 125 = m := write_var_self _ _ _
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => by rw [he, mul_zero] at hm; omega)
  have inp : Input s σ := hin.write _ _ _
  have cov : PartialCover s K (K + 1) 0 σ := hcov.write _ _
  have hq := hb.q
  have he : 2 * d * n = 2 * (d * n) := by ring
  have hd := val_inputDim inp hb
  have hs := val_inputSize inp hb
  have addr : (answerAddress.val Q base σ % (base : ℤ)).toNat = 2 + d * n + m := by
    have h := Term.val_add_nat
      (Term.val_add_nat (Term.val_ofNat 2) (Term.val_mul_nat hd hs (by omega)) (by omega))
      (Term.val_var_nat e) (by omega)
    rw [answerAddress, h, emod_nat (by rw [hb.base_eq]; omega)]
  have rem := val_emod_nat (Term.val_var_nat e) hs hn
  let p : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
  have flag : (Term.get 8 (.var 125 % inputSize)).val Q base σ ≠ 0 ↔
      Covered s K (K + 1) 0 p := by
    rw [Term.val_get_nat 8 rem ((Nat.mod_lt m hn).trans (by omega))]
    exact (cov.1.1 p).ne_zero_iff
  have save : ∀ v : ℤ, (∀ (i : Fin d) (x : Fin n), i.1 * n + x.1 = m →
      v = ((coverMap s K i x).1 : ℤ)) → OutputPrefix s K (m + 1)
        (σ.writeMemory (2 + d * n + m) v) := by
    intro v hv
    refine ⟨inp.writeMemory (by omega) v, cov, fun i x hx => ?_⟩
    rw [State.writeMemory_memory]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
    · rw [ite_eq_right (by omega)]
      exact hout _ _ hx
    · rw [ite_eq_left (by omega)]
      exact hv _ _ hx
  have heq : ∀ (i : Fin d) (x : Fin n), i.1 * n + x.1 = m → x = p := by
    intro i x h
    apply Fin.ext
    change x.1 = m % n
    rw [← h, Nat.mul_comm i.1, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
  rw [writeAnswer, Command.exec_cond, Command.cost_cond]
  by_cases hp : Covered s K (K + 1) 0 p
  · rw [ite_eq_left (flag.2 hp), ite_eq_left (flag.2 hp)]
    refine ⟨?_, by simp [answerAddress, inputDim, inputSize, Command.cost, Expression.length]⟩
    rw [Command.exec_output, addr, Term.val_get_nat 29 (Term.val_var_nat e) (by omega)]
    refine save _ (fun i x h => ?_)
    rw [← h]
    exact cov.2 i x (by rwa [heq i x h])
  · rw [ite_eq_right (mt flag.1 hp), ite_eq_right (mt flag.1 hp)]
    refine ⟨?_, by simp [answerAddress, inputDim, inputSize, Command.cost, Expression.length]⟩
    rw [Command.exec_output, addr, rem]
    refine save _ (fun i x h => ?_)
    have hu : p ∈ UX s K := Finset.mem_filter.2
      ⟨Finset.mem_univ _, mt (covered_start le_rfl).2 hp⟩
    rw [heq i x h, coverMap_of_mem_UX hu]

theorem triple_writeAnswers (hb : Sizes d n Q base) (h : ¬PairwiseCommuting s) :
    Triple Q base writeAnswers
      (fun σ => Input s σ ∧ PartialCover s (scaleIndex s) (scaleIndex s + 1) 0 σ)
      (fun σ => ∀ (i : Fin d) (p : Fin n),
        σ.memory (2 + d * n + i.1 * n + p.1) = ((correction s i p).1 : ℤ))
      (100 + d * n * 400) := by
  have he : defectCount s ≠ 0 := mt (pairwiseCommuting_of_defect_zero s) h
  refine (Triple.loop (I := OutputPrefix s (scaleIndex s)) (N := d * n) (T := 350)
    (fun σ h => by rw [Term.val_mul_nat (val_inputDim h.1 hb) (val_inputSize h.1 hb)
      (by have := hb.dn_le; omega), Int.toNat_natCast])
    (fun σ h => ⟨h.1, h.2, fun _ _ h' => absurd h' (Nat.not_lt_zero _)⟩)
    (fun _ hm => triple_writeAnswer hb hm)).mono (fun _ h => h) (fun σ h i p => ?_) ?_
  · rw [correction, ite_eq_right he]
    exact h.2.2 i p (index_lt i.2 p.2)
  · simp only [inputDim, inputSize, Term.toExpression_mul, Term.toExpression_input,
      Term.toExpression_ofNat, Expression.length, length_systemCell, length_wrapExpression]
    omega

end B0180.Ram
