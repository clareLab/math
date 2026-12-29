module

public import B0180.Algorithm.AnswerLoop
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base j K m T : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop} {body : Command}

structure ImageFrame (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n)
    (F : State → Prop) : Prop extends AnswerFrame s K j x F where
  radius : ∀ σ, F σ → σ.arrays 1 118 = ((c0B d * scl K j : ℕ) : ℤ)
  vars : ∀ k, 51 ≤ k ∧ k ≤ 56 ∨ k = 70 ∨ k = 71 → VarStable F k
  slot : ArrayStable F 9

def readRepresentative :=
  decodeCommand 9 (.var 118) (.get 24 (.var 128 % inputSize) - 1)

def pointImage (body : Command) :=
  Command.seq (.seq readRepresentative body) orbitMapCommand

def ImageSpec (body : Command) (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n)
    (Q base T : ℕ) (F : State → Prop) : Prop :=
  ∀ (a : Fin d) (p : Fin n) (z : Fin d → ℤ), z ∈ QS s x (scl K j) → orbitMap s x z = p →
    p ∈ PB s K (j, x) → Triple Q base body
      (fun σ => (F σ ∧ σ.arrays 1 128 = ((a.1 * n + p.1 : ℕ) : ℤ)) ∧ Slot d 9 z σ)
      (fun σ => F σ ∧ Slot d 9 (blockVector s K j x a z) σ) T

theorem triple_representative (hf : ImageFrame s K j x F) (hb : Sizes d n Q base)
    (hq : LatticeBounds d (scl K j) Q) (a : Fin d) (p : Fin n)
    (k : ℕ) (hk : k < (2 * (c0B d * scl K j) + 1) ^ d) :
    let G := fun σ => F σ ∧ σ.arrays 1 128 = ((a.1 * n + p.1 : ℕ) : ℤ)
    Triple Q base readRepresentative (fun σ => G σ ∧ σ.arrays 26 p.1 = ((k + 1 : ℕ) : ℤ))
      (fun σ => G σ ∧ Slot d 9 (regionVec d (scl K j) k) σ)
      (200 + d * 400) := by
  intro G
  have hc : c0B d * scl K j ≤ kRho d * scl K j :=
    Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have hn := hb.q
  have ht := hq.radius
  have hle : k + 1 ≤ Q := hk.trans_le ((Nat.pow_le_pow_left
    (show 2 * (c0B d * scl K j) + 1 ≤ 2 * (kRho d * scl K j) + 1 by omega) d).trans hq.count)
  let H := fun σ => G σ ∧ σ.arrays 26 p.1 = ((k + 1 : ℕ) : ℤ)
  have idx : ∀ σ, H σ →
      (Term.get 24 (.var 128 % inputSize) - 1).val Q base σ = k := by
    intro σ h
    have hs := val_inputSize (hf.data σ h.1.1).1.1.input.1 hb
    have hv := val_emod_nat (x := a.1 * n + p.1) (Term.val_var_nat h.1.2) hs
      (show 0 < n by have := p.2; omega)
    rw [Nat.mul_comm a.1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2] at hv
    have hv' : (Term.get 24 (.var 128 % inputSize)).val Q base σ = ((k + 1 : ℕ) : ℤ) :=
      (Term.val_get_nat 24 hv (by have := p.2; omega)).trans h.2
    rw [Term.val_sub_nat hv' (Term.val_ofNat 1) (by omega) hle, Nat.add_sub_cancel]
  have var : ∀ u, u = 70 ∨ u = 71 → VarStable H u := by
    intro u hu σ v h
    refine ⟨⟨hf.vars u (by omega) σ v h.1.1, (write_var_ne (by omega) _).trans h.1.2⟩, ?_⟩
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2
  have arr : ArrayStable H 9 := by
    intro σ i v h
    refine ⟨⟨hf.slot σ i v h.1.1, arrayStable_var _ _ 9 σ i v h.1.2⟩, ?_⟩
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2
  have dec := triple_decode (Q := Q) (base := base) (F := H) (a := 9) (ix := k)
    (Rn := c0B d * scl K j) (idx := .get 24 (.var 128 % inputSize) - 1)
    (R := .var 118) (var 70 (by decide)) (var 71 (by decide)) arr
    (fun σ h => val_inputDim (hf.data σ h.1.1).1.1.input.1 hb)
    (fun σ h => Term.val_var_nat (hf.radius σ h.1.1)) idx (by omega) (by omega)
  exact dec.mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) (by
    simp only [inputSize, Term.toExpression_get, Term.toExpression_mod,
      Term.toExpression_sub, Term.toExpression_var, Term.toExpression_input,
      Term.toExpression_ofNat,
      Expression.length, length_systemCell, length_wrapExpression, length_divisorExpression]
    omega)

def pointCost (d r T : ℕ) := 200 + d * 400 + T + (100 + d * (900 + c0B d * r * 500))

theorem answerSpec_of_image (hf : ImageFrame s K j x F) (hb : Sizes d n Q base)
    (hq : LatticeBounds d (scl K j) Q) (hj : j ≤ K) (hx : x ∈ cent s K j)
    (hbody : ImageSpec body s K j x Q base T F) :
    AnswerSpec (pointImage body) s K j x Q base (pointCost d (scl K j) T) F := by
  classical
  intro a p hp σ h
  have hit := mem_PB_iff_uncovered.1 hp
  rcases (hf.region σ h.1).spec (cent_spec hx).1 (one_le_scl _ _) p with
    ⟨-, hno⟩ | ⟨-, k, hk, hentry, hz, he⟩
  · exact absurd hit.1 hno
  let z := regionVec d (scl K j) k
  let w := blockVector s K j x a z
  have pre := (triple_representative hf hb hq a p k hk).seq (hbody a p z hz he hp)
  have hw : w ∈ QC s x (scl K j) := blockVector_mem hj hx (Finset.mem_filter.1 hz).1 a
  have hR : c0B d * scl K j ≤ Q := by
    have h1 : c0B d * scl K j ≤ kRho d * scl K j :=
      Nat.mul_le_mul_right _ (by unfold kRho; omega)
    have := hq.radius
    omega
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (hf.vars 51 (by decide)) (hf.vars 52 (by decide))
    (hf.vars 53 (by decide)) (hf.vars 54 (by decide))
    (hf.vars 55 (by decide)) (hf.vars 56 (by decide))
  have orbitMapStep := (triple_orbitMapCommand (s := s) (x := x) (w := w) hb hq.four hR
    (fun t => (natAbs_le_nrm w t).trans (nrm_le_of_mem_QC hw))).frameRule fv fa fo
  obtain ⟨⟨hf', hs⟩, hc⟩ := pre σ ⟨h, hentry⟩
  obtain ⟨⟨⟨-, hval⟩, hf''⟩, hc'⟩ := orbitMapStep _
    ⟨⟨(hf.data _ hf').1.1.input, hs, hf.center _ hf'⟩, hf'⟩
  rw [pointImage, Command.exec_seq, Command.cost_seq,
    coverMap_of_representative hj hx hit.2 hz he]
  exact ⟨⟨hf'', hval⟩, Nat.add_le_add hc hc'⟩

end B0180.Ram
