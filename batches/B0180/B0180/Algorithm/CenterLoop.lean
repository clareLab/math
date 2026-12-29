module

public import B0180.Algorithm.Initialize
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base j K U : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {body : Command}

def ScaleData (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (σ : State) : Prop :=
  (FixedData s K σ ∧ σ.arrays 1 40 = scl K j) ∧ SourceFlags 7 (· ∈ cent s K j) σ

def CenterStart (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  (ScaleData s K j σ ∧ σ.arrays 1 50 = x.1) ∧ PartialCover s K j x.1 σ

def CenterStepSpec (body : Command) (s : Fin d → Equiv.Perm (Fin n)) (K j Q base U : ℕ) : Prop :=
  ∀ x ∈ cent s K j, Triple Q base body (CenterStart s K j x)
    (fun σ => ScaleData s K j σ ∧ PartialCover s K j (x.1 + 1) σ) (U * (n + 1) ^ 2)

theorem scaleData_var {k : ℕ} (h : 40 < k) : VarStable (ScaleData s K j) k := by
  intro σ v hs
  exact ⟨⟨fixed_var (by omega) σ v hs.1.1, (write_var_ne (by omega) _).trans hs.1.2⟩,
    sourceFlags_write_var hs.2 _⟩

theorem scaleData_array {a : ℕ} (h : 8 ≤ a) : ArrayStable (ScaleData s K j) a := by
  intro σ m v hs
  exact ⟨⟨fixed_array (by omega) σ m v hs.1.1, arrayStable_var _ _ a σ m v hs.1.2⟩,
    sourceFlags_write_other hs.2 (by omega) _⟩

def centerLoop (body : Command) :=
  Command.loop 50 inputSize (.cond (.get 7 (.var 50)) body .skip)

noncomputable def centerCharge (s : Fin d → Equiv.Perm (Fin n)) (K j U m : ℕ) :=
  if h : m < n then
    30 + if (⟨m, h⟩ : Fin n) ∈ cent s K j then U * (n + 1) ^ 2 else 0
  else 0

theorem sum_centerCharge (s : Fin d → Equiv.Perm (Fin n)) (K j U : ℕ) :
    ∑ m ∈ range n, centerCharge s K j U m =
      n * 30 + (cent s K j).card * (U * (n + 1) ^ 2) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have e : ∀ x : Fin n, centerCharge s K j U x.1 =
      30 + if x ∈ cent s K j then U * (n + 1) ^ 2 else 0 := by
    intro x
    simp [centerCharge, x.2]
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, filter_mem_eq_inter, univ_inter]

theorem triple_centerLoop (hb : Sizes d n Q base) (hbody : CenterStepSpec body s K j Q base U) :
    Triple Q base (centerLoop body)
      (fun σ => ScaleData s K j σ ∧ PartialCover s K j 0 σ) (ScaleStart s K (j + 1))
      (50 + n * 80 + (cent s K j).card * (U * (n + 1) ^ 2)) := by
  let I := fun m σ => ScaleData s K j σ ∧ PartialCover s K j m σ
  have step : ∀ m < n, Triple Q base (.cond (.get 7 (.var 50)) body .skip)
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 50 m) (I (m + 1)) (centerCharge s K j U m) := by
    intro m hm
    rintro _ ⟨τ, ⟨hs, hc⟩, rfl⟩
    let x : Fin n := ⟨m, hm⟩
    let σ := τ.write 1 50 m
    have hs' : ScaleData s K j σ := scaleData_var (by decide) τ _ hs
    have he : σ.arrays 1 50 = m := write_var_self _ _ _
    have hflag : (Term.get 7 (.var 50)).val Q base σ ≠ 0 ↔ x ∈ cent s K j := by
      rw [Term.val_get_nat 7 (Term.val_var_nat he) (by have := hb.q; omega)]
      exact (hs'.2 x).ne_zero_iff
    rw [Command.exec_cond, Command.cost_cond, centerCharge, dite_eq_left hm]
    by_cases hx : x ∈ cent s K j
    · rw [ite_eq_left (hflag.2 hx), ite_eq_left (hflag.2 hx), ite_eq_left hx]
      obtain ⟨hpost, hcost⟩ := hbody x hx σ ⟨⟨hs', he⟩, hc.write _ _⟩
      refine ⟨hpost, ?_⟩
      simp only [Term.toExpression_get, Term.toExpression_var, Expression.length,
        length_systemCell]
      exact Nat.add_le_add (by decide) hcost
    · rw [ite_eq_right (mt hflag.1 hx), ite_eq_right (mt hflag.1 hx), ite_eq_right hx]
      refine ⟨⟨hs', (hc.write 50 m).advance (fun y => ?_)⟩,
        by simp [Command.cost, Expression.length]⟩
      rw [processed_succ]
      exact (or_iff_left (fun h => hx (by
        have he : y = x := Fin.ext h.2.2
        rw [← he]
        exact h.2.1))).symm
  have loop := Triple.loop_budget (I := I) (P := I 0) (k := 50) (e := inputSize)
    (fun σ h => by rw [val_inputSize h.1.1.1.input.1 hb, Int.toNat_natCast])
    (fun _ h => h) step
  refine loop.mono (fun _ h => h) (fun σ h => ⟨h.1.1.1, h.2.advance (fun _ => processed_end)⟩) ?_
  rw [sum_centerCharge]
  simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

end B0180.Ram
