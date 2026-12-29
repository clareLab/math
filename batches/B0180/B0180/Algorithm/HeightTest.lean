module

public import B0180.Algorithm.HeightValue
public import B0180.Algorithm.PositiveMinimum
public import B0180.Algorithm.Radius
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R : ℕ} {G : State → Prop}

def heightTestCost (d R : ℕ) := 1000 + d * (2000 + R * 500 + d * 300)

theorem triple_heightTest (hG : HeightFrame s Λ x i G) (hb : Sizes d n Q base)
    (ho : Out Λ (Wc Λ i)) (h4 : 4 ≤ Q) (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hv : ∀ m < i + 1, nrm (cv Λ m) ≤ R) (hdQ : d * d + d < Q)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) {w : Fin d → ℤ} (hw : nrm w ≤ R)
    (hm : w ∈ Λ ↔ orbitMap s x w = x) :
    Triple Q base heightTest (fun σ => G σ ∧ Slot d 9 w σ)
      (fun σ => G σ ∧ Slot d 9 w σ ∧ σ.arrays 1 96 = heightValue Λ i w)
      (heightTestCost d R) := by
  let H := fun σ => G σ ∧ Slot d 9 w σ
  have v : ∀ k, VarStable G k → VarStable H k :=
    fun k hk => hk.and (varStable_slot _ _ _)
  have hid := lt_d_of_out Λ ho
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (v _ hG.v51) (v _ hG.v52)
    (v _ hG.v53) (v _ hG.v54) (v _ hG.v55) (v _ hG.v56)
  let y := ((orbitMap s x w).1 : ℤ)
  have orbitMapStep := ((triple_orbitMapCommand (s := s) (x := x) (w := w) hb h4 hRQ
    (fun t => (natAbs_le_nrm w t).trans hw)).frameRule fv fa fo).mono (P' := H)
    (fun σ h => ⟨⟨hG.base σ h.1, h.2, hG.center σ h.1⟩, h⟩)
    (fun σ h => (⟨h.2, h.1.2⟩ : H σ ∧ σ.arrays 1 51 = y)) le_rfl
  have proj := triple_heightProjection hG hb hid hR hv hdQ hQ hw y
  let N := elimNum (cv Λ) (i + 1) w
  let F := fun σ => ((H σ ∧ σ.arrays 1 51 = y) ∧ σ.arrays 1 96 = scaledLam Λ i w) ∧
    Slot d 10 N σ
  have st : ∀ k, k ≠ 51 → k ≠ 96 → VarStable G k → VarStable F k :=
    fun k h1 h2 hk => (((v k hk).and (varStable_var h1 _)).and
      (varStable_var h2 _)).and (varStable_slot _ _ _)
  have hn : ∀ t, |N t| ≤ (Q : ℤ) := fun t =>
    (abs_elimNum_le hv (i + 1) le_rfl _ hw t).trans (by
      rw [elimBound]
      exact_mod_cast hQ)
  have norm := triple_norm (w := N) (a := 10)
    (st 70 (by decide) (by decide) hG.v70) (st 72 (by decide) (by decide) hG.v72)
    (st 73 (by decide) (by decide) hG.v73)
    (fun σ h => val_inputDim (hG.base σ h.1.1.1.1).1 hb) (fun _ h => h.2) hn (by omega)
  have last : Triple Q base
      (.cond (.eq (.var 51) (.var 50))
        (.cond (.eq (.var 72) 0) .skip (.assign 96 0)) (.assign 96 0))
      (fun σ => F σ ∧ σ.arrays 1 72 = nrm N)
      (fun σ => G σ ∧ Slot d 9 w σ ∧ σ.arrays 1 96 = heightValue Λ i w) 100 := by
    intro σ h
    obtain ⟨⟨⟨⟨hf, hy⟩, he⟩, -⟩, h72⟩ := h
    have hc : σ.arrays 1 51 = σ.arrays 1 50 ↔ w ∈ Λ := by
      rw [hy, hG.center σ hf.1, hm]
      unfold y
      exact ⟨fun h => Fin.ext (by exact_mod_cast h), fun h => by rw [h]⟩
    have hw' : (nrm N : ℤ) = 0 ↔ N = 0 := by simp [nrm_eq_zero_iff]
    have hzero : (σ.write 1 96 0).arrays 1 96 = 0 := write_var_self _ _ _
    have hf' := v 96 hG.v96 σ 0 hf
    have hh : w ∈ Hs Λ (i + 1) ↔ w ∈ Λ ∧ N = 0 := mem_Hs_succ_iff ho
    rw [Command.exec_cond, Command.cost_cond]
    by_cases h1 : w ∈ Λ
    · have hyes : (Term.eq (.var 51) (.var 50)).val Q base σ ≠ 0 := by
        rw [Term.val_eq, Term.val_var, Term.val_var, ite_eq_left (hc.2 h1)]
        exact one_ne_zero
      rw [ite_eq_left hyes, ite_eq_left hyes, Command.exec_cond, Command.cost_cond]
      have hnz : (Term.eq (.var 72) 0).val Q base σ ≠ 0 ↔ N = 0 := by
        rw [Term.val_eq, Term.val_var, h72, Term.val_ofNat, Nat.cast_zero]
        exact (isFlag_ite _).ne_zero_iff.trans hw'
      by_cases h2 : N = 0
      · have val : heightValue Λ i w = scaledLam Λ i w := ite_eq_left (hh.2 ⟨h1, h2⟩)
        rw [ite_eq_left (hnz.2 h2), ite_eq_left (hnz.2 h2), val]
        exact ⟨⟨hf.1, hf.2, he⟩, by simp [Command.cost, Expression.length]⟩
      · have val : heightValue Λ i w = 0 := ite_eq_right (fun h => h2 (hh.mp h).2)
        rw [ite_eq_right (mt hnz.1 h2), ite_eq_right (mt hnz.1 h2), val]
        exact ⟨⟨hf'.1, hf'.2, hzero⟩, by simp [Command.cost, Expression.length]⟩
    · have val : heightValue Λ i w = 0 := ite_eq_right (fun h => h1 (hh.mp h).1)
      have hno : ¬ (Term.eq (.var 51) (.var 50)).val Q base σ ≠ 0 := by
        rw [Term.val_eq, Term.val_var, Term.val_var, ite_eq_right (mt hc.1 h1)]
        exact not_not.2 rfl
      rw [ite_eq_right hno, ite_eq_right hno, val]
      exact ⟨⟨hf'.1, hf'.2, hzero⟩, by simp [Command.cost, Expression.length]⟩
  refine ((orbitMapStep.seq proj).seq (norm.seq last)).mono (fun _ h => h) (fun _ h => h) ?_
  unfold heightTestCost
  nlinarith [Nat.mul_le_mul_right (250 + d * 300) hid.le]

end B0180.Ram
