module

public import B0180.Algorithm.Maximum
public import B0180.Lattice.ChainScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

omit [NeZero d] in
theorem nrm_eq_zero_iff {v : Fin d → ℤ} : nrm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext t
    have := natAbs_le_nrm v t
    show v t = 0
    omega
  · rintro rfl
    exact nrm_zero

theorem elimBound_mono (R : ℕ) {m i : ℕ} (h : m ≤ i) : elimBound R m ≤ elimBound R i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    show _ ≤ 2 * (_ * _)
    nlinarith

def chainElimTest : Command :=
  .seq (copyCommand 9 10)
    (.seq (elimCommand 10) (.seq (normCommand 10) (.assign 96 (1 - Term.eq (.var 72) 0))))

def chainTest : Command :=
  .seq orbitMapCommand (.cond (Term.eq (.var 51) (.var 50)) chainElimTest (.assign 96 0))

structure ChainFrame (s : Fin d → Equiv.Perm (Fin n)) (Λ : AddSubgroup (Fin d → ℤ)) (x : Fin n)
    (i : ℕ) (G : State → Prop) : Prop where
  base : ∀ σ, G σ → BaseFrame s σ
  center : ∀ σ, G σ → σ.arrays 1 50 = (x.1 : ℤ)
  level : ∀ σ, G σ → σ.arrays 1 80 = i
  ytab : ∀ σ, G σ → YTable (cv Λ) i σ
  ptab : ∀ σ, G σ → PivotTable (cv Λ) i σ
  v51 : VarStable G 51
  v52 : VarStable G 52
  v53 : VarStable G 53
  v54 : VarStable G 54
  v55 : VarStable G 55
  v56 : VarStable G 56
  v70 : VarStable G 70
  v72 : VarStable G 72
  v73 : VarStable G 73
  v81 : VarStable G 81
  v82 : VarStable G 82
  v83 : VarStable G 83
  v84 : VarStable G 84
  v85 : VarStable G 85
  v96 : VarStable G 96
  a10 : ArrayStable G 10

theorem orbitMapCommand_frameRule {F : State → Prop} (h51 : VarStable F 51) (h52 : VarStable F 52)
    (h53 : VarStable F 53) (h54 : VarStable F 54) (h55 : VarStable F 55)
    (h56 : VarStable F 56) :
    (∀ k, orbitMapCommand.writesVar k = true → VarStable F k) ∧
      (∀ j, orbitMapCommand.writesArray j = true → ArrayStable F j) ∧
      orbitMapCommand.writesOutput = false := by
  refine ⟨fun k hk => ?_, fun j hj => ?_, by decide⟩
  · simp only [orbitMapCommand, orbitMapCoordinate, orbitMapLetters, Command.writesVar,
        Bool.or_eq_true,
      beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp [orbitMapCommand, orbitMapCoordinate, orbitMapLetters, Command.writesArray] at hj

theorem triple_chainTest {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R : ℕ} {G : State → Prop}
    (hG : ChainFrame s Λ x i G) (hb : Sizes d n Q base) (h4 : 4 ≤ Q) (hRQ : R ≤ Q)
    (hmem : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x)) (hid : i ≤ d)
    (hv : ∀ m < i, nrm (cv Λ m) ≤ R) (hdQ : d * d + d < Q)
    (hBQ : 2 * (elimBound R i * elimBound R i) ≤ Q) {w : Fin d → ℤ} (hw : w ∈ box R) :
    Triple Q base chainTest (fun σ => G σ ∧ Slot d 9 w σ)
      (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w))
      (1000 + d * (3000 + R * 500 + 300 * d)) := by
  have hwR : ∀ t, (w t).natAbs ≤ R := fun t => (natAbs_le_nrm w t).trans (mem_box.1 hw)
  set H : State → Prop := fun σ => G σ ∧ Slot d 9 w σ with hH
  have hHv : ∀ k, VarStable G k → VarStable H k := fun k hk σ v h =>
    ⟨hk σ v h.1, varStable_slot 9 w k σ v h.2⟩
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (F := H) (hHv _ hG.v51) (hHv _ hG.v52)
    (hHv _ hG.v53) (hHv _ hG.v54) (hHv _ hG.v55) (hHv _ hG.v56)
  have s1 := ((triple_orbitMapCommand (s := s) (x := x) (w := w) hb h4 hRQ hwR).frameRule fv fa
    fo).mono (P' := H) (fun σ h => ⟨⟨(hG.base σ h.1), h.2, hG.center σ h.1⟩, h⟩)
    (fun σ h => (⟨h.2, h.1.2⟩ : H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ))) le_rfl
  have hval : ∀ σ, H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ) →
      (Term.eq (.var 51) (.var 50)).val Q base σ = if orbitMap s x w = x then 1 else 0 := by
    intro σ h
    simp only [Term.val_eq, Term.val_var, h.2, hG.center σ h.1.1]
    by_cases hc : orbitMap s x w = x
    · rw [ite_eq_left (by rw [hc]), ite_eq_left hc]
    · rw [ite_eq_right (fun h' => hc (Fin.ext (by exact_mod_cast h'))), ite_eq_right hc]
  by_cases hc : orbitMap s x w = x
  · have hwΛ : w ∈ Λ := (hmem w hw).2 hc
    set N := elimNum (cv Λ) i w with hN
    have c1 := triple_copy (F := fun σ => H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ))
      (a := 9) (b := 10) (w := w) (Q := Q) (base := base)
      (fun σ v h => ⟨hHv _ hG.v70 σ v h.1, (write_var_ne (by decide) v).trans h.2⟩)
      (fun σ i' v h => ⟨⟨hG.a10 σ i' v h.1.1, arrayStable_slot (by decide) w σ i' v h.1.2⟩, by
        rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
      (fun σ h => by have := (hG.base σ h.1.1).1; exact val_inputDim this hb)
      (fun σ h => h.1.2) (by omega)
    set E : State → Prop := fun σ => H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ) with hE
    have hEv : ∀ k, k ≠ 51 → VarStable G k → VarStable E k := fun k hk hk' σ v h =>
      ⟨hHv k hk' σ v h.1, (write_var_ne (Ne.symm hk) v).trans h.2⟩
    have hEa : ArrayStable E 10 := fun σ i' v h =>
      ⟨⟨hG.a10 σ i' v h.1.1, arrayStable_slot (by decide) w σ i' v h.1.2⟩, by
        rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩
    have hbound : ∀ m < i, ∀ t : Fin d, |elimNum (cv Λ) m (cv Λ m) t| ≤ elimBound R i ∧
        |elimNum (cv Λ) m w t| ≤ elimBound R i := fun m hm t =>
      ⟨(abs_elimNum_le hv m hm.le (cv Λ m) (hv m hm) t).trans
          (by exact_mod_cast elimBound_mono R hm.le),
        (abs_elimNum_le hv m hm.le w (mem_box.1 hw) t).trans
          (by exact_mod_cast elimBound_mono R hm.le)⟩
    have c2 := triple_elim (F := E) (a := 10) (v := cv Λ) (z := w) (i := i) (B := elimBound R i)
      (Q := Q) (base := base)
      (hEv 81 (by decide) hG.v81) (hEv 82 (by decide) hG.v82) (hEv 83 (by decide) hG.v83)
      (hEv 84 (by decide) hG.v84) (hEv 85 (by decide) hG.v85) hEa
      (fun σ h => by have := (hG.base σ h.1.1).1; exact val_inputDim this hb)
      (fun σ h => hG.level σ h.1.1) (fun σ h => hG.ytab σ h.1.1) (fun σ h => hG.ptab σ h.1.1)
      hid hdQ hbound hBQ
    have hNQ : ∀ t, |N t| ≤ Q := fun t => by
      have h1 := abs_elimNum_le hv i le_rfl w (mem_box.1 hw) t
      have h2 : elimBound R i ≤ Q := by nlinarith [Nat.le_mul_self (elimBound R i)]
      exact h1.trans (by exact_mod_cast h2)
    have c3 := triple_norm (F := fun σ => E σ ∧ Slot d 10 N σ) (a := 10) (w := N)
      (Q := Q) (base := base)
      (fun σ v h => ⟨hEv 70 (by decide) hG.v70 σ v h.1, varStable_slot 10 N 70 σ v h.2⟩)
      (fun σ v h => ⟨hEv 72 (by decide) hG.v72 σ v h.1, varStable_slot 10 N 72 σ v h.2⟩)
      (fun σ v h => ⟨hEv 73 (by decide) hG.v73 σ v h.1, varStable_slot 10 N 73 σ v h.2⟩)
      (fun σ h => by have := (hG.base σ h.1.1.1).1; exact val_inputDim this hb)
      (fun σ h => h.2) hNQ (by omega)
    have c4 : Triple Q base (.assign 96 (1 - Term.eq (.var 72) 0))
        (fun σ => (E σ ∧ Slot d 10 N σ) ∧ σ.arrays 1 72 = (nrm N : ℤ))
        (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w)) 50 := by
      refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [Expression.length])
      have hv1 : (1 - Term.eq (.var 72) 0).val Q base σ = if N ≠ 0 then 1 else 0 := by
        simp only [Term.val_sub, Term.val_eq, Term.val_var, h.2, Term.val_ofNat]
        by_cases hN0 : N = 0
        · rw [ite_eq_left (by rw [hN0, nrm_zero]), ite_eq_right (not_not.2 hN0),
            wrap_of_abs_le (by norm_num)]
          norm_num
        · have hn : nrm N ≠ 0 := fun h' => hN0 (nrm_eq_zero_iff.1 h')
          rw [ite_eq_right (by exact_mod_cast hn), ite_eq_left hN0,
            wrap_of_abs_le (by norm_num; omega)]
          norm_num
      rw [hv1]
      refine ⟨hG.v96 _ _ h.1.1.1.1, varStable_slot 9 w 96 _ _ h.1.1.1.2, ?_⟩
      rw [write_var_self]
      exact (isFlag_ite _).congr ⟨fun h' => ⟨hwΛ, h'⟩, fun h' => h'.2⟩
    have hthen : Triple Q base chainElimTest
        (fun σ => (H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ)) ∧
          (Term.eq (.var 51) (.var 50)).val Q base σ ≠ 0)
        (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w))
        (500 + d * (900 + 300 * d)) := by
      have := c1.seq (c2.seq (c3.seq c4))
      refine this.mono (fun σ h => h.1) (fun _ h => h) ?_
      have : i * (250 + d * 300) ≤ d * (250 + d * 300) := Nat.mul_le_mul_right _ hid
      nlinarith
    have helse : Triple Q base (.assign 96 0)
        (fun σ => (H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ)) ∧
          (Term.eq (.var 51) (.var 50)).val Q base σ = 0)
        (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w)) 50 := by
      refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [Expression.length])
      exfalso
      rw [hval σ h.1, ite_eq_left hc] at h
      exact one_ne_zero h.2
    refine (s1.seq (Triple.cond hthen helse)).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [Term.toExpression_eq, Term.toExpression_var, Expression.length]
    have : (900 + R * 500) ≤ (3000 + R * 500 + 300 * d) := by omega
    have := Nat.mul_le_mul_left d this
    rw [max_eq_left (Nat.le_add_right_of_le (by norm_num))]
    nlinarith
  · have hwΛ : w ∉ Λ := fun h => hc ((hmem w hw).1 h)
    have hthen : Triple Q base chainElimTest
        (fun σ => (H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ)) ∧
          (Term.eq (.var 51) (.var 50)).val Q base σ ≠ 0)
        (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w)) 0 := by
      intro σ h
      exfalso
      rw [hval σ h.1, ite_eq_right hc] at h
      exact h.2 rfl
    have helse : Triple Q base (.assign 96 0)
        (fun σ => (H σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ)) ∧
          (Term.eq (.var 51) (.var 50)).val Q base σ = 0)
        (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (ChainCand Λ i w)) 50 := by
      refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [Expression.length])
      refine ⟨hG.v96 _ _ h.1.1.1, varStable_slot 9 w 96 _ _ h.1.1.2, ?_⟩
      rw [write_var_self, Term.val_ofNat, Nat.cast_zero]
      exact isFlag_zero.congr ⟨False.elim, fun h' => hwΛ h'.1⟩
    refine (s1.seq (Triple.cond hthen helse)).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [Term.toExpression_eq, Term.toExpression_var, Expression.length]
    have : (900 + R * 500) ≤ (3000 + R * 500 + 300 * d) := by omega
    have := Nat.mul_le_mul_left d this
    rw [max_eq_right (Nat.zero_le 50)]
    nlinarith

end B0180.Ram
