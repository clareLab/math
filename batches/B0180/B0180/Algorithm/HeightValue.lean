module

public import B0180.Algorithm.Denominator
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R : ℕ} {G : State → Prop}

structure HeightFrame (s : Fin d → Equiv.Perm (Fin n)) (Λ : AddSubgroup (Fin d → ℤ))
    (x : Fin n) (i : ℕ) (G : State → Prop) : Prop extends ChainFrame s Λ x i G where
  ys : ∀ σ, G σ → YTable (cv Λ) (i + 1) σ
  ps : ∀ σ, G σ → PivotTable (cv Λ) (i + 1) σ
  den : ∀ σ, G σ → σ.arrays 1 98 = elimDen (cv Λ) i

def scaledTerm : Term := .var 98 * .get 10 (.get 14 (.var 80))

def heightProjection : Command :=
  .seq (.seq (copyCommand 9 10) (elimCommand 10))
    (.seq (.assign 96 scaledTerm) (.seq (.assign 81 (.var 80)) (elimLevel 10)))

def heightTest : Command :=
  .seq (.seq orbitMapCommand heightProjection)
    (.seq (normCommand 10)
      (.cond (.eq (.var 51) (.var 50))
        (.cond (.eq (.var 72) 0) .skip (.assign 96 0)) (.assign 96 0)))

theorem val_scaledTerm {σ : State} {w : Fin d → ℤ} (hG : HeightFrame s Λ x i G)
    (hg : G σ) (hsl : Slot d 10 (elimNum (cv Λ) i w) σ) (hid : i < d) (hdQ : d < Q)
    (hR : 1 ≤ R) (hv : ∀ m < i, nrm (cv Λ m) ≤ R) (hw : nrm w ≤ R)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    scaledTerm.val Q base σ = scaledLam Λ i w := by
  let p := maxIndex (elimNum (cv Λ) i (cv Λ i))
  have ep : (Term.get 14 (.var 80)).val Q base σ = (p.1 : ℤ) :=
    (Term.val_get_nat 14 (Term.val_var_nat (hG.level σ hg)) (hid.trans hdQ)).trans
      (hG.ps σ hg i (Nat.lt_succ_self _))
  have he := (Term.val_get_nat 10 ep (p.2.trans hdQ)).trans (hsl p)
  have ha := abs_mul_le_sq (abs_elimDen_le hR hv) (abs_elimNum_le hv i le_rfl w hw p)
  exact val_mul_int (val_var_int (hG.den σ hg)) he (ha.trans (by omega))

theorem triple_heightProjection (hG : HeightFrame s Λ x i G) (hb : Sizes d n Q base)
    (hid : i < d) (hR : 1 ≤ R) (hv : ∀ m < i + 1, nrm (cv Λ m) ≤ R) (hdQ : d * d + d < Q)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) {w : Fin d → ℤ} (hw : nrm w ≤ R)
    (y : ℤ) :
    Triple Q base heightProjection
      (fun σ => (G σ ∧ Slot d 9 w σ) ∧ σ.arrays 1 51 = y)
      (fun σ => (((G σ ∧ Slot d 9 w σ) ∧ σ.arrays 1 51 = y) ∧
        σ.arrays 1 96 = scaledLam Λ i w) ∧ Slot d 10 (elimNum (cv Λ) (i + 1) w) σ)
      (500 + d * 400 + i * (250 + d * 300)) := by
  let F := fun σ => (G σ ∧ Slot d 9 w σ) ∧ σ.arrays 1 51 = y
  have fv : ∀ k, k ≠ 51 → VarStable G k → VarStable F k :=
    fun k hk v => (v.and (varStable_slot _ _ _)).and (varStable_var hk _)
  have fa : ArrayStable F 10 :=
    (hG.a10.and (arrayStable_slot (by decide) w)).and (arrayStable_var _ _ _)
  have fd : ∀ σ, F σ → inputDim.val Q base σ = d :=
    fun σ h => val_inputDim (hG.base σ h.1.1).1 hb
  have cp := triple_copy (a := 9) (w := w) (fv 70 (by decide) hG.v70) fa fd
    (fun _ h => h.1.2) (by omega)
  have bounded : ∀ m < i + 1, ∀ t : Fin d,
      |elimNum (cv Λ) m (cv Λ m) t| ≤ (elimBound R i : ℤ) ∧
      |elimNum (cv Λ) m w t| ≤ (elimBound R i : ℤ) := by
    intro m hm t
    have hle : (elimBound R m : ℤ) ≤ elimBound R i := by
      exact_mod_cast elimBound_mono R (show m ≤ i by omega)
    exact ⟨(abs_elimNum_le hv m hm.le _ (hv m hm) t).trans hle,
      (abs_elimNum_le hv m hm.le _ hw t).trans hle⟩
  have el := triple_elim (v := cv Λ) (z := w) (i := i)
    (fv 81 (by decide) hG.v81) (fv 82 (by decide) hG.v82) (fv 83 (by decide) hG.v83)
    (fv 84 (by decide) hG.v84) (fv 85 (by decide) hG.v85) fa fd
    (fun σ h => hG.level σ h.1.1) (fun σ h => hG.ytab σ h.1.1) (fun σ h => hG.ptab σ h.1.1)
    hid.le hdQ (fun m hm => bounded m (by omega)) hQ
  let H := fun σ => F σ ∧ σ.arrays 1 96 = scaledLam Λ i w
  have hv' : ∀ k, k ≠ 51 → k ≠ 96 → VarStable G k → VarStable H k :=
    fun k h1 h2 v => (fv k h1 v).and (varStable_var h2 _)
  have save : Triple Q base (.assign 96 scaledTerm)
      (fun σ => F σ ∧ Slot d 10 (elimNum (cv Λ) i w) σ)
      (fun σ => H σ ∧ Slot d 10 (elimNum (cv Λ) i w) σ) 100 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [scaledTerm, Expression.length])
    exact ⟨⟨fv 96 (by decide) hG.v96 σ _ h.1, (write_var_self _ _ _).trans
      (val_scaledTerm hG h.1.1.1 h.2 hid (by omega) hR (fun m hm => hv m (by omega)) hw hQ)⟩,
      varStable_slot 10 _ 96 σ _ h.2⟩
  have next := triple_elimLevel (v := cv Λ) (z := w) (m := i) (i := i + 1)
    (hv' 81 (by decide) (by decide) hG.v81) (hv' 82 (by decide) (by decide) hG.v82)
    (hv' 83 (by decide) (by decide) hG.v83) (hv' 84 (by decide) (by decide) hG.v84)
    (hv' 85 (by decide) (by decide) hG.v85) (fa.and (arrayStable_var _ _ _))
    (fun σ h => fd σ h.1) (fun σ h => hG.ys σ h.1.1.1) (fun σ h => hG.ps σ h.1.1.1)
    (Nat.lt_succ_self _) hid hdQ (bounded i (Nat.lt_succ_self _)) hQ
  have set : Triple Q base (.assign 81 (.var 80))
      (fun σ => H σ ∧ Slot d 10 (elimNum (cv Λ) i w) σ)
      (fun σ => ∃ τ, (H τ ∧ Slot d 10 (elimNum (cv Λ) i w) τ) ∧ σ = τ.write 1 81 i) 20 := by
    refine (Triple.assign fun σ h => ⟨σ, h, ?_⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [Term.val_var, hG.level σ h.1.1.1.1]
  exact ((cp.seq el).seq (save.seq (set.seq next))).mono
    (fun _ h => h) (fun _ h => h) (by omega)

end B0180.Ram
