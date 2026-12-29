module

public import B0180.Algorithm.Chain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

def levelStore : Command :=
  .seq (decodeCommand 9 (.var 90) (.var 92))
    (.seq (storeRow 12 9)
      (.seq (copyCommand 9 10)
        (.seq (elimCommand 10)
          (.seq (storeRow 13 10)
            (.seq (maxCommand 10)
              (.seq (.put 14 (.var 80) (.var 77)) (.assign 80 (.var 80 + 1))))))))

theorem triple_levelStore {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} {i j₀ : ℕ} (hb : Sizes d n Q base) (hid : i < d)
    (hcv : cv Λ i = boxVec R j₀) (hcl : ∀ m ≤ i, nrm (cv Λ m) ≤ R) (hRQ : 2 * R + 1 ≤ Q)
    (hdQ : d * d + d < Q) (hBQ : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base levelStore (fun σ => LevelFrame K Λ i σ ∧ σ.arrays 1 92 = j₀)
      (LevelFrame K Λ (i + 1)) (1000 + d * (2000 + 300 * d)) := by
  have hdd : d < Q := by nlinarith
  have cv' : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 →
      VarStable (Core K i 1) k :=
    fun k h1 h2 h3 h4 h5 h6 => varStable_core hK i 1 h1 h2 h3 h4 h5 h6
  have ca' : ∀ j, 9 ≤ j → j ≤ 14 → ArrayStable (Core K i 1) j :=
    fun j h1 h2 => arrayStable_core hK i 1 h1 h2
  have hdC : ∀ σ, Core K i 1 σ → inputDim.val Q base σ = d :=
    fun σ h => val_inputDim (hK.base σ h.1).1 hb
  have hBB : elimBound R i ≤ Q := by nlinarith [Nat.le_mul_self (elimBound R i)]
  have hcvR : ∀ m < i, nrm (cv Λ m) ≤ R := fun m hm => hcl m hm.le
  set Y := elimRows (cv Λ) i with hY
  have hYQ : ∀ t, |Y t| ≤ Q := fun t =>
    (abs_elimNum_le hcvR i le_rfl (cv Λ i) (hcl i le_rfl) t).trans (by exact_mod_cast hBB)
  set P0 : State → Prop := fun σ => LevelFrame K Λ i σ ∧ σ.arrays 1 92 = j₀ with hP0
  have p0v : ∀ k, k ≠ 92 → 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 →
      VarStable P0 k := fun k h0 h1 h2 h3 h4 h5 h6 σ v h =>
    ⟨⟨cv' k h1 h2 h3 h4 h5 h6 σ v h.1.1, varStable_tables Λ i k σ v h.1.2⟩,
      (write_var_ne (Ne.symm h0) v).trans h.2⟩
  have s1 := triple_decode (F := P0) (a := 9) (R := .var 90) (idx := .var 92) (Rn := R)
    (ix := j₀) (Q := Q) (base := base)
    (p0v 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (p0v 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun σ i' v h => ⟨⟨ca' 9 (by decide) (by decide) σ i' v h.1.1,
      arrayStable_tables Λ i (by decide) (by decide) (by decide) σ i' v h.1.2⟩,
      by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
    (fun σ h => hdC σ h.1.1) (fun σ h => by rw [Term.val_var]; exact hK.radius σ h.1.1.1)
    (fun σ h => by rw [Term.val_var]; exact h.2) hRQ hdd
  set F2 : State → Prop := fun σ => (Core K i 1 σ ∧ YTable (cv Λ) i σ ∧ PivotTable (cv Λ) i σ) ∧
    Slot d 9 (cv Λ i) σ with hF2
  have f2v : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 → VarStable F2 k :=
    fun k h1 h2 h3 h4 h5 h6 σ v h => ⟨⟨cv' k h1 h2 h3 h4 h5 h6 σ v h.1.1,
      varStable_ytab _ i k σ v h.1.2.1, varStable_pivot _ i k σ v h.1.2.2⟩,
      varStable_slot 9 _ k σ v h.2⟩
  have f2a : ∀ j, 9 ≤ j → j ≤ 14 → j ≠ 9 → j ≠ 13 → j ≠ 14 → ArrayStable F2 j :=
    fun j h1 h2 h3 h4 h5 σ i' v h => ⟨⟨ca' j h1 h2 σ i' v h.1.1,
      arrayStable_ytab h4 _ i σ i' v h.1.2.1, arrayStable_pivot h5 _ i σ i' v h.1.2.2⟩,
      arrayStable_slot h3 _ σ i' v h.2⟩
  have s2 := triple_storeRow (F := F2) (j := 12) (a := 9) (v := cv Λ) (i := i) (Q := Q)
    (base := base) (f2v 70 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (f2a 12 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun σ h => hdC σ h.1.1) (fun σ h => h.1.1.2.1) (fun σ h => h.2) hid hdQ
  set F3 : State → Prop := fun σ => F2 σ ∧ RowsTable d 12 (cv Λ) (i + 1) σ with hF3
  have f3v : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 → VarStable F3 k :=
    fun k h1 h2 h3 h4 h5 h6 σ v h => ⟨f2v k h1 h2 h3 h4 h5 h6 σ v h.1,
      varStable_rows 12 _ _ k σ v h.2⟩
  have f3a10 : ArrayStable F3 10 := fun σ i' v h =>
    ⟨f2a 10 (by decide) (by decide) (by decide) (by decide) (by decide) σ i' v h.1,
      arrayStable_rows (by decide) _ _ σ i' v h.2⟩
  have s3 := triple_copy (F := F3) (a := 9) (b := 10) (w := cv Λ i) (Q := Q) (base := base)
    (f3v 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) f3a10
    (fun σ h => hdC σ h.1.1.1) (fun σ h => h.1.2) hdd
  have hbound : ∀ m < i, ∀ t : Fin d, |elimNum (cv Λ) m (cv Λ m) t| ≤ elimBound R i ∧
      |elimNum (cv Λ) m (cv Λ i) t| ≤ elimBound R i := fun m hm t =>
    ⟨(abs_elimNum_le hcvR m hm.le (cv Λ m) (hcvR m hm) t).trans
        (by exact_mod_cast elimBound_mono R hm.le),
      (abs_elimNum_le hcvR m hm.le (cv Λ i) (hcl i le_rfl) t).trans
        (by exact_mod_cast elimBound_mono R hm.le)⟩
  have s4 := triple_elim (F := F3) (a := 10) (v := cv Λ) (z := cv Λ i) (i := i)
    (B := elimBound R i) (Q := Q) (base := base)
    (f3v 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f3v 82 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f3v 83 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f3v 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f3v 85 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) f3a10
    (fun σ h => hdC σ h.1.1.1) (fun σ h => h.1.1.1.2.1) (fun σ h => h.1.1.2.1)
    (fun σ h => h.1.1.2.2) hid.le hdQ hbound hBQ
  set F5 : State → Prop := fun σ => ((Core K i 1 σ ∧ PivotTable (cv Λ) i σ) ∧
    RowsTable d 12 (cv Λ) (i + 1) σ) ∧ Slot d 10 Y σ with hF5
  have f5v : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 → VarStable F5 k :=
    fun k h1 h2 h3 h4 h5 h6 σ v h => ⟨⟨⟨cv' k h1 h2 h3 h4 h5 h6 σ v h.1.1.1,
      varStable_pivot _ i k σ v h.1.1.2⟩, varStable_rows 12 _ _ k σ v h.1.2⟩,
      varStable_slot 10 _ k σ v h.2⟩
  have s5 := triple_storeRow (F := F5) (j := 13) (a := 10) (v := elimRows (cv Λ)) (i := i)
    (Q := Q) (base := base)
    (f5v 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun σ i' v h => ⟨⟨⟨ca' 13 (by decide) (by decide) σ i' v h.1.1.1,
      arrayStable_pivot (by decide) _ i σ i' v h.1.1.2⟩,
      arrayStable_rows (by decide) _ _ σ i' v h.1.2⟩,
      arrayStable_slot (by decide) _ σ i' v h.2⟩)
    (fun σ h => hdC σ h.1.1.1) (fun σ h => h.1.1.1.2.1) (fun σ h => h.2) hid hdQ
  set F6 : State → Prop := fun σ => F5 σ ∧ RowsTable d 13 (elimRows (cv Λ)) (i + 1) σ with hF6
  have f6v : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 → VarStable F6 k :=
    fun k h1 h2 h3 h4 h5 h6 σ v h => ⟨f5v k h1 h2 h3 h4 h5 h6 σ v h.1,
      varStable_rows 13 _ _ k σ v h.2⟩
  have s6 := triple_max (F := F6) (a := 10) (y := Y) (Q := Q) (base := base)
    (f6v 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f6v 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f6v 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f6v 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun σ h => hdC σ h.1.1.1.1) (fun σ h => h.1.2) hYQ hdd
  have s7 : Triple Q base (.put 14 (.var 80) (.var 77))
      (fun σ => F6 σ ∧ σ.arrays 1 77 = ((maxIndex Y : Fin d) : ℕ))
      (fun σ => Core K i 1 σ ∧ Tables Λ (i + 1) σ) 40 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨⟨⟨⟨hc, hpt⟩, hrow⟩, _⟩, hy⟩, h77⟩ := h
    simp only [Term.val_var]
    rw [hc.2.1, emod_nat (show i < Q by omega), h77]
    refine ⟨ca' 14 (by decide) (by decide) σ _ _ hc, arrayStable_rows (by decide) _ _ σ _ _ hrow,
      arrayStable_rows (by decide) _ _ σ _ _ hy, fun m hm => ?_⟩
    show (σ.write (14 + 2) i _).arrays 16 m = _
    rw [State.write_arrays]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
    · rw [ite_eq_right (by omega)]
      exact hpt m hm
    · subst hm
      rw [ite_eq_left ⟨rfl, rfl⟩]
      rfl
  have s8 : Triple Q base (.assign 80 (.var 80 + 1))
      (fun σ => Core K i 1 σ ∧ Tables Λ (i + 1) σ) (LevelFrame K Λ (i + 1)) 50 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    have hv : (Term.var 80 + 1).val Q base σ = ((i + 1 : ℕ) : ℤ) :=
      Term.val_add_nat (Term.val_var_nat h.1.2.1) (Term.val_ofNat 1) (by omega)
    rw [hv]
    exact ⟨⟨hK.vars 80 (by decide) (by decide) (by decide) (by decide) σ _ h.1.1,
      write_var_self _ _ _, (write_var_ne (by decide) _).trans h.1.2.2⟩,
      varStable_tables Λ (i + 1) 80 σ _ h.2⟩
  have b12 : ∀ σ, P0 σ ∧ Slot d 9 (boxVec R j₀) σ → F2 σ ∧ RowsTable d 12 (cv Λ) i σ :=
    fun σ h => ⟨⟨⟨h.1.1.1, h.1.1.2.2.1, h.1.1.2.2.2⟩, by rw [hcv]; exact h.2⟩, h.1.1.2.1⟩
  have b45 : ∀ σ, F3 σ ∧ Slot d 10 (elimNum (cv Λ) i (cv Λ i)) σ →
      F5 σ ∧ RowsTable d 13 (elimRows (cv Λ)) i σ :=
    fun σ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2.1⟩
  refine (s1.seq ((s2.mono b12 (fun _ h => h) le_rfl).seq (s3.seq
    ((s4.mono (fun _ h => h) b45 le_rfl).seq (s5.seq (s6.seq (s7.seq s8))))))).mono
    (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  have : i * (250 + d * 300) ≤ d * (250 + d * 300) := Nat.mul_le_mul_right _ hid.le
  nlinarith

end B0180.Ram
