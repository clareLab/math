module

public import B0180.Algorithm.Chain
public import B0180.Lattice.MinimumHeight

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R : ℕ} [NeZero d] {v : ℕ → Fin d → ℤ}

theorem abs_elimDen_le {i : ℕ} (hR : 1 ≤ R) (hv : ∀ m < i, nrm (v m) ≤ R) :
    |elimDen v i| ≤ (elimBound R i : ℤ) := by
  induction i with
  | zero => simpa [elimDen, elimBound] using hR
  | succ i ih =>
    have hv' : ∀ m < i, nrm (v m) ≤ R := fun m hm => hv m (by omega)
    have h := abs_elimNum_le hv' i le_rfl (v i) (hv i (by omega))
    rw [elimDen]
    exact (abs_mul_le_sq (ih hv') (h _)).trans (by rw [elimBound]; omega)

def pivotEntry (k : ℕ) : Term :=
  .get 13 (.var k * inputDim + .get 14 (.var k))

def denominatorCommand : Command :=
  .seq (.assign 98 1) (.loop 99 (.var 80) (.assign 98 (.var 98 * pivotEntry 99)))

theorem val_pivotEntry {i m k : ℕ} {σ : State} (hy : YTable v i σ) (hp : PivotTable v i σ)
    (hk : σ.arrays 1 k = m) (hd : inputDim.val Q base σ = d)
    (hm : m < i) (hi : i ≤ d) (hdQ : d * d + d < Q) :
    (pivotEntry k).val Q base σ = elimNum v m (v m) (maxIndex (elimNum v m (v m))) := by
  let p := maxIndex (elimNum v m (v m))
  have hl : m * d ≤ d * d := Nat.mul_le_mul_right _ (by omega)
  have he : (Term.get 14 (.var k)).val Q base σ = (p.1 : ℤ) :=
    (Term.val_get_nat 14 (Term.val_var_nat hk) (by omega)).trans (hp m hm)
  have ht := p.2
  have he' := Term.val_add_nat
    (Term.val_mul_nat (Term.val_var_nat hk) hd (by omega)) he (by omega)
  exact (Term.val_get_nat 13 he' (by omega)).trans (hy m hm p)

theorem triple_denominator {F : State → Prop} {i : ℕ}
    (h98 : VarStable F 98) (h99 : VarStable F 99)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hi : ∀ σ, F σ → σ.arrays 1 80 = i)
    (hy : ∀ σ, F σ → YTable v i σ) (hp : ∀ σ, F σ → PivotTable v i σ)
    (hid : i ≤ d) (hdQ : d * d + d < Q) (hR : 1 ≤ R)
    (hv : ∀ m < i, nrm (v m) ≤ R) (hQ : elimBound R i ≤ Q) :
    Triple Q base denominatorCommand F (fun σ => F σ ∧ σ.arrays 1 98 = elimDen v i)
      (60 + i * 250) := by
  let I := fun m σ => F σ ∧ σ.arrays 1 98 = elimDen v m
  have init : Triple Q base (.assign 98 1) F (I 0) 8 :=
    Triple.assign fun σ h => ⟨h98 σ _ h, by rw [write_var_self, elimDen]; rfl⟩
  have step : ∀ m < i, Triple Q base (.assign 98 (.var 98 * pivotEntry 99))
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 99 m) (I (m + 1)) 200 := by
    intro m hm
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [pivotEntry, inputDim, Expression.length])
    obtain ⟨τ, ⟨hf, he⟩, rfl⟩ := h
    have hf' := h99 τ (m : ℤ) hf
    have hpiv := val_pivotEntry (k := 99) (hy _ hf') (hp _ hf') (write_var_self _ _ _)
      (hd _ hf') hm hid hdQ
    have hmq := (elimBound_mono R hm).trans hQ
    have hab := abs_elimDen_le (v := v) (i := m + 1) hR (fun j hj => hv j (by omega))
    refine ⟨h98 _ _ hf', ?_⟩
    rw [write_var_self, elimDen]
    have he' : (τ.write 1 99 m).arrays 1 98 = elimDen v m :=
      (write_var_ne (by decide) _).trans he
    exact val_mul_int (val_var_int he') hpiv (hab.trans (by exact_mod_cast hmq))
  have loop := Triple.loop (k := 99) (e := .var 80) (P := I 0) (I := I)
    (fun σ h => by rw [Term.val_var, hi σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  exact (init.seq loop).mono (fun _ h => h) (fun _ h => h)
    (by simp only [Term.toExpression_var, Expression.length]; omega)

end B0180.Ram
