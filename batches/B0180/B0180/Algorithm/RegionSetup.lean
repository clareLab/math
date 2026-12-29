module

public import B0180.Algorithm.RegionFrame

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

def activeParameters : Command :=
  .seq (.seq (.assign 80 (.var 88)) (.assign 103 (.var 109)))
    (.seq (.assign 106 (.var 110)) (.assign 118 (.var 33 * .var 40)))

def regionSetup : Command :=
  .seq (.seq (.seq (.seq (.assign 116 (.var 88)) tableParameters) activeParameters)
    (mulPower 119 117 1 (radix (.var 118)) inputDim)) denominatorCommand

def ActiveRadius (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ) (F : State → Prop)
    (σ : State) : Prop :=
  let l := levC s x r
  (((CenterTables s x r B F σ ∧ σ.arrays 1 80 = l) ∧
    σ.arrays 1 103 = tableOffset d B l) ∧ σ.arrays 1 106 = reductionRadius d B l) ∧
    σ.arrays 1 118 = ((c0B d * r : ℕ) : ℤ)

theorem triple_activeParameters (hf : RegionInput s x r B F) (hr : c0B d * r ≤ Q) :
    Triple Q base activeParameters
      (fun σ => CenterTables s x r B F σ ∧ TablePosition d B (levC s x r) σ)
      (ActiveRadius s x r B F) 120 := by
  intro σ h
  obtain ⟨hg, ho, hp, -⟩ := h
  let l := levC s x r
  let τ := σ.write 1 80 l
  let υ := τ.write 1 103 (tableOffset d B l)
  let ρ := υ.write 1 106 (reductionRadius d B l)
  have ht : CenterTables s x r B F τ := centerTables_var hf (k := 80) (by decide) σ _ hg
  have hu : CenterTables s x r B F υ := centerTables_var hf (k := 103) (by decide) τ _ ht
  have hρ : CenterTables s x r B F ρ := centerTables_var hf (k := 106) (by decide) υ _ hu
  have e1 : τ.arrays 1 109 = tableOffset d B l := (write_var_ne (by decide) _).trans ho
  have e2 : υ.arrays 1 110 = reductionRadius d B l :=
    (write_var_ne (by decide) _).trans ((write_var_ne (by decide) _).trans hp)
  have e3 : (Term.var 33 * .var 40).val Q base ρ = ((c0B d * r : ℕ) : ℤ) :=
    Term.val_mul_nat (Term.val_var_nat (hf.constant ρ hρ.original))
      (Term.val_var_nat (hf.input.radius ρ hρ.original)) hr
  constructor
  · simp only [activeParameters, Command.exec_seq, Command.exec_assign]
    rw [Term.val_var, hg.active, Term.val_var, e1, Term.val_var, e2, e3]
    refine ⟨⟨⟨⟨centerTables_var hf (k := 118) (by decide) ρ _ hρ, ?_⟩, ?_⟩, ?_⟩,
      write_var_self _ _ _⟩
    · rw [write_var_ne (by decide), write_var_ne (by decide), write_var_ne (by decide),
        write_var_self]
    · rw [write_var_ne (by decide), write_var_ne (by decide), write_var_self]
    · rw [write_var_ne (by decide), write_var_self]
  · simp [activeParameters, Command.cost, Expression.length]

theorem triple_regionSetup (hf : RegionInput s x r B F) (hb : Sizes d n Q base)
    (hr : 1 ≤ r) (hl : LatticeBounds d r Q) (hq : ReductionSizes d B Q) :
    Triple Q base regionSetup (CenterTables s x r B F) (RegionReady s x r B F)
      (650 + d * 900) := by
  let G := CenterTables s x r B F
  let H := ActiveRadius s x r B F
  let l := levC s x r
  let K := kRho d * r
  have hd : l ≤ d := lev_le_d _ _
  have hk : r ≤ K := by unfold K; have := twice_le_orbitMap d r; omega
  have hc : c0B d * r ≤ K := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have hq' := hl.radius
  change 2 * K + 1 ≤ Q at hq'
  have p : TableParameters d B Q base G :=
    ⟨fun σ h => val_inputDim (hf.input.base σ h.original).1 hb, fun _ h => h.1.1.2,
      fun σ h => hf.bound σ h.original, fun _ h => h.1.2,
      fun k h1 h2 => centerTables_var hf (by omega)⟩
  have init : Triple Q base (.assign 116 (.var 88)) G
      (fun σ => G σ ∧ σ.arrays 1 116 = l) 20 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    exact ⟨centerTables_var hf (by decide) σ _ h, (write_var_self _ _ _).trans h.active⟩
  have pos := triple_tableParameters p hq hd
  have pre := (init.seq pos).seq (triple_activeParameters hf (by omega))
  have hs : ∀ k, k = 117 ∨ k = 119 → VarStable H k := fun k h =>
    ((((centerTables_var hf (k := k) (by omega)).and (varStable_var (by omega) _)).and
      (varStable_var (by omega) _)).and (varStable_var (by omega) _)).and
        (varStable_var (by omega) _)
  have size := triple_mulPower (u := 1) (v := radix (.var 118)) (e := inputDim)
    (show 119 ≠ 117 by decide) (hs 119 (by decide)) (hs 117 (by decide))
    (fun _ _ => Term.val_ofNat 1)
    (fun _ h => val_radix (Term.val_var_nat h.2) (by omega))
    (fun σ h => p.dim σ h.1.1.1.1) (by omega)
    (by rw [one_mul]; exact (Nat.pow_le_pow_left (by omega) _).trans hl.count)
  rw [one_mul] at size
  have hd' := hl.dim
  have he := hl.elim
  have hle : elimBound (kRho d * r) d ≤ Q := by
    nlinarith [Nat.le_mul_self (elimBound (kRho d * r) d)]
  have den := triple_denominator (F := ActiveData s x r B F) (i := l)
    (activeData_var hf (by decide)) (activeData_var hf (by decide))
    (fun σ h => p.dim σ h.tables) (fun _ h => h.1.1.1.1.2)
    (fun _ h => h.tables.ys) (fun _ h => h.tables.ps)
    hd hd' (hr.trans hk) (fun _ hm => (cl_le_C hm).trans hk)
    ((elimBound_mono K hd).trans hle)
  refine ((pre.seq size).seq den).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, radix, Term.toExpression_mul, Term.toExpression_add,
    Term.toExpression_input, Term.toExpression_var, Term.toExpression_ofNat,
    Expression.length, length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
