module

public import B0180.Algorithm.BoxRows

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base : ℕ}

def boxLoop (body : Command) : Command :=
  .loop 187 (.var 188) (.seq (decodeCommand 9 (.var 189) (.var 187)) body)

def boxStart (R : Term) : Command :=
  .seq (.assign 189 R) (mulPower 188 171 1 (radix (.var 189)) inputDim)

theorem triple_boxLoop {I : ℕ → State → Prop} {body : Command} {R T : ℕ}
    (hd : ∀ i σ, I i σ → inputDim.val Q base σ = d)
    (hR : ∀ i σ, I i σ → σ.arrays 1 189 = R)
    (hN : ∀ σ, I 0 σ → σ.arrays 1 188 = ((2 * R + 1) ^ d : ℕ))
    (hv : ∀ i, ∀ k, k = 70 ∨ k = 71 ∨ k = 187 → VarStable (I i) k)
    (ha : ∀ i, ArrayStable (I i) 9)
    (hb : ∀ i < (2 * R + 1) ^ d, Triple Q base body
      (fun σ => (I i σ ∧ σ.arrays 1 187 = i) ∧ Slot d 9 (boxVec R i) σ) (I (i + 1)) T)
    (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (boxLoop body) (I 0) (I ((2 * R + 1) ^ d))
      (50 + (2 * R + 1) ^ d * (150 + d * 400 + T)) := by
  have step : ∀ i < (2 * R + 1) ^ d, Triple Q base
      (.seq (decodeCommand 9 (.var 189) (.var 187)) body)
      (fun σ => I i σ ∧ σ.arrays 1 187 = i) (I (i + 1)) (60 + d * 400 + T) := by
    intro i hi
    have dec := triple_decode (Q := Q) (base := base) (F := fun σ => I i σ ∧ σ.arrays 1 187 = i)
      (a := 9) (R := .var 189) (idx := .var 187) (Rn := R) (ix := i)
      ((hv i 70 (by omega)).and (varStable_var (by decide) _))
      ((hv i 71 (by omega)).and (varStable_var (by decide) _))
      ((ha i).and (arrayStable_var _ _ _)) (fun σ h => hd i σ h.1)
      (fun σ h => Term.val_var_nat (hR i σ h.1)) (fun σ h => Term.val_var_nat h.2) hRQ hdQ
    refine (dec.seq (hb i hi)).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [Term.toExpression_var, Expression.length]
    omega
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 187) (e := .var 188)
    (N := (2 * R + 1) ^ d) (b := .seq (decodeCommand 9 (.var 189) (.var 187)) body)
    (T := 60 + d * 400 + T) (P := I 0) (I := I)
    (fun σ h => by rw [Term.val_var, hN σ h, Int.toNat_natCast]) (fun σ h => h)
    (fun i _ => hv i 187 (by omega)) step
  refine lp.mono (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  have := Nat.mul_le_mul_left ((2 * R + 1) ^ d)
    (show 47 + (60 + d * 400 + T) ≤ 150 + d * 400 + T by omega)
  omega

theorem triple_boxStart {F : State → Prop} {Rt : Term} {R : ℕ}
    (h189 : VarStable F 189) (h188 : VarStable F 188) (h171 : VarStable F 171)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hR : ∀ σ, F σ → Rt.val Q base σ = R)
    (hRQ : 2 * R + 1 ≤ Q) (hNQ : (2 * R + 1) ^ d ≤ Q) :
    Triple Q base (boxStart Rt) F
      (fun σ => (F σ ∧ σ.arrays 1 189 = R) ∧ σ.arrays 1 188 = ((2 * R + 1) ^ d : ℕ))
      (Rt.toExpression.length + 100 + d * 200) := by
  let G := fun σ => F σ ∧ σ.arrays 1 189 = R
  have a1 : Triple Q base (.assign 189 Rt) F G (Rt.toExpression.length + 7) :=
    Triple.assign fun σ h => ⟨h189 σ _ h, by rw [write_var_self, hR σ h]⟩
  have pw := triple_mulPower (F := G) (Q := Q) (base := base) (u := 1)
    (v := radix (.var 189)) (e := inputDim) (a := 1) (b := 2 * R + 1) (N := d)
    (show 188 ≠ 171 by decide) (h188.and (varStable_var (by decide) _))
    (h171.and (varStable_var (by decide) _)) (fun _ _ => Term.val_ofNat 1)
    (fun σ h => val_radix (Term.val_var_nat h.2) hRQ) (fun σ h => hd σ h.1) (by omega)
    (by rwa [one_mul])
  rw [one_mul] at pw
  refine (a1.seq pw).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, radix, Term.toExpression_input, Term.toExpression_add,
    Term.toExpression_mul, Term.toExpression_var, Term.toExpression_ofNat,
    Expression.length, length_systemCell, length_wrapExpression]
  omega

theorem triple_boxCuts {G : State → Prop} {body : Command} {a R N T : ℕ} {f0 : ℕ → Cut d}
    {A : (Fin d → ℤ) → Cut d → Prop} (hN : N = (2 * R + 1) ^ d)
    (hd : ∀ σ, G σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, G σ → σ.arrays 1 189 = R) (h188 : ∀ σ, G σ → σ.arrays 1 188 = (N : ℤ))
    (hv : ∀ k, k = 70 ∨ k = 71 ∨ k = 187 → VarStable G k) (h9 : ArrayStable G 9)
    (ha : a ≠ 9)
    (hbody : ∀ v ∈ box R, ∀ (c : ℕ) (P : Cut d → Prop), c + 2 * d ≤ 2 * d * N → Triple Q base body
      (fun σ => (G σ ∧ CutList a 0 c f0 P σ) ∧ Slot d 9 v σ)
      (fun σ => G σ ∧ CutList a 0 (c + 2 * d) f0 (fun e => P e ∨ A v e) σ) T)
    (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (boxLoop body) (fun σ => G σ ∧ CutList a 0 0 f0 (fun _ => False) σ)
      (fun σ => G σ ∧ CutList a 0 (2 * d * N) f0 (fun e => ∃ i < N, A (boxVec R i) e) σ)
      (50 + N * (150 + d * 400 + T)) := by
  subst hN
  let I := fun i σ => G σ ∧ CutList a 0 (2 * d * i) f0 (fun e => ∃ i' < i, A (boxVec R i') e) σ
  have lp := triple_boxLoop (Q := Q) (base := base) (I := I) (body := body) (R := R) (T := T)
    (fun i σ h => hd σ h.1) (fun i σ h => hR σ h.1) (fun σ h => h188 σ h.1)
    (fun i k hk => (hv k hk).and (varStable_cutList (by omega)))
    (fun i => h9.and (arrayStable_cutList (Ne.symm ha)))
    (fun i hi => (hbody (boxVec R i) (boxVec_mem R i) (2 * d * i)
      (fun e => ∃ i' < i, A (boxVec R i') e)
      (by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hi)).mono
      (fun σ h => ⟨⟨h.1.1.1, h.1.1.2⟩, h.2⟩)
      (fun σ h => ⟨h.1, h.2.mono (by rw [mul_add_one]) fun e => ⟨fun h' => h'.elim
        (fun ⟨i', h1, h2⟩ => ⟨i', by omega, h2⟩) (fun h2 => ⟨i, by omega, h2⟩),
        fun ⟨i', h1, h2⟩ => (Nat.lt_succ_iff_lt_or_eq.1 h1).elim (fun h3 => Or.inl ⟨i', h3, h2⟩)
          (fun h3 => Or.inr (by rw [← h3]; exact h2))⟩⟩) le_rfl)
    hRQ hdQ
  refine lp.mono (fun σ h => ⟨h.1, h.2.mono (Nat.zero_le _) fun e => ⟨fun h' => h'.elim,
    fun ⟨i', h1, _⟩ => absurd h1 (Nat.not_lt_zero _)⟩⟩) (fun _ h => h) le_rfl

end B0180.Ram
