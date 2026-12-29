module

public import B0180.Algorithm.PivotFlags

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {G : State → Prop}

def boxRowStep (a : ℕ) : Command :=
  .cond (.get 48 (.var 191 * inputDim + .var 190)) .skip
    (.seq (appendCut a 58 (.var 190) (0 - .var 192)) (appendCut a 58 (.var 190) (.var 192 + 1)))

def boxRows (a : ℕ) : Command := .loop 190 inputDim (boxRowStep a)

structure RowInput (Λ : AddSubgroup (Fin d → ℤ)) (a b R : ℕ) (w : Fin d → ℤ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  center : ∀ σ, G σ → Slot d 58 w σ
  level : ∀ σ, G σ → σ.arrays 1 191 = b
  radius : ∀ σ, G σ → σ.arrays 1 192 = R
  flags : ∀ σ, G σ → PivFlags b (Piv Λ b) σ
  vars : ∀ k, k = 70 ∨ k = 150 ∨ k = 190 → VarStable G k
  cuts : ArrayStable G a

def boxRowsCost (d : ℕ) := 100 + d * (1400 + d * 400)

def BoxPart (Λ : AddSubgroup (Fin d → ℤ)) (b R : ℕ) (w : Fin d → ℤ) (t : ℕ) (e : Cut d) : Prop :=
  e.1 = w ∧ e.2.1.1 < t ∧ e.2.1 ∉ Piv Λ b ∧ (e.2.2 = -(R : ℤ) ∨ e.2.2 = (R : ℤ) + 1)

theorem boxPart_dim {b R : ℕ} {w : Fin d → ℤ} (e : Cut d) :
    BoxPart Λ b R w d e ↔ e ∈ boxA Λ b R w := by
  rw [mem_boxA_iff]
  exact ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, e.2.1.2, h.2.1, h.2.2⟩⟩

theorem triple_boxRows {a b R s c : ℕ} {w : Fin d → ℤ} {f0 : ℕ → Cut d} {P : Cut d → Prop}
    (hf : RowInput Λ a b R w Q base G) (hdQ : d < Q) (hbQ : (b + 1) * d < Q) (hR : R + 1 ≤ Q)
    (hcap : (s + c + 2 * d + 1) * (d + 2) ≤ Q) :
    Triple Q base (boxRows a) (fun σ => G σ ∧ CutList a s c f0 P σ)
      (fun σ => G σ ∧ CutList a s (c + 2 * d) f0 (fun e => P e ∨ e ∈ boxA Λ b R w) σ)
      (boxRowsCost d) := by
  let I := fun t σ => G σ ∧ CutList a s (c + 2 * t) f0 (fun e => P e ∨ BoxPart Λ b R w t e) σ
  have step : ∀ t < d, Triple Q base (boxRowStep a) (fun σ => I t σ ∧ σ.arrays 1 190 = t)
      (I (t + 1)) (1300 + d * 400) := by
    intro t ht
    let q : Fin d := ⟨t, ht⟩
    have hidx : b * d + t < Q := by
      have := add_one_mul b d
      omega
    have hv : ∀ σ, (fun σ => I t σ ∧ σ.arrays 1 190 = t) σ →
        (Term.get 48 (.var 191 * inputDim + .var 190)).val Q base σ =
          if q ∈ Piv Λ b then 1 else 0 := by
      intro σ h
      rw [Term.val_get_nat 48 (Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat
        (hf.level σ h.1.1)) (hf.dim σ h.1.1) (by omega)) (Term.val_var_nat h.2) hidx.le) hidx]
      exact hf.flags σ h.1.1 q
    refine (Triple.cond_prop (T := 1100 + d * 400) hv (fun hq => ?_) (fun hq => ?_)).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length, inputDim]; omega)
    · refine Triple.skip_of fun σ h => ⟨h.1.1, h.1.2.mono (by omega) fun e => ?_⟩
      refine or_congr_right ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, by omega, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
      · exact h2
      · exact absurd hq (by rw [← show e.2.1 = q from Fin.ext h2]; exact h3)
    · let G' := fun σ => G σ ∧ σ.arrays 1 190 = t
      have g70 : VarStable G' 70 := (hf.vars 70 (by omega)).and (varStable_var (by decide) _)
      have g150 : VarStable G' 150 := (hf.vars 150 (by omega)).and (varStable_var (by decide) _)
      have ga : ArrayStable G' a := hf.cuts.and (arrayStable_var _ _ _)
      have ap1 := triple_appendList (Q := Q) (base := base) (G := G') (a := a) (b := 58)
        (s := s) (c := c + 2 * t) (f0 := f0) (P := fun e => P e ∨ BoxPart Λ b R w t e)
        (w := w) (qv := q) (cv := -(R : ℤ)) (q := .var 190) (thr := 0 - .var 192) g70 g150 ga
        (fun σ h => hf.dim σ h.1) (fun σ h => hf.center σ h.1) (fun σ h => h.2)
        (fun σ h => by
          rw [val_sub_int (x := ((0 : ℕ) : ℤ)) (y := (R : ℤ)) (Term.val_ofNat 0)
            (val_var_int (hf.radius σ h.1))
            (by rw [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]; omega)]
          simp) hdQ
        (le_trans (Nat.mul_le_mul_right _ (by omega)) hcap)
      have ap2 := triple_appendList (Q := Q) (base := base) (G := G') (a := a) (b := 58)
        (s := s) (c := c + 2 * t + 1) (f0 := f0)
        (P := fun e => (P e ∨ BoxPart Λ b R w t e) ∨ e = (w, q, -(R : ℤ)))
        (w := w) (qv := q) (cv := (R : ℤ) + 1) (q := .var 190) (thr := .var 192 + 1) g70 g150 ga
        (fun σ h => hf.dim σ h.1) (fun σ h => hf.center σ h.1) (fun σ h => h.2)
        (fun σ h => by
          rw [Term.val_add_nat (Term.val_var_nat (hf.radius σ h.1)) (Term.val_ofNat 1) hR]
          simp) hdQ
        (le_trans (Nat.mul_le_mul_right _ (by omega)) hcap)
      refine ((ap1.seq ap2).mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
        (fun σ h => ⟨h.1.1, h.2.mono (by omega) fun e => ?_⟩) ?_)
      · constructor
        · rintro (((h | h) | h) | h)
          · exact Or.inl h
          · exact Or.inr ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩
          · subst h
            exact Or.inr ⟨rfl, Nat.lt_succ_self t, hq, Or.inl rfl⟩
          · subst h
            exact Or.inr ⟨rfl, Nat.lt_succ_self t, hq, Or.inr rfl⟩
        · rintro (h | ⟨h1, h2, h3, h4⟩)
          · exact Or.inl (Or.inl (Or.inl h))
          · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
            · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, h3, h4⟩))
            · obtain ⟨v, qq, th⟩ := e
              have hqq : qq = q := Fin.ext h2
              simp only at h1 h4
              rcases h4 with h4 | h4
              · exact Or.inl (Or.inr (by rw [h1, hqq, h4]))
              · exact Or.inr (by rw [h1, hqq, h4])
      · simp only [Term.toExpression_sub, Term.toExpression_add, Term.toExpression_var,
          Term.toExpression_ofNat, Expression.length, length_wrapExpression]
        omega
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 190) (e := inputDim) (N := d)
    (b := boxRowStep a) (T := 1300 + d * 400) (P := fun σ => G σ ∧ CutList a s c f0 P σ) (I := I)
    (fun σ h => by rw [hf.dim σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h.1, h.2.mono (by omega) fun e => ⟨fun h' => Or.inl h', fun h' => h'.elim id
      fun h'' => absurd h''.2.1 (Nat.not_lt_zero _)⟩⟩)
    (fun t _ => (hf.vars 190 (by omega)).and (varStable_cutList (by decide))) step
  refine lp.mono (fun _ h => h) (fun σ h => ⟨h.1, h.2.mono le_rfl fun e =>
    or_congr_right (boxPart_dim e)⟩) ?_
  simp only [boxRowsCost, inputDim, Term.toExpression_input, Term.toExpression_ofNat,
    Expression.length, length_systemCell]
  nlinarith

end B0180.Ram
