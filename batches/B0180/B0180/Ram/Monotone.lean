module

public import B0180.Ram.Value

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M M' base : ℕ}

namespace Expression

theorem safe_of_eval {σ : State} (e : Expression) {v : ℤ} (h : e.eval A M base σ = some v) :
    e.Safe A M base σ ∧ e.value σ = v := by
  induction e generalizing v with
  | const c =>
    simp only [eval] at h
    split_ifs at h with hc
    exact ⟨hc, Option.some.inj h⟩
  | cell j e ih =>
    simp only [eval] at h
    cases he : e.eval A M base σ with
    | none =>
      rw [he] at h
      exact absurd h (by simp)
    | some i =>
      rw [he] at h
      obtain ⟨hs, hv⟩ := ih he
      subst hv
      dsimp only [Option.bind] at h
      split_ifs at h with hc
      obtain ⟨hj, h0, hM, hab⟩ := hc
      exact ⟨⟨hs, hj, h0, hM, hab⟩, Option.some.inj h⟩
  | memory e ih =>
    simp only [eval] at h
    cases he : e.eval A M base σ with
    | none =>
      rw [he] at h
      exact absurd h (by simp)
    | some i =>
      rw [he] at h
      obtain ⟨hs, hv⟩ := ih he
      subst hv
      dsimp only [Option.bind] at h
      split_ifs at h with hc
      obtain ⟨h0, hb, hab⟩ := hc
      exact ⟨⟨hs, h0, hb, hab⟩, Option.some.inj h⟩
  | op o e₁ e₂ ih₁ ih₂ =>
    simp only [eval] at h
    cases he₁ : e₁.eval A M base σ with
    | none =>
      rw [he₁] at h
      exact absurd h (by simp)
    | some x =>
      cases he₂ : e₂.eval A M base σ with
      | none =>
        rw [he₁, he₂] at h
        exact absurd h (by simp)
      | some y =>
        rw [he₁, he₂] at h
        obtain ⟨hs₁, hv₁⟩ := ih₁ he₁
        obtain ⟨hs₂, hv₂⟩ := ih₂ he₂
        subst hv₁ hv₂
        dsimp only [Option.bind] at h
        cases ho : o.eval (e₁.value σ) (e₂.value σ) with
        | none =>
          rw [ho] at h
          exact absurd h (by simp)
        | some w =>
          rw [ho] at h
          dsimp only at h
          split_ifs at h with hw
          have hval : (op o e₁ e₂).value σ = w := by simp [value, ho]
          exact ⟨⟨hs₁, hs₂, by rw [ho]; rfl, by rw [hval]; exact hw⟩,
            hval.trans (Option.some.inj h)⟩

theorem Safe.mono {σ : State} (e : Expression) (h : e.Safe A M base σ) (hM : M ≤ M') :
    e.Safe A M' base σ := by
  have hM' : (M : ℤ) ≤ M' := by exact_mod_cast hM
  induction e with
  | const c =>
    simp only [Safe] at h ⊢
    exact h.trans hM'
  | cell j e ih =>
    simp only [Safe] at h ⊢
    exact ⟨ih h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hM', h.2.2.2.2.trans hM'⟩
  | memory e ih =>
    simp only [Safe] at h ⊢
    exact ⟨ih h.1, h.2.1, h.2.2.1, h.2.2.2.trans hM'⟩
  | op o e₁ e₂ ih₁ ih₂ =>
    simp only [Safe] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2.1, h.2.2.1, h.2.2.2.trans hM'⟩

theorem eval_mono {σ : State} {e : Expression} {v : ℤ} (h : e.eval A M base σ = some v)
    (hM : M ≤ M') : e.eval A M' base σ = some v := by
  obtain ⟨hs, hv⟩ := safe_of_eval e h
  rw [eval_of_safe e (Safe.mono e hs hM), hv]

end Expression

theorem BigStep.mono {s : Statement} {σ σ' : State} {k : ℕ} (h : BigStep A M base s σ k σ')
    (hM : M ≤ M') : BigStep A M' base s σ k σ' := by
  have hM' : (M : ℤ) ≤ M' := by exact_mod_cast hM
  induction h with
  | skip σ => exact .skip σ
  | write h₁ h₂ d₁ d₂ hj hi hiM =>
    exact .write (Expression.eval_mono h₁ hM) (Expression.eval_mono h₂ hM) d₁ d₂ hj hi
      (hiM.trans hM')
  | writeMemory h₁ h₂ d₁ d₂ hi hb =>
    exact .writeMemory (Expression.eval_mono h₁ hM) (Expression.eval_mono h₂ hM) d₁ d₂ hi hb
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue he hv de _ ih => exact .iteTrue (Expression.eval_mono he hM) hv de ih
  | iteFalse he de _ ih => exact .iteFalse (Expression.eval_mono he hM) de ih
  | loopExit he de => exact .loopExit (Expression.eval_mono he hM) de
  | loopStep he hv de _ _ ih₁ ih₂ => exact .loopStep (Expression.eval_mono he hM) hv de ih₁ ih₂

theorem Spec.mono_bound {s : Statement} {P Q : State → Prop} {T : ℕ}
    (h : Spec A M base s P Q T) (hM : M ≤ M') : Spec A M' base s P Q T := by
  intro σ hσ
  obtain ⟨k, σ', hk, hkT, hq⟩ := h σ hσ
  exact ⟨k, σ', hk.mono hM, hkT, hq⟩

end B0180.Ram
