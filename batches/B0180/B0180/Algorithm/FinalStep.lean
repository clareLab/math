module

public import B0180.Algorithm.TileStep
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base : ℕ} {G : State → Prop}

def shiftCommand : Command :=
  fillSlot 46 (.get 9 (.var 70) + .eq (.var 70) (.var 139))

def wrapCoord : Command :=
  .cond flagTerm (.put 9 (.var 70) (.get 47 (.var 70)))
    (.seq (.assign 136 (.get 45 (.var 70) - .get 44 (.var 70)))
      (.cond (.eq (.var 136) 0) (.put 9 (.var 70) (.get 47 (.var 70)))
        (.put 9 (.var 70)
          (.get 44 (.var 70) + (.get 47 (.var 70) - .get 44 (.var 70)) % .var 136))))

def finalStep : Command :=
  .seq (.seq shiftCommand (lookupCommand 23 46 47))
    (.seq (.loop 70 inputDim wrapCoord) (.assign 130 0))

def wrapValue (Pv : Finset (Fin d)) (lo up y : Fin d → ℤ) : Fin d → ℤ := fun t =>
  if t ∈ Pv then y t else if up t - lo t = 0 then y t else lo t + (y t - lo t) % (up t - lo t)

theorem wrapValue_eq [NeZero d] (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (lo up y : Fin d → ℤ) :
    wrapValue (Piv Λ i) lo up y = B0180.wrap Λ i lo (fun t => up t - 1) y := by
  funext t
  unfold wrapValue B0180.wrap
  by_cases ht : t ∈ Piv Λ i
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht, show up t - 1 - lo t + 1 = up t - lo t by ring]
    by_cases h0 : up t - lo t = 0
    · rw [ite_eq_left h0, h0, Int.emod_zero]
      ring
    · rw [ite_eq_right h0]

structure FinalInput (G : State → Prop) (i : ℕ) (Pv : Finset (Fin d)) (a : Fin d)
    (lo up : Fin d → ℤ) (off R : ℕ) (f : (Fin d → ℤ) → Fin d → ℤ) (Q base : ℕ) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  level : ∀ σ, G σ → σ.arrays 1 132 = i
  flags : ∀ σ, G σ → PivFlags i Pv σ
  lower : ∀ σ, G σ → Slot d 44 lo σ
  upper : ∀ σ, G σ → Slot d 45 up σ
  coordinate : ∀ σ, G σ → σ.arrays 1 139 = a.1
  offset : ∀ σ, G σ → σ.arrays 1 103 = off
  radius : ∀ σ, G σ → σ.arrays 1 106 = R
  table : ∀ σ, G σ → VectorTable 23 off R f σ
  vars : ∀ k, k = 70 ∨ k = 101 ∨ k = 102 ∨ k = 130 ∨ k = 136 → VarStable G k
  arrays : ∀ b, b = 9 ∨ b = 46 ∨ b = 47 → ArrayStable G b

theorem triple_finalStep {i : ℕ} {Pv : Finset (Fin d)} {a : Fin d} {lo up z : Fin d → ℤ}
    {off R V : ℕ} {f : (Fin d → ℤ) → Fin d → ℤ}
    (hg : FinalInput G i Pv a lo up off R f Q base) (hdQ : d < Q) (hiQ : i * d + d ≤ Q)
    (hz : nrm (z + Pi.single a 1) ≤ R) (hzV : ∀ t, |z t| + 1 ≤ Q)
    (hR : 2 * R + 1 ≤ Q) (hQ : (off + (2 * R + 1) ^ d) * d + d < Q) (hN : (2 * R + 1) ^ d ≤ Q)
    (hb : ∀ t, |lo t| ≤ V ∧ |up t| ≤ V ∧ |f (z + Pi.single a 1) t| ≤ V) (hV : 4 * V ≤ Q) :
    Triple Q base finalStep (fun σ => G σ ∧ Slot d 9 z σ)
      (fun σ => (G σ ∧ Slot d 9 (wrapValue Pv lo up (f (z + Pi.single a 1))) σ) ∧
        σ.arrays 1 130 = 0) (400 + d * 1500) := by
  let w := z + Pi.single a 1
  let y := f w
  have hV' : (4 : ℤ) * V ≤ Q := by exact_mod_cast hV
  let F1 := fun σ => G σ ∧ Slot d 9 z σ
  have s1 : Triple Q base shiftCommand F1 (fun σ => F1 σ ∧ Slot d 46 w σ)
      (50 + d * (70 + (Term.get 9 (.var 70) + .eq (.var 70) (.var 139)).toExpression.length)) := by
    refine triple_fillSlot (fun σ v h => ⟨hg.vars 70 (Or.inl rfl) σ v h.1,
      varStable_slot _ _ _ σ v h.2⟩) (fun σ i v h => ⟨hg.arrays 46 (Or.inr (Or.inl rfl)) σ i v h.1,
      arrayStable_slot (by decide) _ σ i v h.2⟩) (fun σ h => hg.dim σ h.1) (fun σ h t ht => ?_) hdQ
    have e1 := val_get_slot (Q := Q) (base := base) (k := 70) (q := t) h.2 ht hdQ
    have e2 : (Term.eq (.var 70) (.var 139)).val Q base σ = if t = a then 1 else 0 := by
      rw [Term.val_eq, Term.val_var, Term.val_var, ht, hg.coordinate σ h.1]
      by_cases hta : t = a
      · rw [ite_eq_left hta, ite_eq_left (show (t.1 : ℤ) = a.1 by rw [hta])]
      · rw [ite_eq_right hta,
          ite_eq_right (show ¬ (t.1 : ℤ) = a.1 from fun h' => hta (Fin.ext (by exact_mod_cast h')))]
    have hw : w t = z t + if t = a then 1 else 0 := by
      simp only [w, Pi.add_apply, Pi.single_apply]
    rw [hw]
    refine val_add_int e1 e2 ?_
    have := hzV t
    have h01 : |(if t = a then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> simp
    exact (abs_add_le _ _).trans (by linarith)
  let F2 := fun σ => F1 σ ∧ Slot d 46 w σ
  have s2 := triple_lookup (F := F2) (a := 23) (b := 46) (c := 47) (w := w) (f := f)
    (offset := off) (R := R) (Q := Q) (base := base)
    (fun σ v h => ⟨⟨hg.vars 70 (Or.inl rfl) σ v h.1.1, varStable_slot _ _ _ σ v h.1.2⟩,
      varStable_slot _ _ _ σ v h.2⟩)
    (fun σ v h => ⟨⟨hg.vars 101 (Or.inr (Or.inl rfl)) σ v h.1.1, varStable_slot _ _ _ σ v h.1.2⟩,
      varStable_slot _ _ _ σ v h.2⟩)
    (fun σ v h => ⟨⟨hg.vars 102 (Or.inr (Or.inr (Or.inl rfl))) σ v h.1.1,
      varStable_slot _ _ _ σ v h.1.2⟩, varStable_slot _ _ _ σ v h.2⟩)
    (fun σ i v h => ⟨⟨hg.arrays 47 (Or.inr (Or.inr rfl)) σ i v h.1.1,
      arrayStable_slot (by decide) _ σ i v h.1.2⟩, arrayStable_slot (by decide) _ σ i v h.2⟩)
    (fun σ h => hg.dim σ h.1.1) (fun σ h => hg.offset σ h.1.1) (fun σ h => hg.radius σ h.1.1)
    (fun σ h => hg.table σ h.1.1) (fun σ h => h.2) hz hdQ hR hQ hN
  let I := fun m σ => (G σ ∧ Slot d 47 y σ) ∧ ∀ t : Fin d, t.1 < m →
    σ.arrays 11 t.1 = wrapValue Pv lo up y t
  have stI : ∀ m k, (k = 70 ∨ k = 136) → VarStable (I m) k := by
    intro m k hk σ v h
    refine ⟨⟨hg.vars k (by omega) σ v h.1.1, varStable_slot _ _ _ σ v h.1.2⟩, fun t ht => ?_⟩
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2 t ht
  have step : ∀ m < d, Triple Q base wrapCoord (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 70 m)
      (I (m + 1)) 450 := by
    intro m hm
    let t : Fin d := ⟨m, hm⟩
    obtain ⟨hl, hu, hy⟩ := hb t
    obtain ⟨l1, l2⟩ := abs_le.1 hl
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    let J := fun σ => I m σ ∧ σ.arrays 1 70 = (m : ℤ)
    have rd : ∀ {b : ℕ} {v : Fin d → ℤ}, (∀ σ, J σ → Slot d b v σ) → ∀ σ, J σ →
        (Term.get b (.var 70)).val Q base σ = v t :=
      fun hs σ h => val_get_slot (hs σ h) h.2 hdQ
    have g44 : ∀ σ, J σ → Slot d 44 lo σ := fun σ h => hg.lower σ h.1.1.1
    have g45 : ∀ σ, J σ → Slot d 45 up σ := fun σ h => hg.upper σ h.1.1.1
    have g47 : ∀ σ, J σ → Slot d 47 y σ := fun σ h => h.1.1.2
    have idx : ∀ σ, J σ → ((Term.var 70).val Q base σ % Q).toNat = m := by
      intro σ h
      rw [Term.val_var, h.2]
      exact emod_nat (hm.trans hdQ)
    have fin : ∀ σ (v : ℤ), J σ → v = wrapValue Pv lo up y t →
        I (m + 1) (σ.write (9 + 2) m v) := by
      intro σ v h hv
      refine ⟨⟨hg.arrays 9 (Or.inl rfl) σ _ _ h.1.1.1, arrayStable_slot (by decide) _ σ _ _
        h.1.1.2⟩, fun t' ht' => ?_⟩
      rw [State.write_arrays]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | h'
      · rw [ite_eq_right (by omega)]
        exact h.1.2 t' h'
      · have et : t' = t := Fin.ext h'
        subst et
        rw [ite_eq_left ⟨rfl, rfl⟩, hv]
    have hflag : ∀ σ, J σ → flagTerm.val Q base σ = if t ∈ Pv then 1 else 0 := by
      intro σ h
      have e1 := Term.val_mul_nat (Term.val_var_nat (hg.level σ h.1.1.1)) (hg.dim σ h.1.1.1)
        (show i * d ≤ Q by omega)
      have e2 := Term.val_add_nat e1 (Term.val_var_nat (x := m) h.2) (show i * d + m ≤ Q by omega)
      exact (Term.val_get_nat 48 e2 (by omega)).trans (hg.flags σ h.1.1.1 t)
    have main : Triple Q base wrapCoord J (I (m + 1)) 450 := by
      refine (Triple.cond_prop (T := 330) hflag (fun hc => ?_) (fun hc => ?_)).mono
        (fun _ h => h) (fun _ h => h) (by decide)
      · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
        rw [idx σ h, rd g47 σ h]
        exact fin σ _ h (by unfold wrapValue; rw [ite_eq_left hc])
      · let J1 := fun σ => J σ ∧ σ.arrays 1 136 = up t - lo t
        have a : Triple Q base (.assign 136 (.get 45 (.var 70) - .get 44 (.var 70))) J J1 80 := by
          refine (Triple.assign fun σ h => ⟨⟨stI m 136 (by omega) σ _ h.1,
            (write_var_ne (by decide) _).trans h.2⟩, ?_⟩).mono (fun _ h => h) (fun _ h => h)
            (by decide)
          rw [write_var_self, val_sub_int (rd g45 σ h) (rd g44 σ h)
            (abs_le.2 ⟨by linarith, by linarith⟩)]
        have he : ∀ σ, J1 σ → (Term.eq (.var 136) 0).val Q base σ =
            if up t - lo t = 0 then 1 else 0 := by
          intro σ h
          rw [Term.val_eq, Term.val_var, h.2, Term.val_ofNat, Nat.cast_zero]
        have b : Triple Q base (.cond (.eq (.var 136) 0) (.put 9 (.var 70) (.get 47 (.var 70)))
            (.put 9 (.var 70) (.get 44 (.var 70) + (.get 47 (.var 70) - .get 44 (.var 70)) %
              .var 136))) J1 (I (m + 1)) 230 := by
          refine (Triple.cond_prop (T := 200) he (fun h0 => ?_) (fun h0 => ?_)).mono
            (fun _ h => h) (fun _ h => h) (by decide)
          · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
            rw [idx σ h.1, rd g47 σ h.1]
            exact fin σ _ h.1 (by unfold wrapValue; rw [ite_eq_right hc, ite_eq_left h0])
          · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
            rw [idx σ h.1]
            have e1 := val_sub_int (rd g47 σ h.1) (rd g44 σ h.1)
              (abs_le.2 ⟨by linarith, by linarith⟩)
            have e2 : ((Term.get 47 (.var 70) - .get 44 (.var 70)) % .var 136).val Q base σ =
                (y t - lo t) % (up t - lo t) := by
              rw [Term.val_mod, e1, Term.val_var, h.2, Term.divisor_of_ne h0]
            have r1 := Int.emod_nonneg (y t - lo t) h0
            have r2 := Int.emod_lt_abs (y t - lo t) h0
            have r3 : |up t - lo t| ≤ 2 * V := abs_le.2 ⟨by linarith, by linarith⟩
            rw [val_add_int (rd g44 σ h.1) e2 (abs_le.2 ⟨by linarith, by linarith⟩)]
            exact fin σ _ h.1 (by unfold wrapValue; rw [ite_eq_right hc, ite_eq_right h0])
        exact (a.seq b).mono (fun _ h => h) (fun _ h => h) (by decide)
    refine main.mono (fun σ h => ?_) (fun _ h => h) (by decide)
    obtain ⟨τ, hτ, rfl⟩ := h
    exact ⟨stI m 70 (by omega) τ _ hτ, write_var_self _ _ _⟩
  have loop := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (P := fun σ => F2 σ ∧ Slot d 47 y σ) (I := I) (T := 450) (b := wrapCoord)
    (fun σ h => by rw [hg.dim σ h.1.1.1, Int.toNat_natCast])
    (fun σ h => ⟨⟨h.1.1.1, h.2⟩, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) step
  have last : Triple Q base (.assign 130 0) (I d)
      (fun σ => (G σ ∧ Slot d 9 (wrapValue Pv lo up y) σ) ∧ σ.arrays 1 130 = 0) 8 := by
    refine Triple.assign fun σ h => ⟨⟨hg.vars 130 (by omega) σ _ h.1.1, fun t => ?_⟩, ?_⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.2 t t.2
    · rw [write_var_self]
      rfl
  refine ((s1.seq s2).seq (loop.seq last)).mono (fun _ h => h) (fun _ h => h) ?_
  have hl : (Term.get 9 (.var 70) + .eq (.var 70) (.var 139)).toExpression.length = 61 := by
    decide
  rw [hl]
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

end B0180.Ram
