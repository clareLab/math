module

public import B0180.Algorithm.CellScan

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} {G : State → Prop}

def stripStep : Command :=
  .seq (.seq (.assign 134 (recordTerm 0)) (.assign 135 (recordTerm 1)))
    (.cond (.lt (.get 44 (.var 134)) (.var 135)) .skip
      (.seq (.assign 135 (recordTerm 2))
        (.cond (.lt (.var 135) (.get 45 (.var 134))) .skip (.assign 143 1))))

def stripScan : Command := .seq (.assign 143 0) (.loop 133 (.var 142) stripStep)

def StripBelow (lo up : Fin d → ℤ) (rec : ℕ → Fin d × ℤ × ℤ) (m : ℕ) : Prop :=
  ∃ u < m, (rec u).2.1 ≤ lo (rec u).1 ∧ up (rec u).1 ≤ (rec u).2.2

theorem stripBelow_succ {lo up : Fin d → ℤ} {rec : ℕ → Fin d × ℤ × ℤ} {m : ℕ} :
    StripBelow lo up rec (m + 1) ↔
      StripBelow lo up rec m ∨ ((rec m).2.1 ≤ lo (rec m).1 ∧ up (rec m).1 ≤ (rec m).2.2) := by
  constructor
  · rintro ⟨u, hu, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr h
  · rintro (⟨u, hu, h⟩ | h)
    · exact ⟨u, by omega, h⟩
    · exact ⟨m, by omega, h⟩

theorem triple_stripScan (hv : ∀ k, 133 ≤ k ∧ k ≤ 135 ∨ k = 143 → VarStable G k) (hdQ : d < Q)
    {lo up : Fin d → ℤ} (h44 : ∀ σ, G σ → Slot d 44 lo σ) (h45 : ∀ σ, G σ → Slot d 45 up σ)
    {start len : ℕ} {rec : ℕ → Fin d × ℤ × ℤ} {Fr : Finset (Fin d)}
    (hr : RecordInput G start len rec Fr Q) :
    Triple Q base stripScan G
      (fun σ => G σ ∧ IsFlag (σ.arrays 1 143) (StripBelow lo up rec len)) (100 + len * 700) := by
  let I := fun m σ => G σ ∧ IsFlag (σ.arrays 1 143) (StripBelow lo up rec m)
  have init : Triple Q base (.assign 143 0) G (I 0) 8 := by
    refine Triple.assign fun σ h => ⟨hv 143 (Or.inr rfl) σ _ h, ?_⟩
    rw [write_var_self]
    exact isFlag_zero.congr ⟨False.elim, fun ⟨u, hu, _⟩ => absurd hu (Nat.not_lt_zero u)⟩
  have keep : ∀ m σ (k : ℕ) (v : ℤ), k ≠ 143 → 133 ≤ k ∧ k ≤ 135 → I m σ → I m (σ.write 1 k v) :=
    fun m σ k v hk hk' h => ⟨hv k (Or.inl hk') σ v h.1, h.2.of_eq (write_var_ne (Ne.symm hk) _)⟩
  have step : ∀ m < len, Triple Q base stripStep (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 133 m)
      (I (m + 1)) 600 := by
    intro m hm
    let q := (rec m).1
    have addr : 3 * (start + m) + 3 ≤ Q := by have := hr.address; omega
    have rd : ∀ k ≤ 2, ∀ σ, G σ → σ.arrays 1 133 = (m : ℤ) →
        (recordTerm k).val Q base σ = σ.arrays 43 (3 * (start + m) + k) :=
      fun k hk σ h h133 => val_recordTerm (hr.first σ h) h133 hk addr
    let J := fun σ => (I m σ ∧ σ.arrays 1 133 = (m : ℤ)) ∧ σ.arrays 1 134 = q.1
    have a : Triple Q base (.assign 134 (recordTerm 0))
        (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 133 m) J
        ((recordTerm 0).toExpression.length + 7) := by
      refine Triple.assign fun σ h => ?_
      obtain ⟨τ, hτ, rfl⟩ := h
      have h1 := keep m τ 133 (m : ℤ) (by decide) (by omega) hτ
      have e := write_var_self τ 133 m
      rw [rd 0 (by omega) _ h1.1 e, Nat.add_zero, ((hr.rows _ h1.1) m hm).1]
      exact ⟨⟨keep m _ 134 _ (by decide) (by omega) h1, (write_var_ne (by decide) _).trans e⟩,
        write_var_self _ _ _⟩
    let J1 := fun σ => J σ ∧ σ.arrays 1 135 = (rec m).2.1
    have b : Triple Q base (.assign 135 (recordTerm 1)) J J1
        ((recordTerm 1).toExpression.length + 7) := by
      refine Triple.assign fun σ h => ?_
      rw [rd 1 (by omega) _ h.1.1.1 h.1.2, ((hr.rows _ h.1.1.1) m hm).2.1]
      exact ⟨⟨⟨keep m _ 135 _ (by decide) (by omega) h.1.1, (write_var_ne (by decide) _).trans
        h.1.2⟩, (write_var_ne (by decide) _).trans h.2⟩, write_var_self _ _ _⟩
    have get : ∀ {a : ℕ} {w : Fin d → ℤ}, (∀ σ, G σ → Slot d a w σ) →
        ∀ σ, J1 σ → (Term.get a (.var 134)).val Q base σ = w q :=
      fun hs σ h => val_get_slot (hs σ h.1.1.1.1) h.1.2 hdQ
    have c : Triple Q base
        (.cond (.lt (.get 44 (.var 134)) (.var 135)) .skip
          (.seq (.assign 135 (recordTerm 2))
            (.cond (.lt (.var 135) (.get 45 (.var 134))) .skip (.assign 143 1)))) J1 (I (m + 1))
        220 := by
      have hc1 : ∀ σ, J1 σ → (Term.var 135).val Q base σ = (rec m).2.1 := fun σ h => h.2
      refine (Triple.cond_lt (T := 180) (get h44) hc1 (fun h1 => ?_)
        (fun h1 => ?_)).mono (fun _ h => h) (fun _ h => h) (by decide)
      · refine Triple.skip_of fun σ h => ⟨h.1.1.1.1, ?_⟩
        refine (isFlag_keep_or h.1.1.1.2 ?_).congr stripBelow_succ.symm
        exact fun h' => absurd h1 (not_lt.2 h'.1)
      · let J2 := fun σ => J σ ∧ σ.arrays 1 135 = (rec m).2.2
        have e : Triple Q base (.assign 135 (recordTerm 2)) J1 J2
            ((recordTerm 2).toExpression.length + 7) := by
          refine Triple.assign fun σ h => ?_
          rw [rd 2 (by omega) _ h.1.1.1.1 h.1.1.2, ((hr.rows _ h.1.1.1.1) m hm).2.2]
          exact ⟨⟨⟨keep m _ 135 _ (by decide) (by omega) h.1.1.1, (write_var_ne (by decide) _).trans
            h.1.1.2⟩, (write_var_ne (by decide) _).trans h.1.2⟩, write_var_self _ _ _⟩
        have get2 : ∀ σ, J2 σ → (Term.get 45 (.var 134)).val Q base σ = up q :=
          fun σ h => val_get_slot (h45 σ h.1.1.1.1) h.1.2 hdQ
        have f : Triple Q base (.cond (.lt (.var 135) (.get 45 (.var 134))) .skip (.assign 143 1))
            J2 (I (m + 1)) 60 := by
          have hc2 : ∀ σ, J2 σ → (Term.var 135).val Q base σ = (rec m).2.2 := fun σ h => h.2
          refine (Triple.cond_lt (T := 20) hc2 get2 (fun h2 => ?_)
            (fun h2 => ?_)).mono (fun _ h => h) (fun _ h => h) (by decide)
          · refine Triple.skip_of fun σ h => ⟨h.1.1.1.1, ?_⟩
            refine (isFlag_keep_or h.1.1.1.2 ?_).congr stripBelow_succ.symm
            exact fun h' => absurd h2 (not_lt.2 h'.2)
          · refine (Triple.assign fun σ h => ⟨hv 143 (Or.inr rfl) σ _ h.1.1.1.1, ?_⟩).mono
              (fun _ h => h) (fun _ h => h) (by decide)
            rw [write_var_self]
            exact (isFlag_set_or ⟨not_lt.1 h1, not_lt.1 h2⟩).congr stripBelow_succ.symm
        exact (e.seq f).mono (fun _ h => h) (fun _ h => h) (by decide)
    exact ((a.seq b).seq c).mono (fun _ h => h) (fun _ h => h) (by decide)
  have loop := Triple.loop (Q := Q) (base := base) (k := 133) (e := .var 142) (N := len)
    (P := I 0) (I := I) (T := 600) (b := stripStep)
    (fun σ h => by rw [Term.val_var, hr.count σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
