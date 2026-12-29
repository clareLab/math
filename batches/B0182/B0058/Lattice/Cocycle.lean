module

public import B0058.Lattice.Antidifference

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

theorem eq_sum_unitVector (w : Fin n → ℤ) : w = ∑ i, w i • unitVector i := by
  funext l
  simp [unitVector, Finset.sum_apply]

theorem cocycle_last_eq_zero {r : ℕ} (ε : (Fin n → ℤ) → (Fin (r + 1) → Fin n → ℤ) → A)
    (hadd : ∀ x (h : Fin r → Fin n → ℤ) a b, ε x (Fin.snoc h (a + b)) =
      ε x (Fin.snoc h a) + ε (x + a) (Fin.snoc h b))
    (g : Fin r → Fin n → ℤ) (hg : ∀ x i, ε x (Fin.snoc g (unitVector i)) = 0)
    (x w : Fin n → ℤ) : ε x (Fin.snoc g w) = 0 := by
  set S : Set (Fin n → ℤ) := {u | ∀ y, ε y (Fin.snoc g u) = 0} with hS
  have h0 : (0 : Fin n → ℤ) ∈ S := by
    intro y
    have h := hadd y g 0 0
    simp only [add_zero] at h
    have h' : ε y (Fin.snoc g 0) + 0 = ε y (Fin.snoc g 0) + ε y (Fin.snoc g 0) := by
      rw [add_zero]
      exact h
    exact (add_left_cancel h').symm
  have hadd' : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S := by
    intro a b ha hb y
    rw [hadd, ha y, hb (y + a), add_zero]
  have hneg : ∀ i, -unitVector i ∈ S := by
    intro i y
    have h := hadd y g (-unitVector i) (unitVector i)
    rw [neg_add_cancel, h0 y, hg (y + -unitVector i) i, add_zero] at h
    exact h.symm
  have hzsmul : ∀ (i : Fin n) (z : ℤ), z • unitVector i ∈ S := by
    intro i z
    induction z with
    | zero => simpa using h0
    | succ z ih =>
      rw [add_smul, one_smul]
      exact hadd' _ _ ih (hg · i)
    | pred z ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact hadd' _ _ ih (hneg i)
  have hw : w ∈ S := by
    rw [eq_sum_unitVector w]
    exact Finset.sum_induction _ (· ∈ S) hadd' h0 (fun i _ => hzsmul i (w i))
  exact hw x

theorem cocycle_eq_zero {r : ℕ} (ε : (Fin n → ℤ) → (Fin (r + 1) → Fin n → ℤ) → A)
    (hsym : ∀ x h (σ : Equiv.Perm (Fin (r + 1))), ε x (h ∘ σ) = ε x h)
    (hadd : ∀ x (h : Fin r → Fin n → ℤ) a b, ε x (Fin.snoc h (a + b)) =
      ε x (Fin.snoc h a) + ε (x + a) (Fin.snoc h b))
    (hunit : ∀ x (j : Fin (r + 1) → Fin n), ε x (fun l => unitVector (j l)) = 0)
    (x : Fin n → ℤ) (h : Fin (r + 1) → Fin n → ℤ) : ε x h = 0 := by
  suffices key : ∀ t, t ≤ r + 1 → ∀ x (h : Fin (r + 1) → Fin n → ℤ),
      (∀ l : Fin (r + 1), t ≤ l.val → ∃ i, h l = unitVector i) → ε x h = 0 from
    key (r + 1) le_rfl x h (fun l hl => absurd l.isLt (by omega))
  intro t
  induction t with
  | zero =>
    intro _ x h hh
    choose j hj using fun l => hh l (Nat.zero_le _)
    have : h = fun l => unitVector (j l) := funext hj
    rw [this]
    exact hunit x j
  | succ t ih =>
    intro ht x h hh
    set p : Fin (r + 1) := ⟨t, by omega⟩ with hp
    set τ := Equiv.swap p (Fin.last r) with hτ
    have hh' : h = (h ∘ τ) ∘ τ := by
      funext l
      simp [hτ, Equiv.swap_apply_self]
    rw [hh', hsym]
    rw [← Fin.snoc_init_self (h ∘ τ)]
    refine cocycle_last_eq_zero ε hadd _ (fun y i => ?_) x _
    refine ih (by omega) y _ (fun l hl => ?_)
    revert hl
    refine Fin.lastCases ?_ (fun m => ?_) l
    · intro _
      exact ⟨i, by simp⟩
    · intro hl
      have hlv : t ≤ m.val := by simpa using hl
      rw [Fin.snoc_castSucc]
      simp only [Fin.init, Function.comp_apply]
      by_cases hm : m.castSucc = p
      · rw [hm, hτ, Equiv.swap_apply_left]
        refine hh (Fin.last r) ?_
        have : m.val = t := by
          have := congrArg Fin.val hm
          simpa [hp] using this
        have := m.isLt
        rw [Fin.val_last]
        omega
      · rw [hτ, Equiv.swap_apply_of_ne_of_ne hm (Fin.castSucc_ne_last m)]
        refine hh _ ?_
        have : m.val ≠ t := fun h' => hm (Fin.ext (by simp [hp, h']))
        rw [Fin.val_castSucc]
        omega

end B0058
