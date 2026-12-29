module

public import B0180.Algorithm.GreedyLoop
public import B0180.Action.OrbitProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

def orbitMapLetters : Command := .loop 56 (.var 54 * (2 * .var 55 - 1))
  (.assign 51 (letterTerm (.var 53) (.var 55) (.var 51)))

def orbitMapCoordinate : Command :=
  .seq (.assign 53 (inputDim - 1 - .var 52))
    (.seq (.assign 54 (.get 9 (.var 53))) (.seq (.assign 55 (1 - .lt (.var 54) 0)) orbitMapLetters))

def orbitMapCommand : Command := .seq (.assign 51 (.var 50)) (.loop 52 inputDim orbitMapCoordinate)

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

def VectorSlot (w : Fin d → ℤ) (σ : State) : Prop := ∀ t : Fin d, σ.arrays 11 t.1 = w t

def OrbitMapFrame (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (w : Fin d → ℤ) (σ : State) :
    Prop :=
  BaseFrame s σ ∧ VectorSlot w σ ∧ σ.arrays 1 50 = (x.1 : ℤ)

theorem OrbitMapFrame.write_var {x : Fin n} {w : Fin d → ℤ} {k : ℕ} {σ : State}
    (h : OrbitMapFrame s x w σ) (hk : k ≠ 50) (v : ℤ) : OrbitMapFrame s x w (σ.write 1 k v) :=
  ⟨h.1.write_var _ _, fun t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2.1 t,
    (write_var_ne hk.symm v).trans h.2.2⟩

theorem letterBound_value {w : ℤ} {Q : ℕ} (hwQ : |w| ≤ Q) (h4 : 4 ≤ Q) (b : ℤ)
    (hb : b = if 0 ≤ w then 1 else 0) :
    (wrap Q (w * wrap Q (wrap Q ((2 : ℕ) * b) - (1 : ℕ)))).toNat = w.natAbs := by
  have hQ : (4 : ℤ) ≤ Q := by exact_mod_cast h4
  by_cases h0 : 0 ≤ w
  · rw [ite_eq_left h0] at hb
    subst hb
    rw [show ((2 : ℕ) : ℤ) * 1 = 2 by norm_num, wrap_of_abs_le (v := 2) (by norm_num; omega),
      show (2 : ℤ) - (1 : ℕ) = 1 by norm_num, wrap_of_abs_le (v := 1) (by norm_num; omega),
      mul_one, wrap_of_abs_le hwQ]
    omega
  · rw [ite_eq_right h0] at hb
    subst hb
    rw [show ((2 : ℕ) : ℤ) * 0 = 0 by norm_num, wrap_of_abs_le (v := 0) (by simp),
      show (0 : ℤ) - (1 : ℕ) = -1 by norm_num,
      wrap_of_abs_le (v := -1) (by rw [abs_neg, abs_one]; omega),
      mul_neg_one, wrap_of_abs_le (v := -w) (by rw [abs_neg]; exact hwQ)]
    omega

theorem triple_orbitMapLetters (hb : Sizes d n Q base) (h4 : 4 ≤ Q) {x y : Fin n} {w : Fin d → ℤ}
    {k : Fin d} {L : ℕ} (hL : L ≤ Q) (hw : (w k).natAbs ≤ L) :
    Triple Q base orbitMapLetters
      (fun σ => ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 54 = w k ∧ σ.arrays 1 55 = (if 0 ≤ w k then 1 else 0)) ∧
        σ.arrays 1 51 = (y.1 : ℤ))
      (fun σ => ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 54 = w k ∧ σ.arrays 1 55 = (if 0 ≤ w k then 1 else 0)) ∧
        σ.arrays 1 51 = (((s k ^ w k) y).1 : ℤ)) (200 + L * 500) := by
  have hwQ : |w k| ≤ Q := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hw.trans hL
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = if 0 ≤ w k then 1 else 0 := ⟨_, rfl⟩
  have hb2 : b < 2 := by rw [hbdef]; split_ifs <;> omega
  have hb' : ((b : ℕ) : ℤ) = if 0 ≤ w k then 1 else 0 := by rw [hbdef]; split_ifs <;> rfl
  have hdec : decide (b = 1) = decide (0 ≤ w k) := by
    rw [hbdef]
    by_cases h : 0 ≤ w k <;> simp [h]
  refine (Triple.loop (N := (w k).natAbs) (T := 400) (I := fun u σ =>
      ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 54 = w k ∧ σ.arrays 1 55 = (if 0 ≤ w k then 1 else 0)) ∧
        σ.arrays 1 51 = ((((letter s (k, decide (0 ≤ w k)))^[u] y) : Fin n).1 : ℤ))
    (fun σ h => by
      simp only [Term.val_mul, Term.val_sub, Term.val_var, Term.val_ofNat, h.1.2.1, h.1.2.2]
      exact letterBound_value hwQ h4 _ rfl)
    (fun σ h => ⟨h.1, by simpa using h.2⟩) fun u _ => ?_).mono
    (fun _ h => h) (fun σ ⟨h, h51⟩ => ⟨h, by rw [h51, zpow_apply_eq_iterate]⟩) ?_
  · refine (Triple.assign fun σ hpre => ?_).mono (fun _ h => h) (fun _ h => h) (by
        simp only [letterTerm, inputPerm, inputSize, Term.toExpression_add,
          Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_var,
          Term.toExpression_input, Term.toExpression_get, Term.toExpression_ofNat,
          Expression.length, length_wrapExpression, length_systemCell]
        omega)
    obtain ⟨τ, ⟨⟨⟨hF, h53⟩, h54, h55⟩, h51⟩, hσ⟩ := hpre
    subst hσ
    have hF' := hF.write_var (k := 56) (by decide) (u : ℤ)
    have r53 := (write_var_ne (show (53 : ℕ) ≠ 56 by decide) (u : ℤ)).trans h53
    have r55 := ((write_var_ne (show (55 : ℕ) ≠ 56 by decide) (u : ℤ)).trans h55).trans hb'.symm
    have r51 := (write_var_ne (show (51 : ℕ) ≠ 56 by decide) (u : ℤ)).trans h51
    have hv := val_letterTerm hF'.1.1 hF'.1.2 hb (Term.val_var_nat r53) (Term.val_var_nat r55)
      (Term.val_var_nat r51) k.2 hb2 (((letter s (k, decide (0 ≤ w k)))^[u] y)).2
    rw [hv]
    refine ⟨⟨⟨hF'.write_var (by decide) _, (write_var_ne (by decide) _).trans r53⟩,
      (write_var_ne (by decide) _).trans ((write_var_ne (by decide) _).trans h54),
      (write_var_ne (by decide) _).trans ((write_var_ne (by decide) _).trans h55)⟩, ?_⟩
    rw [write_var_self, Function.iterate_succ_apply', hdec]
  · simp only [Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_var,
      Term.toExpression_ofNat, Expression.length, length_wrapExpression]
    nlinarith

theorem sign_value {Q : ℕ} (h4 : 4 ≤ Q) (m : ℤ) :
    wrap Q (((1 : ℕ) : ℤ) - (if m < (((0 : ℕ) : ℤ)) then 1 else 0)) =
      if 0 ≤ m then 1 else 0 := by
  have hQ : (4 : ℤ) ≤ Q := by exact_mod_cast h4
  by_cases h : 0 ≤ m
  · rw [ite_eq_right (by push_cast; omega), ite_eq_left h, Nat.cast_one, sub_zero,
      wrap_of_abs_le (by rw [abs_one]; omega)]
  · rw [ite_eq_left (by push_cast; omega), ite_eq_right h, Nat.cast_one, sub_self,
      wrap_of_abs_le (by simp)]

theorem triple_orbitMapCoordinate (hb : Sizes d n Q base) (h4 : 4 ≤ Q) {x : Fin n}
    {w : Fin d → ℤ} {L : ℕ} (hL : L ≤ Q) (hw : ∀ t, (w t).natAbs ≤ L) {t : ℕ} (ht : t < d) :
    Triple Q base orbitMapCoordinate
      (fun σ => ∃ τ, (OrbitMapFrame s x w τ ∧ τ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ)) ∧
        σ = τ.write 1 52 t)
      (fun σ => OrbitMapFrame s x w σ ∧ σ.arrays 1 51 = ((orbitMapSuffix s x w (t + 1)).1 : ℤ))
      (800 + L * 500) := by
  have hq := hb.q
  obtain ⟨k, hk⟩ : ∃ k : Fin d, k = ⟨d - 1 - t, by omega⟩ := ⟨_, rfl⟩
  have hk1 : k.1 = d - 1 - t := by rw [hk]
  have s1 : Triple Q base (.assign 53 (inputDim - 1 - .var 52))
      (fun σ => ∃ τ, (OrbitMapFrame s x w τ ∧ τ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ)) ∧
        σ = τ.write 1 52 t)
      (fun σ => (OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ)) 100 := by
    refine (Triple.assign fun σ hpre => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputDim, Term.toExpression_sub, Term.toExpression_var, Term.toExpression_input,
        Term.toExpression_ofNat, Expression.length, length_wrapExpression, length_systemCell]
      omega)
    obtain ⟨τ, ⟨hF, h51⟩, hσ⟩ := hpre
    subst hσ
    have hin := hF.1.1.write 1 52 (t : ℤ)
    have h52 : (τ.write 1 52 t).arrays 1 52 = t := write_var_self _ _ _
    have hv : (inputDim - 1 - Term.var 52).val Q base (τ.write 1 52 t) = ((d - 1 - t : ℕ) : ℤ) :=
      Term.val_sub_nat (Term.val_sub_nat (val_inputDim hin hb) (Term.val_ofNat 1) (by omega)
        (by omega)) (Term.val_var_nat h52) (by omega) (by omega)
    rw [hv]
    exact ⟨⟨(hF.write_var (by decide) _).write_var (by decide) _, by
      rw [write_var_self, hk1]⟩, (write_var_ne (by decide) _).trans
        ((write_var_ne (by decide) _).trans h51)⟩
  have s2 : Triple Q base (.assign 54 (.get 9 (.var 53)))
      (fun σ => (OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ))
      (fun σ => ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧ σ.arrays 1 54 = w k) ∧
        σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ)) 50 := by
    refine (Triple.assign fun σ hpre => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [Term.toExpression_var, Term.toExpression_get, Expression.length,
        length_systemCell]
      omega)
    obtain ⟨⟨hF, h53⟩, h51⟩ := hpre
    have hv : (Term.get 9 (.var 53)).val Q base σ = w k := by
      rw [Term.val_get_nat 9 (Term.val_var_nat h53) (by omega)]
      exact hF.2.1 k
    rw [hv]
    exact ⟨⟨⟨hF.write_var (by decide) _, (write_var_ne (by decide) _).trans h53⟩,
      write_var_self _ _ _⟩, (write_var_ne (by decide) _).trans h51⟩
  have s3 : Triple Q base (.assign 55 (1 - .lt (.var 54) 0))
      (fun σ => ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧ σ.arrays 1 54 = w k) ∧
        σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ))
      (fun σ => ((OrbitMapFrame s x w σ ∧ σ.arrays 1 53 = (k.1 : ℤ)) ∧
        σ.arrays 1 54 = w k ∧ σ.arrays 1 55 = (if 0 ≤ w k then 1 else 0)) ∧
        σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ)) 50 := by
    refine (Triple.assign fun σ hpre => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [Term.toExpression_sub, Term.toExpression_lt, Term.toExpression_var,
        Term.toExpression_ofNat, Expression.length, length_wrapExpression]
      omega)
    obtain ⟨⟨⟨hF, h53⟩, h54⟩, h51⟩ := hpre
    have hv : (1 - Term.lt (.var 54) 0).val Q base σ = if 0 ≤ w k then 1 else 0 := by
      simp only [Term.val_sub, Term.val_lt, Term.val_var, Term.val_ofNat, h54]
      exact sign_value h4 (w k)
    rw [hv]
    exact ⟨⟨⟨hF.write_var (by decide) _, (write_var_ne (by decide) _).trans h53⟩,
      (write_var_ne (by decide) _).trans h54, write_var_self _ _ _⟩,
      (write_var_ne (by decide) _).trans h51⟩
  have s4 := triple_orbitMapLetters (s := s) (x := x) (k := k) (y := orbitMapSuffix s x w t) hb
        h4 hL
    (hw k)
  refine (s1.seq (s2.seq (s3.seq s4))).mono (fun _ h => h) (fun σ ⟨⟨⟨hF, _⟩, _⟩, h51⟩ =>
    ⟨hF, ?_⟩) (by omega)
  rw [h51, orbitMapSuffix_succ s x w ht, hk]

theorem triple_orbitMapCommand (hb : Sizes d n Q base) (h4 : 4 ≤ Q) {x : Fin n} {w : Fin d → ℤ}
    {L : ℕ} (hL : L ≤ Q) (hw : ∀ t, (w t).natAbs ≤ L) :
    Triple Q base orbitMapCommand (OrbitMapFrame s x w)
      (fun σ => OrbitMapFrame s x w σ ∧ σ.arrays 1 51 = ((orbitMap s x w).1 : ℤ))
      (100 + d * (900 + L * 500)) := by
  have h1 : Triple Q base (.assign 51 (.var 50)) (OrbitMapFrame s x w)
      (fun σ => OrbitMapFrame s x w σ ∧ σ.arrays 1 51 = ((orbitMapSuffix s x w 0).1 : ℤ)) 14 :=
    (Triple.assign fun σ hF => ⟨hF.write_var (by decide) _, by
      rw [write_var_self, Term.val_var, hF.2.2, orbitMapSuffix_zero]⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
  have h2 := Triple.loop (Q := Q) (base := base) (k := 52) (e := inputDim) (N := d)
    (b := orbitMapCoordinate) (T := 800 + L * 500)
    (P := fun σ => OrbitMapFrame s x w σ ∧ σ.arrays 1 51 = ((orbitMapSuffix s x w 0).1 : ℤ))
    (I := fun t σ => OrbitMapFrame s x w σ ∧ σ.arrays 1 51 = ((orbitMapSuffix s x w t).1 : ℤ))
    (fun σ h => by rw [val_inputDim h.1.1.1 hb, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_orbitMapCoordinate hb h4 hL hw ht
  refine (h1.seq h2).mono (fun _ h => h) (fun σ ⟨hF, h51⟩ => ⟨hF, by
    rw [h51, orbitMapSuffix_dim]⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  nlinarith

end B0180.Ram
