module

public import B0180.Algorithm.OrbitMap
public import B0180.Basic.BoxScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ}

def VarStable (F : State → Prop) (k : ℕ) : Prop := ∀ σ v, F σ → F (σ.write 1 k v)

def ArrayStable (F : State → Prop) (j : ℕ) : Prop := ∀ σ i v, F σ → F (σ.write (j + 2) i v)

def Slot (d a : ℕ) (w : Fin d → ℤ) (σ : State) : Prop := ∀ t : Fin d, σ.arrays (a + 2) t.1 = w t

theorem VarStable.and {F G : State → Prop} {k : ℕ} (hF : VarStable F k) (hG : VarStable G k) :
    VarStable (fun σ => F σ ∧ G σ) k := fun σ v h => ⟨hF σ v h.1, hG σ v h.2⟩

theorem ArrayStable.and {F G : State → Prop} {j : ℕ} (hF : ArrayStable F j)
    (hG : ArrayStable G j) : ArrayStable (fun σ => F σ ∧ G σ) j :=
  fun σ i v h => ⟨hF σ i v h.1, hG σ i v h.2⟩

theorem varStable_slot (a : ℕ) (w : Fin d → ℤ) (k : ℕ) : VarStable (Slot d a w) k :=
  fun σ v h t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h t

theorem arrayStable_slot {a b : ℕ} (hab : b ≠ a) (w : Fin d → ℤ) :
    ArrayStable (Slot d a w) b :=
  fun σ i v h t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h t

theorem varStable_var {k k' : ℕ} (hk : k ≠ k') (v : ℤ) :
    VarStable (fun σ => σ.arrays 1 k' = v) k :=
  fun _ v' h => (write_var_ne hk.symm v').trans h

theorem arrayStable_var (k : ℕ) (v : ℤ) (j : ℕ) :
    ArrayStable (fun σ => σ.arrays 1 k = v) j := fun σ i v' h => by
  show (σ.write (j + 2) i v').arrays 1 k = v
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h

theorem val_emod_nat {σ : State} {a b : Term} {x y : ℕ} (ha : a.val Q base σ = x)
    (hb : b.val Q base σ = y) (hy : 0 < y) : (a % b).val Q base σ = ((x % y : ℕ) : ℤ) := by
  rw [Term.val_mod, ha, hb, Term.divisor_of_ne (by exact_mod_cast hy.ne')]
  exact (Int.natCast_mod x y).symm

theorem val_ediv_nat {σ : State} {a b : Term} {x y : ℕ} (ha : a.val Q base σ = x)
    (hb : b.val Q base σ = y) (hy : 0 < y) : (a / b).val Q base σ = ((x / y : ℕ) : ℤ) := by
  rw [Term.val_div, ha, hb, Term.divisor_of_ne (by exact_mod_cast hy.ne')]
  exact (Int.natCast_div x y).symm

theorem val_sub_int {σ : State} {a b : Term} {x y : ℤ} (ha : a.val Q base σ = x)
    (hb : b.val Q base σ = y) (h : |x - y| ≤ Q) : (a - b).val Q base σ = x - y := by
  rw [Term.val_sub, ha, hb, wrap_of_abs_le h]

theorem val_mul_int {σ : State} {a b : Term} {x y : ℤ} (ha : a.val Q base σ = x)
    (hb : b.val Q base σ = y) (h : |x * y| ≤ Q) : (a * b).val Q base σ = x * y := by
  rw [Term.val_mul, ha, hb, wrap_of_abs_le h]

theorem val_add_int {σ : State} {a b : Term} {x y : ℤ} (ha : a.val Q base σ = x)
    (hb : b.val Q base σ = y) (h : |x + y| ≤ Q) : (a + b).val Q base σ = x + y := by
  rw [Term.val_add, ha, hb, wrap_of_abs_le h]

def radix (R : Term) : Term := 2 * R + 1

theorem val_radix {σ : State} {R : Term} {m : ℕ} (hR : R.val Q base σ = m) (h : 2 * m + 1 ≤ Q) :
    (radix R).val Q base σ = ((2 * m + 1 : ℕ) : ℤ) :=
  Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 2) hR (by omega)) (Term.val_ofNat 1) h

def decodeStep (a : ℕ) (R : Term) : Command :=
  .seq (.put a (.var 70) (.var 71 % radix R - R)) (.assign 71 (.var 71 / radix R))

def decodeCommand (a : ℕ) (R idx : Term) : Command :=
  .seq (.assign 71 idx) (.loop 70 inputDim (decodeStep a R))

def DecodeState (F : State → Prop) (a Rn ix : ℕ) (t : ℕ) (σ : State) : Prop :=
  F σ ∧ σ.arrays 1 71 = ((ix / (2 * Rn + 1) ^ t : ℕ) : ℤ) ∧
    ∀ t' (h : t' < d), t' < t → σ.arrays (a + 2) t' = boxVec Rn ix (⟨t', h⟩ : Fin d)

theorem triple_decodeStep {F : State → Prop} {a : ℕ} {R : Term} {Rn ix t : ℕ}
    (h70 : VarStable F 70) (h71 : VarStable F 71) (ha : ArrayStable F a)
    (hR : ∀ σ, F σ → R.val Q base σ = Rn) (hRQ : 2 * Rn + 1 ≤ Q) (ht : t < d) (hdQ : d < Q) :
    Triple Q base (decodeStep a R)
      (fun σ => ∃ τ, DecodeState (d := d) F a Rn ix t τ ∧ σ = τ.write 1 70 t)
      (DecodeState (d := d) F a Rn ix (t + 1)) (5 * R.toExpression.length + 283) := by
  have hm : 0 < 2 * Rn + 1 := by omega
  refine (Triple.seq (S := fun σ => F σ ∧ σ.arrays 1 71 = ((ix / (2 * Rn + 1) ^ t : ℕ) : ℤ) ∧
      ∀ t' (h : t' < d), t' < t + 1 → σ.arrays (a + 2) t' = boxVec Rn ix (⟨t', h⟩ : Fin d))
    (Triple.put fun σ hσ => ?_) (Triple.assign fun σ hσ => ?_)).mono (fun _ h => h)
    (fun _ h => h) ?_
  · obtain ⟨τ, ⟨hF, h71', hsl⟩, rfl⟩ := hσ
    have hF' := h70 τ (t : ℤ) hF
    have e70 : (τ.write 1 70 t).arrays 1 70 = t := write_var_self _ _ _
    have e71 : (τ.write 1 70 t).arrays 1 71 = ((ix / (2 * Rn + 1) ^ t : ℕ) : ℤ) :=
      (write_var_ne (by decide) _).trans h71'
    have hlt := Nat.mod_lt (ix / (2 * Rn + 1) ^ t) hm
    have hv : (Term.var 71 % radix R - R).val Q base (τ.write 1 70 t) =
        ((ix / (2 * Rn + 1) ^ t % (2 * Rn + 1) : ℕ) : ℤ) - Rn := by
      refine val_sub_int (val_emod_nat (Term.val_var_nat e71) (val_radix (hR _ hF') hRQ) hm)
        (hR _ hF') ?_
      rw [abs_le]
      constructor <;> omega
    rw [hv, Term.val_var, e70, emod_nat (show t < Q by omega)]
    refine ⟨ha _ _ _ hF', ?_, fun t' h' ht' => ?_⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact e71
    · rw [State.write_arrays]
      by_cases htt : t' = t
      · subst htt
        rw [ite_eq_left ⟨rfl, rfl⟩]
        rfl
      · rw [ite_eq_right (fun h => htt h.2), State.write_arrays, ite_eq_right (by omega)]
        exact hsl t' h' (by omega)
  · obtain ⟨hF, h71', hsl⟩ := hσ
    have hv : (Term.var 71 / radix R).val Q base σ =
        ((ix / (2 * Rn + 1) ^ t / (2 * Rn + 1) : ℕ) : ℤ) :=
      val_ediv_nat (Term.val_var_nat h71') (val_radix (hR σ hF) hRQ) hm
    rw [hv]
    refine ⟨h71 σ _ hF, by rw [write_var_self, Nat.div_div_eq_div_mul, ← pow_succ],
      fun t' h' ht' => ?_⟩
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact hsl t' h' ht'
  · simp only [radix, Term.toExpression_sub, Term.toExpression_mod, Term.toExpression_div,
      Term.toExpression_add, Term.toExpression_mul, Term.toExpression_var,
      Term.toExpression_ofNat, Expression.length, length_wrapExpression,
      length_divisorExpression]
    omega

theorem triple_decode {F : State → Prop} {a : ℕ} {R idx : Term} {Rn ix : ℕ}
    (h70 : VarStable F 70) (h71 : VarStable F 71) (ha : ArrayStable F a)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hR : ∀ σ, F σ → R.val Q base σ = Rn)
    (hi : ∀ σ, F σ → idx.val Q base σ = ix) (hRQ : 2 * Rn + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (decodeCommand a R idx) F (fun σ => F σ ∧ Slot d a (boxVec Rn ix) σ)
      (idx.toExpression.length + 50 + d * (330 + 5 * R.toExpression.length)) := by
  have h1 : Triple Q base (.assign 71 idx) F (DecodeState (d := d) F a Rn ix 0)
      (idx.toExpression.length + 7) :=
    Triple.assign fun σ hσ => ⟨h71 σ _ hσ, by rw [write_var_self, hi σ hσ, pow_zero,
      Nat.div_one], fun _ _ h' => absurd h' (Nat.not_lt_zero _)⟩
  have h2 := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (b := decodeStep a R) (T := 5 * R.toExpression.length + 283)
    (P := DecodeState (d := d) F a Rn ix 0) (I := DecodeState (d := d) F a Rn ix)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_decodeStep h70 h71 ha hR hRQ ht hdQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ⟨h.1, fun t => h.2.2 t.1 t.2 t.2⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  nlinarith

def copyCommand (a b : ℕ) : Command := .loop 70 inputDim (.put b (.var 70) (.get a (.var 70)))

theorem triple_copy {F : State → Prop} {a b : ℕ} {w : Fin d → ℤ}
    (h70 : VarStable F 70) (hb : ArrayStable F b)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hw : ∀ σ, F σ → Slot d a w σ) (hdQ : d < Q) :
    Triple Q base (copyCommand a b) F (fun σ => F σ ∧ Slot d b w σ) (50 + d * 100) := by
  refine (Triple.loop (N := d) (T := 50) (I := fun t σ => F σ ∧
      ∀ t' (h : t' < d), t' < t → σ.arrays (b + 2) t' = w (⟨t', h⟩ : Fin d))
    (fun σ h => by rw [hd σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun t ht => ?_).mono
    (fun _ h => h) (fun σ h => ⟨h.1, fun t => h.2 t.1 t.2 t.2⟩) (by
      simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)
  refine (Triple.put fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  obtain ⟨τ, ⟨hF, hsl⟩, rfl⟩ := hσ
  have hF' := h70 τ (t : ℤ) hF
  have e70 : (τ.write 1 70 t).arrays 1 70 = t := write_var_self _ _ _
  have ew : (τ.write 1 70 t).arrays (a + 2) t = w ⟨t, ht⟩ := hw _ hF' ⟨t, ht⟩
  rw [Term.val_get_nat a (Term.val_var_nat e70) (by omega), Term.val_var, e70,
    emod_nat (show t < Q by omega), ew]
  refine ⟨hb _ _ _ hF', fun t' h' ht' => ?_⟩
  rw [State.write_arrays]
  by_cases htt : t' = t
  · subst htt
    rw [ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right (fun h => htt h.2), State.write_arrays, ite_eq_right (by omega)]
    exact hsl t' h' (by omega)

def nrmBelow (w : Fin d → ℤ) (t : ℕ) : ℕ :=
  (univ.filter fun k : Fin d => k.1 < t).sup fun k => (w k).natAbs

theorem nrmBelow_zero (w : Fin d → ℤ) : nrmBelow w 0 = 0 := by
  simp [nrmBelow]

theorem nrmBelow_succ (w : Fin d → ℤ) {t : ℕ} (ht : t < d) :
    nrmBelow w (t + 1) = max (nrmBelow w t) (w ⟨t, ht⟩).natAbs := by
  unfold nrmBelow
  have e : (univ.filter fun k : Fin d => k.1 < t + 1) =
      insert ⟨t, ht⟩ (univ.filter fun k : Fin d => k.1 < t) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [e, sup_insert]
  exact max_comm _ _

theorem nrmBelow_dim (w : Fin d → ℤ) : nrmBelow w d = nrm w := by
  unfold nrmBelow nrm
  congr 1
  ext k
  simp

def normStep (a : ℕ) : Command :=
  .seq (.assign 73 (.get a (.var 70)))
    (.seq (.cond (.lt (.var 73) 0) (.assign 73 (0 - .var 73)) .skip)
      (.cond (.lt (.var 72) (.var 73)) (.assign 72 (.var 73)) .skip))

def normCommand (a : ℕ) : Command := .seq (.assign 72 0) (.loop 70 inputDim (normStep a))


theorem val_var_int {σ : State} {k : ℕ} {v : ℤ} (h : σ.arrays 1 k = v) :
    (Term.var k).val Q base σ = v := h

theorem lt_of_ite_ne {x y : ℤ} (h : (if x < y then (1 : ℤ) else 0) ≠ 0) : x < y := by
  by_contra hc
  exact h (ite_eq_right hc)

theorem not_lt_of_ite_eq {x y : ℤ} (h : (if x < y then (1 : ℤ) else 0) = 0) : ¬ x < y :=
  fun hc => one_ne_zero ((ite_eq_left hc).symm.trans h)

theorem eq_of_ite_ne {x y : ℤ} (h : (if x = y then (1 : ℤ) else 0) ≠ 0) : x = y := by
  by_contra hc
  exact h (ite_eq_right hc)

theorem ne_of_ite_eq {x y : ℤ} (h : (if x = y then (1 : ℤ) else 0) = 0) : x ≠ y :=
  fun hc => one_ne_zero ((ite_eq_left hc).symm.trans h)

theorem triple_normStep {F : State → Prop} {a : ℕ} {w : Fin d → ℤ} {t : ℕ}
    (h70 : VarStable F 70) (h72 : VarStable F 72) (h73 : VarStable F 73)
    (hw : ∀ σ, F σ → Slot d a w σ) (hwQ : ∀ t, |w t| ≤ Q) (ht : t < d) (hdQ : d < Q) :
    Triple Q base (normStep a)
      (fun σ => ∃ τ, (F τ ∧ τ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ = τ.write 1 70 t)
      (fun σ => F σ ∧ σ.arrays 1 72 = (nrmBelow w (t + 1) : ℤ)) 200 := by
  set u := w ⟨t, ht⟩ with hu
  have s1 : Triple Q base (.assign 73 (.get a (.var 70)))
      (fun σ => ∃ τ, (F τ ∧ τ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ = τ.write 1 70 t)
      (fun σ => (F σ ∧ σ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ.arrays 1 73 = u) 30 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ⟨hF, h72'⟩, rfl⟩ := hσ
    have hF' := h70 τ (t : ℤ) hF
    have e70 : (τ.write 1 70 t).arrays 1 70 = t := write_var_self _ _ _
    have ew : (τ.write 1 70 t).arrays (a + 2) t = u := hw _ hF' ⟨t, ht⟩
    rw [Term.val_get_nat a (Term.val_var_nat e70) (by omega), ew]
    exact ⟨⟨h73 _ _ hF', (write_var_ne (by decide) _).trans
      ((write_var_ne (by decide) _).trans h72')⟩, write_var_self _ _ _⟩
  have s2 : Triple Q base (.cond (.lt (.var 73) 0) (.assign 73 (0 - .var 73)) .skip)
      (fun σ => (F σ ∧ σ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ.arrays 1 73 = u)
      (fun σ => (F σ ∧ σ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ.arrays 1 73 = (u.natAbs : ℤ))
      100 := by
    refine (Triple.cond (Triple.assign fun σ hσ => ?_) (Triple.skip.mono (fun σ hσ => ?_)
      (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) (by
        simp [Expression.length])
    · obtain ⟨⟨⟨hF, h72'⟩, h73'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h73', Term.val_ofNat] at hlt
      have hneg : u < 0 := by
        have := lt_of_ite_ne hlt
        omega
      have hv : (0 - Term.var 73).val Q base σ = -u := by
        rw [val_sub_int (x := ((0 : ℕ) : ℤ)) (y := u) (Term.val_ofNat 0) (val_var_int h73')
          (by rw [Nat.cast_zero, zero_sub, abs_neg]; exact hwQ _), Nat.cast_zero, zero_sub]
      rw [hv]
      exact ⟨⟨h73 _ _ hF, (write_var_ne (by decide) _).trans h72'⟩, by
        rw [write_var_self]; omega⟩
    · obtain ⟨⟨⟨hF, h72'⟩, h73'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h73', Term.val_ofNat] at hlt
      have hpos : 0 ≤ u := by
        have := not_lt_of_ite_eq hlt
        omega
      exact ⟨⟨hF, h72'⟩, by rw [h73']; omega⟩
  have s3 : Triple Q base (.cond (.lt (.var 72) (.var 73)) (.assign 72 (.var 73)) .skip)
      (fun σ => (F σ ∧ σ.arrays 1 72 = (nrmBelow w t : ℤ)) ∧ σ.arrays 1 73 = (u.natAbs : ℤ))
      (fun σ => F σ ∧ σ.arrays 1 72 = (nrmBelow w (t + 1) : ℤ)) 50 := by
    rw [nrmBelow_succ w ht, ← hu]
    refine (Triple.cond (Triple.assign fun σ hσ => ?_) (Triple.skip.mono (fun σ hσ => ?_)
      (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) (by
        simp [Expression.length])
    · obtain ⟨⟨⟨hF, h72'⟩, h73'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h72', h73'] at hlt
      have hl : nrmBelow w t < u.natAbs := by
        have := lt_of_ite_ne hlt
        omega
      rw [Term.val_var, h73']
      exact ⟨h72 _ _ hF, by rw [write_var_self, max_eq_right hl.le]⟩
    · obtain ⟨⟨⟨hF, h72'⟩, h73'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h72', h73'] at hlt
      have hl : u.natAbs ≤ nrmBelow w t := by
        have := not_lt_of_ite_eq hlt
        omega
      exact ⟨hF, by rw [h72', max_eq_left hl]⟩
  exact (s1.seq (s2.seq s3)).mono (fun _ h => h) (fun _ h => h) (by omega)

theorem triple_norm {F : State → Prop} {a : ℕ} {w : Fin d → ℤ}
    (h70 : VarStable F 70) (h72 : VarStable F 72) (h73 : VarStable F 73)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hw : ∀ σ, F σ → Slot d a w σ)
    (hwQ : ∀ t, |w t| ≤ Q) (hdQ : d < Q) :
    Triple Q base (normCommand a) F (fun σ => F σ ∧ σ.arrays 1 72 = (nrm w : ℤ))
      (60 + d * 250) := by
  have h1 : Triple Q base (.assign 72 0) F
      (fun σ => F σ ∧ σ.arrays 1 72 = (nrmBelow w 0 : ℤ)) 8 :=
    Triple.assign fun σ hσ => ⟨h72 σ _ hσ, by rw [write_var_self, nrmBelow_zero]; rfl⟩
  have h2 := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (b := normStep a) (T := 200)
    (P := fun σ => F σ ∧ σ.arrays 1 72 = (nrmBelow w 0 : ℤ))
    (I := fun t σ => F σ ∧ σ.arrays 1 72 = (nrmBelow w t : ℤ))
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_normStep h70 h72 h73 hw hwQ ht hdQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ⟨h.1, by rw [h.2, nrmBelow_dim]⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

def EqBelow (u w : Fin d → ℤ) (t : ℕ) : Prop := ∀ j : Fin d, j.1 < t → u j = w j

def LtBelow (u w : Fin d → ℤ) (t : ℕ) : Prop :=
  ∃ i : Fin d, i.1 < t ∧ (∀ j : Fin d, j < i → u j = w j) ∧ u i < w i

theorem toLex_lt_iff_ltBelow (u w : Fin d → ℤ) : toLex u < toLex w ↔ LtBelow u w d := by
  change Pi.Lex (· < ·) (· < ·) u w ↔ _
  constructor
  · rintro ⟨i, hi, hlt⟩
    exact ⟨i, i.2, hi, hlt⟩
  · rintro ⟨i, -, hi, hlt⟩
    exact ⟨i, hi, hlt⟩

theorem ltBelow_succ_of_eq {u w : Fin d → ℤ} {t : ℕ} (ht : t < d) (he : EqBelow u w t) :
    LtBelow u w (t + 1) ↔ u ⟨t, ht⟩ < w ⟨t, ht⟩ := by
  constructor
  · rintro ⟨i, hi, -, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact absurd (he i h) (ne_of_lt hlt)
    · have e : i = ⟨t, ht⟩ := Fin.ext h
      rw [← e]
      exact hlt
  · intro h
    exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, fun j hj => he j hj, h⟩

theorem ltBelow_succ_of_not_eq {u w : Fin d → ℤ} {t : ℕ} (he : ¬ EqBelow u w t) :
    LtBelow u w (t + 1) ↔ LtBelow u w t := by
  constructor
  · rintro ⟨i, hi, hpre, hlt⟩
    refine ⟨i, ?_, hpre, hlt⟩
    by_contra hc
    exact he fun j hj => hpre j (Fin.lt_def.2 (by omega))
  · rintro ⟨i, hi, hpre, hlt⟩
    exact ⟨i, by omega, hpre, hlt⟩

theorem eqBelow_succ {u w : Fin d → ℤ} {t : ℕ} (ht : t < d) :
    EqBelow u w (t + 1) ↔ EqBelow u w t ∧ u ⟨t, ht⟩ = w ⟨t, ht⟩ := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h ⟨t, ht⟩ (Nat.lt_succ_self t)⟩
  · rintro ⟨h, h'⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h j hj
    · have e : j = ⟨t, ht⟩ := Fin.ext hj
      rw [e]
      exact h'

def lexStep (a b : ℕ) : Command :=
  .cond (.var 75)
    (.cond (Term.eq (.get a (.var 70)) (.get b (.var 70))) .skip
      (.seq (.assign 75 0) (.assign 74 (Term.lt (.get a (.var 70)) (.get b (.var 70))))))
    .skip

def lexCommand (a b : ℕ) : Command :=
  .seq (.seq (.assign 74 0) (.assign 75 1)) (.loop 70 inputDim (lexStep a b))

def LexState (F : State → Prop) (u w : Fin d → ℤ) (t : ℕ) (σ : State) : Prop :=
  F σ ∧ IsFlag (σ.arrays 1 74) (LtBelow u w t) ∧ IsFlag (σ.arrays 1 75) (EqBelow u w t)

theorem triple_lexStep {F : State → Prop} {a b : ℕ} {u w : Fin d → ℤ} {t : ℕ}
    (h70 : VarStable F 70) (h74 : VarStable F 74) (h75 : VarStable F 75)
    (hu : ∀ σ, F σ → Slot d a u σ) (hw : ∀ σ, F σ → Slot d b w σ) (ht : t < d) (hdQ : d < Q) :
    Triple Q base (lexStep a b) (fun σ => ∃ τ, LexState F u w t τ ∧ σ = τ.write 1 70 t)
      (LexState F u w (t + 1)) 200 := by
  have hval : ∀ σ, F σ → σ.arrays 1 70 = t →
      (Term.get a (.var 70)).val Q base σ = u ⟨t, ht⟩ ∧
        (Term.get b (.var 70)).val Q base σ = w ⟨t, ht⟩ := by
    intro σ hF h70'
    have e1 : σ.arrays (a + 2) t = u ⟨t, ht⟩ := hu σ hF ⟨t, ht⟩
    have e2 : σ.arrays (b + 2) t = w ⟨t, ht⟩ := hw σ hF ⟨t, ht⟩
    rw [Term.val_get_nat a (Term.val_var_nat h70') (by omega),
      Term.val_get_nat b (Term.val_var_nat h70') (by omega), e1, e2]
    exact ⟨rfl, rfl⟩
  have pre : ∀ σ, (∃ τ, LexState F u w t τ ∧ σ = τ.write 1 70 t) →
      LexState F u w t σ ∧ σ.arrays 1 70 = t := by
    rintro σ ⟨τ, ⟨hF, hl, he⟩, rfl⟩
    exact ⟨⟨h70 _ _ hF, hl.of_eq (write_var_ne (by decide) _),
      he.of_eq (write_var_ne (by decide) _)⟩, write_var_self _ _ _⟩
  have hsame : Triple Q base .skip
      (fun σ => (LexState F u w t σ ∧ σ.arrays 1 70 = t) ∧ EqBelow u w t ∧
        u ⟨t, ht⟩ = w ⟨t, ht⟩)
      (LexState F u w (t + 1)) 0 := by
    refine Triple.skip.mono (fun σ hσ => ?_) (fun _ h => h) le_rfl
    obtain ⟨⟨⟨hF, hl, he⟩, -⟩, heq, hq⟩ := hσ
    refine ⟨hF, hl.congr ?_, he.congr ?_⟩
    · rw [ltBelow_succ_of_eq ht heq]
      constructor
      · rintro ⟨i, hi, -, hlt⟩
        exact absurd (heq i hi) (ne_of_lt hlt)
      · intro h
        rw [hq] at h
        exact absurd h (lt_irrefl _)
    · rw [eqBelow_succ ht]
      exact ⟨fun h => ⟨h, hq⟩, fun h => h.1⟩
  have h1 : Triple Q base (.assign 75 0)
      (fun σ => (LexState F u w t σ ∧ σ.arrays 1 70 = t) ∧ EqBelow u w t ∧
        u ⟨t, ht⟩ ≠ w ⟨t, ht⟩)
      (fun σ => (F σ ∧ σ.arrays 1 70 = t ∧ IsFlag (σ.arrays 1 75) (EqBelow u w (t + 1))) ∧
        EqBelow u w t) 8 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨⟨hF, -, -⟩, h70'⟩, heq, hne⟩ := hσ
    refine ⟨⟨h75 _ _ hF, (write_var_ne (by decide) _).trans h70', ?_⟩, heq⟩
    rw [write_var_self, Term.val_ofNat, Nat.cast_zero]
    exact isFlag_zero.congr ⟨False.elim, fun h => hne ((eqBelow_succ ht).1 h).2⟩
  have h2 : Triple Q base (.assign 74 (Term.lt (.get a (.var 70)) (.get b (.var 70))))
      (fun σ => (F σ ∧ σ.arrays 1 70 = t ∧ IsFlag (σ.arrays 1 75) (EqBelow u w (t + 1))) ∧
        EqBelow u w t)
      (LexState F u w (t + 1)) 50 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨hF, h70', he⟩, heq⟩ := hσ
    obtain ⟨hva, hvb⟩ := hval σ hF h70'
    simp only [Term.val_lt, hva, hvb]
    refine ⟨h74 _ _ hF, ?_, he.of_eq (write_var_ne (by decide) _)⟩
    rw [write_var_self]
    exact (isFlag_ite _).congr (ltBelow_succ_of_eq ht heq).symm
  have hinner : Triple Q base
      (.cond (Term.eq (.get a (.var 70)) (.get b (.var 70))) .skip
        (.seq (.assign 75 0) (.assign 74 (Term.lt (.get a (.var 70)) (.get b (.var 70))))))
      (fun σ => (LexState F u w t σ ∧ σ.arrays 1 70 = t) ∧ (Term.var 75).val Q base σ ≠ 0)
      (LexState F u w (t + 1)) 150 := by
    refine (Triple.cond (hsame.mono (fun σ hσ => ?_) (fun _ h => h) le_rfl)
      ((h1.seq h2).mono (fun σ hσ => ?_) (fun _ h => h) le_rfl)).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    · obtain ⟨⟨hP, hc⟩, hq⟩ := hσ
      have heq : EqBelow u w t := hP.1.2.2.ne_zero_iff.1 hc
      obtain ⟨hva, hvb⟩ := hval σ hP.1.1 hP.2
      simp only [Term.val_eq, hva, hvb] at hq
      exact ⟨hP, heq, eq_of_ite_ne hq⟩
    · obtain ⟨⟨hP, hc⟩, hq⟩ := hσ
      have heq : EqBelow u w t := hP.1.2.2.ne_zero_iff.1 hc
      obtain ⟨hva, hvb⟩ := hval σ hP.1.1 hP.2
      simp only [Term.val_eq, hva, hvb] at hq
      exact ⟨hP, heq, ne_of_ite_eq hq⟩
  have hskip : Triple Q base .skip
      (fun σ => (LexState F u w t σ ∧ σ.arrays 1 70 = t) ∧ (Term.var 75).val Q base σ = 0)
      (LexState F u w (t + 1)) 0 := by
    refine Triple.skip.mono (fun σ hσ => ?_) (fun _ h => h) le_rfl
    obtain ⟨⟨⟨hF, hl, he⟩, -⟩, hz⟩ := hσ
    have hne : ¬ EqBelow u w t := he.eq_zero_iff.1 hz
    exact ⟨hF, hl.congr (ltBelow_succ_of_not_eq hne).symm,
      he.congr ⟨fun h => absurd h hne, fun h => absurd ((eqBelow_succ ht).1 h).1 hne⟩⟩
  exact (Triple.cond hinner hskip).mono pre (fun _ h => h) (by simp [Expression.length])

theorem triple_lex {F : State → Prop} {a b : ℕ} {u w : Fin d → ℤ}
    (h70 : VarStable F 70) (h74 : VarStable F 74) (h75 : VarStable F 75)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hu : ∀ σ, F σ → Slot d a u σ)
    (hw : ∀ σ, F σ → Slot d b w σ) (hdQ : d < Q) :
    Triple Q base (lexCommand a b) F
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 74) (toLex u < toLex w)) (100 + d * 250) := by
  have h1 : Triple Q base (.seq (.assign 74 0) (.assign 75 1)) F (LexState F u w 0) 16 := by
    refine (Triple.seq (S := fun σ => F σ ∧ σ.arrays 1 74 = 0)
      (Triple.assign fun σ hσ => ?_) (Triple.assign fun σ hσ => ?_)).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    · exact ⟨h74 _ _ hσ, by rw [write_var_self]; rfl⟩
    · refine ⟨h75 _ _ hσ.1, ?_, ?_⟩
      · rw [write_var_ne (by decide), hσ.2]
        exact isFlag_zero.congr ⟨False.elim, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
      · rw [write_var_self, Term.val_ofNat, Nat.cast_one]
        exact isFlag_one.congr ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => trivial⟩
  have h2 := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (b := lexStep a b) (T := 200) (P := LexState F u w 0) (I := LexState F u w)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_lexStep h70 h74 h75 hu hw ht hdQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ⟨h.1,
    h.2.1.congr (toLex_lt_iff_ltBelow u w).symm⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

end B0180.Ram
