module

public import B0170.ThreeParty.Entropy

@[expose] public section

namespace B0170

open B0047

def f4Code (y : Fin 4 → Fin 2 × Fin 2) : Prop :=
  y 2 = y 0 + y 1 ∧ y 3 = ((y 0).1 + (y 1).2, (y 0).2 + (y 1).1 + (y 1).2)

instance decF4Code : DecidablePred f4Code := fun y =>
  inferInstanceAs (Decidable (y 2 = y 0 + y 1 ∧
    y 3 = ((y 0).1 + (y 1).2, (y 0).2 + (y 1).1 + (y 1).2)))

def symbols {n : ℕ} (y : Fin n × Fin 2 → Fin 2) : Fin n → Fin 2 × Fin 2 :=
  fun s => (y (s, 0), y (s, 1))

def pairCode {n : ℕ} (y : Fin n × Fin 2 → Fin 2) : Prop :=
  ∀ b, ghzCode fun s => y (s, b)

instance decPairCode {n : ℕ} : DecidablePred (@pairCode n) := fun y =>
  inferInstanceAs (Decidable (∀ b, ghzCode fun s => y (s, b)))

theorem pairCode_zero {n : ℕ} : pairCode (0 : Fin n × Fin 2 → Fin 2) := fun _ => ghzCode_zero

theorem pairCode_sub {n : ℕ} {y z : Fin n × Fin 2 → Fin 2} (hy : pairCode y)
    (hz : pairCode z) : pairCode (y - z) := fun b => ghzCode_sub (hy b) (hz b)

theorem f4Code_zero : f4Code (symbols (0 : Fin 4 × Fin 2 → Fin 2)) := by
  decide

theorem fin_two_sub : ∀ a b : Fin 2, a - b = a + b := by
  decide

theorem f4Code_sub {y z : Fin 4 × Fin 2 → Fin 2} (hy : f4Code (symbols y))
    (hz : f4Code (symbols z)) : f4Code (symbols (y - z)) := by
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  simp only [symbols, Prod.mk_add_mk, Prod.mk.injEq] at hy1 hy2 hz1 hz2
  simp only [f4Code, symbols, Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hy1.1, hz1.1]
    simp only [fin_two_sub]
    ac_rfl
  · rw [hy1.2, hz1.2]
    simp only [fin_two_sub]
    ac_rfl
  · rw [hy2.1, hz2.1]
    simp only [fin_two_sub]
    ac_rfl
  · rw [hy2.2, hz2.2]
    simp only [fin_two_sub]
    ac_rfl

theorem pairCode4_vanish : ∀ K : Finset (Fin 4),
    (Finset.univ.filter fun y : Fin 4 × Fin 2 → Fin 2 =>
      pairCode y ∧ ∀ r, r.1 ∈ K → y r = 0).card = 2 ^ (2 * expoG K) := by
  decide +kernel

theorem pairCode2_vanish : ∀ K : Finset (Fin 2),
    (Finset.univ.filter fun y : Fin 2 × Fin 2 → Fin 2 =>
      pairCode y ∧ ∀ r, r.1 ∈ K → y r = 0).card = 2 ^ (2 * expoG K) := by
  decide +kernel

theorem f4Code_vanish : ∀ K : Finset (Fin 4),
    (Finset.univ.filter fun y : Fin 4 × Fin 2 → Fin 2 =>
      f4Code (symbols y) ∧ ∀ r, r.1 ∈ K → y r = 0).card = 2 ^ (2 * (2 - min K.card 2)) := by
  decide +kernel

def code152 (j : Fin 19) (y : Fin 4 × Fin 2 → Fin 2) : Prop :=
  (j = 0 → pairCode y) ∧ (j ≠ 0 → f4Code (symbols y))

instance decCode152 (j : Fin 19) : DecidablePred (code152 j) := fun y =>
  inferInstanceAs (Decidable ((j = 0 → pairCode y) ∧ (j ≠ 0 → f4Code (symbols y))))

def P152 (x : Reg152 → Fin 2) : Prop := ∀ j, code152 j fun r => x (j, r)

instance decP152 : DecidablePred P152 := fun x =>
  @Fintype.decidableForallFintype (Fin 19) (fun j => code152 j fun r => x (j, r))
    (fun j => decCode152 j _) _

theorem P152_zero : P152 0 := fun _ => ⟨fun _ => pairCode_zero, fun _ => f4Code_zero⟩

theorem P152_sub (x y : Reg152 → Fin 2) (hx : P152 x) (hy : P152 y) : P152 (x - y) :=
  fun j => ⟨fun h => pairCode_sub ((hx j).1 h) ((hy j).1 h),
    fun h => f4Code_sub ((hx j).2 h) ((hy j).2 h)⟩

theorem code152_vanish (j : Fin 19) (K : Finset (Fin 4)) :
    (Finset.univ.filter fun y => code152 j y ∧ ∀ r, r.1 ∈ K → y r = 0).card =
      2 ^ (2 * expo5 j K) := by
  by_cases hj : j = 0
  · subst hj
    rw [show expo5 0 K = expoG K from rfl, ← pairCode4_vanish K]
    exact card_filter_iff fun y => by simp [code152]
  · rw [show expo5 j K = 2 - min K.card 2 by simp [expo5, hj], ← f4Code_vanish K]
    exact card_filter_iff fun y => by simp [code152, hj]

theorem count152 (Z : Fin 19 × Fin 4 → Prop) [DecidablePred Z] (p : (Reg152 → Fin 2) → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ P152 x ∧ ∀ i : Reg152, Z (i.1, i.2.1) → x i = 0) :
    (Finset.univ.filter p).card =
      2 ^ ∑ j, 2 * expo5 j (Finset.univ.filter fun s => Z (j, s)) := by
  rw [← Finset.prod_pow_eq_pow_sum,
    card_vanish_curry_prod code152 (fun i : Reg152 => Z (i.1, i.2.1)) p hp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← code152_vanish]
  exact card_filter_iff fun y => by simp

noncomputable def α152 : ℝ := (Real.sqrt 2)⁻¹ ^ 2 * (1 / 4) ^ 18

theorem α152_sq : α152 ^ 2 * (2 : ℝ) ^ 74 = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [α152, h2]
  norm_num

theorem f4MdsAmp_eq (y : Fin 4 × Fin 2 → Fin 2) :
    f4MdsAmp (fun s => (y (s, 0), y (s, 1))) = if f4Code (symbols y) then 1 / 4 else 0 := by
  rfl

theorem prod_pair_ghzAmp {n : ℕ} (y : Fin n × Fin 2 → Fin 2) :
    ∏ b : Fin 2, ghzAmp (fun s => y (s, b)) =
      if pairCode y then ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 else 0 := by
  rw [prod_ghzAmp, Fintype.card_fin]
  by_cases h1 : ∀ b : Fin 2, ghzCode fun s => y (s, b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true (show pairCode y from h1))]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ pairCode y from h1))]

theorem state152_eq : state152 = codeState P152 α152 := by
  funext x
  have hfac : ∀ j : Fin 19,
      (if j = 0 then ∏ b : Fin 2, ghzAmp (fun s => x (0, s, b))
        else f4MdsAmp fun s => (x (j, s, 0), x (j, s, 1))) =
        if code152 j (fun r => x (j, r)) then
          (if j = 0 then ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 else 1 / 4) else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [prod_pair_ghzAmp (fun r => x (0, r))]
      by_cases hg : pairCode fun r => x (0, r)
      · have hc : code152 0 fun r => x (0, r) := ⟨fun _ => hg, fun h => absurd rfl h⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      · have hc : ¬ code152 0 fun r => x (0, r) := fun h => hg (h.1 rfl)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), f4MdsAmp_eq (fun r => x (j, r))]
      by_cases hm : f4Code (symbols fun r => x (j, r))
      · have hc : code152 j fun r => x (j, r) := ⟨fun h => absurd h hj, fun _ => hm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hc),
          ite_eq_right_of_eq_false _ _ (eq_false hj)]
      · have hc : ¬ code152 j fun r => x (j, r) := fun h => hm (h.2 hj)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  have hprod : ∏ j : Fin 19, (if j = 0 then ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 else 1 / 4) =
      (α152 : ℂ) := by
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero, α152]
    norm_cast
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
  unfold state152 codeState
  rw [Finset.prod_congr rfl fun j _ => hfac j, Fintype.prod_ite_zero, hprod]
  by_cases h : P152 x
  · have h' : ∀ j : Fin 19, code152 j fun r => x (j, r) := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ ∀ j : Fin 19, code152 j fun r => x (j, r) := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem N152_card : (Finset.univ.filter P152).card = 2 ^ 74 := by
  have h := count152 (fun _ => False) P152 fun x => by simp
  have e : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  simp only [e] at h
  rw [h]
  decide +kernel

theorem sum_norm_sq_codeState {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ}
    (P : (κ → Fin q) → Prop) [DecidablePred P] (α : ℝ) :
    ∑ x, ‖codeState P α x‖ ^ 2 = α ^ 2 * (Finset.univ.filter P).card := by
  have h : ∀ x, ‖codeState P α x‖ ^ 2 = if P x then α ^ 2 else 0 := by
    intro x
    unfold codeState
    by_cases hx : P x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx),
        norm_zero, sq, mul_zero]
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sum_norm_sq_state152 : ∑ x, ‖state152 x‖ ^ 2 = 1 := by
  rw [state152_eq, sum_norm_sq_codeState, N152_card, Nat.cast_pow, Nat.cast_ofNat]
  exact α152_sq

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem bulkBase4_state152 (U : Finset Site5) :
    bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152 U = h5Nat U := by
  have hα : α152 ^ 2 * ((Finset.univ.filter P152).card : ℝ) = 1 := by
    rw [N152_card, Nat.cast_pow, Nat.cast_ofNat]
    exact α152_sq
  set K := Finset.univ.filter fun r : Reg152 => place5 r.1 r.2.1 ∈ U with hK
  have hIn := count152 (fun r => place5 r.1 r.2 ∉ U)
    (fun x => P152 x ∧ ∀ i, i ∉ K → x i = 0)
    fun x => and_congr_right fun _ => forall_congr' fun i => imp_congr_left (by simp [hK])
  have hOut := count152 (fun r => place5 r.1 r.2 ∈ U)
    (fun x => P152 x ∧ ∀ i ∈ K, x i = 0)
    fun x => and_congr_right fun _ => forall_congr' fun i => imp_congr_left (by simp [hK])
  have h := entropy_div_log P152_zero P152_sub α152 hα K (by norm_num) N152_card hIn hOut
  have hregs : ∀ j, (Finset.univ.filter fun s => place5 j s ∈ U) = regs5 U j := fun _ => rfl
  have hregsc : ∀ j, (Finset.univ.filter fun s => place5 j s ∉ U) = (regs5 U j)ᶜ := by
    intro j
    ext s
    simp [regs5]
  simp only [hregs, hregsc, Nat.cast_ofNat] at h
  unfold bulkBase4
  rw [← hK, state152_eq, log_four, show (2 : ℝ) * Real.log 2 = Real.log 2 * 2 from mul_comm _ _,
    ← div_div, h]
  have h37 : (74 : ℝ) = 2 * ∑ j : Fin 19, (expo5 j ∅ : ℝ) := by
    rw [← Nat.cast_sum, expo5_sum_empty]
    norm_num
  rw [h37, Nat.cast_sum, Nat.cast_sum, h5Nat, Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast expo5_ent j (regs5 U j)

end B0170
