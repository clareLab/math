module

public import B0047.Quantum.Product

@[expose] public section

namespace B0047

def ghzCode {n q : ℕ} (y : Fin n → Fin q) : Prop := ∀ a b, y a = y b

instance decGhz {n q : ℕ} : DecidablePred (@ghzCode n q) := fun y =>
  inferInstanceAs (Decidable (∀ a b, y a = y b))

def mdsCode (y : Fin 4 → Fin 3) : Prop := y 2 = y 0 + y 1 ∧ y 3 = y 0 + 2 * y 1

instance decMds : DecidablePred mdsCode := fun y =>
  inferInstanceAs (Decidable (y 2 = y 0 + y 1 ∧ y 3 = y 0 + 2 * y 1))

theorem ghzCode_zero {n q : ℕ} [NeZero q] : ghzCode (0 : Fin n → Fin q) := fun _ _ => rfl

theorem ghzCode_sub {n q : ℕ} {y z : Fin n → Fin q} (hy : ghzCode y) (hz : ghzCode z) :
    ghzCode (y - z) := fun a b => by simp only [Pi.sub_apply, hy a b, hz a b]

theorem mdsCode_zero : mdsCode 0 := by decide

theorem mdsCode_sub_all : ∀ y z : Fin 4 → Fin 3, mdsCode y → mdsCode z → mdsCode (y - z) := by
  decide +kernel

theorem ghzAmp_eq {n q : ℕ} (y : Fin n → Fin q) :
    ghzAmp y = if ghzCode y then ((Real.sqrt q : ℂ))⁻¹ else 0 := by
  unfold ghzAmp
  by_cases h : ghzCode y
  · have h' : ∀ a b, y a = y b := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h), one_div]
  · have h' : ¬ ∀ a b, y a = y b := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

def expoG {n : ℕ} (K' : Finset (Fin n)) : ℕ := if K' = ∅ then 1 else 0

theorem ghz43_vanish : ∀ K' : Finset (Fin 4),
    (Finset.univ.filter fun y : Fin 4 → Fin 3 => ghzCode y ∧ ∀ s ∈ K', y s = 0).card =
      3 ^ expoG K' := by
  decide +kernel

theorem mds_vanish : ∀ K' : Finset (Fin 4),
    (Finset.univ.filter fun y : Fin 4 → Fin 3 => mdsCode y ∧ ∀ s ∈ K', y s = 0).card =
      3 ^ (2 - min K'.card 2) := by
  decide +kernel

section Five

def code5 (j : Fin 19) (y : Fin 4 → Fin 3) : Prop := (j = 0 → ghzCode y) ∧ (j ≠ 0 → mdsCode y)

instance decCode5 (j : Fin 19) : DecidablePred (code5 j) := fun y =>
  inferInstanceAs (Decidable ((j = 0 → ghzCode y) ∧ (j ≠ 0 → mdsCode y)))

def P5 (x : Fin 19 × Fin 4 → Fin 3) : Prop := ∀ j, code5 j fun s => x (j, s)

instance decP5 : DecidablePred P5 := fun x =>
  @Fintype.decidableForallFintype (Fin 19) (fun j => code5 j fun s => x (j, s))
    (fun j => decCode5 j _) _

theorem P5_zero : P5 0 := fun _ => ⟨fun _ => ghzCode_zero, fun _ => mdsCode_zero⟩

theorem P5_sub (x y : Fin 19 × Fin 4 → Fin 3) (hx : P5 x) (hy : P5 y) : P5 (x - y) := fun j =>
  ⟨fun h => ghzCode_sub ((hx j).1 h) ((hy j).1 h),
    fun h => mdsCode_sub_all _ _ ((hx j).2 h) ((hy j).2 h)⟩

noncomputable def α5 : ℝ := (Real.sqrt 3)⁻¹ * (1 / 3) ^ 18

theorem α5_sq : α5 ^ 2 * (3 : ℝ) ^ 37 = 1 := by
  rw [α5, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem state5_eq : state5 = codeState P5 α5 := by
  funext x
  have hfac : ∀ j : Fin 19,
      (if j = 0 then ghzAmp (fun s => x (j, s)) else mdsAmp (fun s => x (j, s))) =
        if code5 j (fun s => x (j, s)) then
          (if j = 0 then ((Real.sqrt 3 : ℂ))⁻¹ else 1 / 3) else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [ghzAmp_eq]
      by_cases hg : ghzCode fun s => x (0, s)
      · have hc : code5 0 fun s => x (0, s) := ⟨fun _ => hg, fun h => absurd rfl h⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        simp
      · have hc : ¬ code5 0 fun s => x (0, s) := fun h => hg (h.1 rfl)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ite_eq_right_of_eq_false _ _ (eq_false hc)]
        simp
    · unfold mdsAmp
      by_cases hm : mdsCode fun s => x (j, s)
      · have hm' : (x (j, 2) = x (j, 0) + x (j, 1) ∧ x (j, 3) = x (j, 0) + 2 * x (j, 1)) := hm
        have hc : code5 j fun s => x (j, s) := ⟨fun h => absurd h hj, fun _ => hm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hm'), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        simp [hj]
      · have hm' : ¬ (x (j, 2) = x (j, 0) + x (j, 1) ∧ x (j, 3) = x (j, 0) + 2 * x (j, 1)) := hm
        have hc : ¬ code5 j fun s => x (j, s) := fun h => hm (h.2 hj)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hm'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
        simp [hj]
  have hprod : ∏ j : Fin 19, (if j = 0 then ((Real.sqrt 3 : ℂ))⁻¹ else 1 / 3) = (α5 : ℂ) := by
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero, α5]
  unfold state5 codeState
  rw [Finset.prod_congr rfl fun j _ => hfac j, Fintype.prod_ite_zero, hprod]
  by_cases h : P5 x
  · have h' : ∀ j : Fin 19, code5 j fun s => x (j, s) := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ ∀ j : Fin 19, code5 j fun s => x (j, s) := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

def expo5 (j : Fin 19) (K' : Finset (Fin 4)) : ℕ := if j = 0 then expoG K' else 2 - min K'.card 2

theorem code5_vanish (j : Fin 19) (K' : Finset (Fin 4)) :
    (Finset.univ.filter fun y => code5 j y ∧ ∀ s ∈ K', y s = 0).card = 3 ^ expo5 j K' := by
  by_cases hj : j = 0
  · subst hj
    rw [show expo5 0 K' = expoG K' from rfl, ← ghz43_vanish K']
    exact card_filter_iff fun y => by simp [code5]
  · rw [show expo5 j K' = 2 - min K'.card 2 by simp [expo5, hj], ← mds_vanish K']
    exact card_filter_iff fun y => by simp [code5, hj]

theorem count5 (Z : Fin 19 × Fin 4 → Prop) [DecidablePred Z]
    (p : (Fin 19 × Fin 4 → Fin 3) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ P5 x ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card = 3 ^ ∑ j, expo5 j (Finset.univ.filter fun s => Z (j, s)) := by
  rw [← Finset.prod_pow_eq_pow_sum, card_vanish_curry code5 Z p hp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← code5_vanish]
  exact card_filter_iff fun y => by simp

def regs5 (U : Finset Site5) (j : Fin 19) : Finset (Fin 4) :=
  Finset.univ.filter fun s => place5 j s ∈ U

def localEnt5 (j : Fin 19) (k : ℕ) : ℕ :=
  if j = 0 then (if 0 < k ∧ k < 4 then 1 else 0) else min k (4 - k)

def h5Nat (U : Finset Site5) : ℕ := ∑ j, localEnt5 j (regs5 U j).card

theorem expo5_ent : ∀ (j : Fin 19) (K' : Finset (Fin 4)),
    (expo5 j ∅ : ℤ) - expo5 j K'ᶜ - expo5 j K' = localEnt5 j K'.card := by
  decide +kernel

theorem expo5_sum_empty : ∑ j : Fin 19, expo5 j ∅ = 37 := by
  decide +kernel

theorem N5_card : (Finset.univ.filter P5).card = 3 ^ 37 := by
  have h := count5 (fun _ => False) P5 fun x => by simp
  have e : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  simp only [e, expo5_sum_empty] at h
  exact h

theorem bulk5_eq (U : Finset Site5) : bulk5 U = h5Nat U := by
  have hα : α5 ^ 2 * ((Finset.univ.filter P5).card : ℝ) = 1 := by
    rw [N5_card, Nat.cast_pow, Nat.cast_ofNat]
    exact α5_sq
  have hregs : ∀ j, (Finset.univ.filter fun s =>
      (j, s) ∈ Finset.univ.filter fun r : Fin 19 × Fin 4 => place5 r.1 r.2 ∈ U) = regs5 U j :=
    fun j => filter_mem_filter _ _
  have hregsc : ∀ j, (Finset.univ.filter fun s =>
      (j, s) ∉ Finset.univ.filter fun r : Fin 19 × Fin 4 => place5 r.1 r.2 ∈ U) = (regs5 U j)ᶜ :=
    fun j => filter_not_mem_filter _ _
  have h := entropy_div_log P5_zero P5_sub α5 hα
    (Finset.univ.filter fun r : Fin 19 × Fin 4 => place5 r.1 r.2 ∈ U) (by norm_num) N5_card
    (count5 _ _ fun _ => Iff.rfl) (count5 _ _ fun _ => Iff.rfl)
  simp only [hregs, hregsc, Nat.cast_ofNat] at h
  rw [bulk5, state5_eq, h]
  have h37 : (37 : ℝ) = ∑ j : Fin 19, (expo5 j ∅ : ℝ) := by
    rw [← Nat.cast_sum, expo5_sum_empty]
    norm_num
  rw [h37, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, h5Nat,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast expo5_ent j (regs5 U j)

end Five

end B0047
