module

public import B0201.Diagonal

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical Fin.CommRing

variable {k : ℕ}

theorem two_ne_zero_fin (k : ℕ) : (1 + 1 : Fin (k + 3)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h'
  omega

theorem one_ne_neg_one_fin (k : ℕ) : (1 : Fin (k + 3)) ≠ -1 := fun h =>
  two_ne_zero_fin k (by linear_combination h)

theorem neg_one_ne_zero_fin (k : ℕ) : (-1 : Fin (k + 3)) ≠ 0 := neg_ne_zero.2 one_ne_zero

theorem self_ne_add_one (x : Fin (k + 3)) : x ≠ x + 1 := fun h =>
  one_ne_zero (show (1 : Fin (k + 3)) = 0 by linear_combination h.symm)

theorem self_ne_sub_one (x : Fin (k + 3)) : x ≠ x - 1 := fun h =>
  one_ne_zero (show (1 : Fin (k + 3)) = 0 by linear_combination h)

theorem add_one_ne_sub_one (x : Fin (k + 3)) : x + 1 ≠ x - 1 := fun h =>
  two_ne_zero_fin k (by linear_combination h)

theorem necklace_pos_iff (z : Fin (k + 3) × Fin (k + 3)) :
    0 < necklaceLaw k z ↔ z.2 = z.1 ∨ z.2 = z.1 + 1 := by
  have hc : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 3)) := by positivity
  unfold necklaceLaw
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hc⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

theorem rowMass_necklaceLaw (x : Fin (k + 3)) :
    rowMass (necklaceLaw k) x = 1 / ((k : ℝ) + 3) := by
  have e : univ.filter (fun y : Fin (k + 3) => y = x ∨ y = x + 1) = {x, x + 1} := by
    ext y
    simp
  unfold rowMass necklaceLaw
  rw [← sum_filter, e, sum_pair (self_ne_add_one x)]
  have : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem isLaw_necklaceLaw : IsLaw (necklaceLaw k) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold necklaceLaw
    split_ifs
    · positivity
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp only [show ∀ x : Fin (k + 3), ∑ y, necklaceLaw k (x, y) = 1 / ((k : ℝ) + 3) from
      rowMass_necklaceLaw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp

theorem rowsMeet_necklaceLaw (x x' : Fin (k + 3)) :
    RowsMeet (necklaceLaw k) x x' ↔ x' = x ∨ x' = x + 1 ∨ x' = x - 1 := by
  simp only [RowsMeet, necklace_pos_iff]
  constructor
  · rintro ⟨y, h1 | h1, h2 | h2⟩
    · left
      rw [← h1, h2]
    · right; right
      linear_combination h1 - h2
    · right; left
      rw [← h2, h1]
    · left
      linear_combination h1 - h2
  · rintro (h | h | h)
    · exact ⟨x, Or.inl rfl, Or.inl (by rw [h])⟩
    · exact ⟨x + 1, Or.inr rfl, Or.inl (by rw [h])⟩
    · exact ⟨x, Or.inl rfl, Or.inr (by rw [h]; ring)⟩

theorem meetMass_necklaceLaw (x : Fin (k + 3)) :
    meetMass (necklaceLaw k) x = 3 / ((k : ℝ) + 3) := by
  have e : univ.filter (RowsMeet (necklaceLaw k) x) = {x, x + 1, x - 1} := by
    ext y
    simp [rowsMeet_necklaceLaw]
  rw [meetMass, e, sum_insert, sum_pair (add_one_ne_sub_one x)]
  · simp only [rowMass_necklaceLaw]
    ring
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨self_ne_add_one x, self_ne_sub_one x⟩

theorem meetBound_necklaceLaw : meetBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) := by
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  simp only [meetBound, rowMass_necklaceLaw, meetMass_necklaceLaw, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ((k : ℝ) + 3) / 3 = (3 / ((k : ℝ) + 3))⁻¹ by field_simp, Real.log_inv]
  push_cast
  field_simp

def necklaceStep (k : ℕ) : Fin 6 → Fin (k + 3) := ![1, 1, -1, -1, 0, 0]

def necklaceShift (k : ℕ) : Fin 6 → Fin (k + 3) := ![1, 1, 0, 0, 0, 1]

def necklaceWeight (k : ℕ) (_ : Fin (k + 3) × Fin 6) : ℝ := 1 / (6 * ((k : ℝ) + 3))

theorem isLaw_necklaceWeight : IsLaw (necklaceWeight k) := by
  refine ⟨fun _ => by unfold necklaceWeight; positivity, ?_⟩
  simp only [necklaceWeight, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp

theorem law_necklaceWeight_pair (u v : Fin 6 → Fin (k + 3)) (a b : Fin (k + 3)) :
    law (necklaceWeight k) (fun ω => (ω.1 + u ω.2, ω.1 + v ω.2)) (a, b) =
      ∑ t, if v t - u t = b - a then 1 / (6 * ((k : ℝ) + 3)) else 0 := by
  rw [law_def, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun t _ => ?_
  have hiff : ∀ x : Fin (k + 3), (x + u t, x + v t) = (a, b) ↔
      x = a - u t ∧ v t - u t = b - a := by
    intro x
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2 - h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h1 + h2⟩
  simp only [hiff, necklaceWeight]
  by_cases h : v t - u t = b - a
  · simp [h]
  · simp [h]

theorem law_necklaceWeight (u : Fin 6 → Fin (k + 3)) (a : Fin (k + 3)) :
    law (necklaceWeight k) (fun ω => ω.1 + u ω.2) a = 1 / ((k : ℝ) + 3) := by
  have h := law_necklaceWeight_pair u u a a
  have e : law (necklaceWeight k) (fun ω => (ω.1 + u ω.2, ω.1 + u ω.2)) (a, a) =
      law (necklaceWeight k) (fun ω => ω.1 + u ω.2) a :=
    law_eq_of_iff _ fun ω => by simp
  rw [← e, h]
  simp only [sub_self, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem sum_six_ite (f : Fin 6 → Fin (k + 3)) (c : Fin (k + 3)) (w : ℝ) :
    (∑ t, if f t = c then w else 0) =
      (if f 0 = c then w else 0) + (if f 1 = c then w else 0) + (if f 2 = c then w else 0) +
      (if f 3 = c then w else 0) + (if f 4 = c then w else 0) + (if f 5 = c then w else 0) :=
  Fin.sum_univ_six _

theorem law_necklace_pair_eq (u v : Fin 6 → Fin (k + 3))
    (hv : ∀ c : Fin (k + 3), (c = 0 ∨ c = 1) →
      (∑ t, if v t - u t = c then 1 / (6 * ((k : ℝ) + 3)) else 0) = 1 / (2 * ((k : ℝ) + 3)))
    (hr : ∀ t, v t - u t = 0 ∨ v t - u t = 1) (a b : Fin (k + 3)) :
    law (necklaceWeight k) (fun ω => (ω.1 + u ω.2, ω.1 + v ω.2)) (a, b) =
      necklaceLaw k (a, b) := by
  rw [law_necklaceWeight_pair]
  unfold necklaceLaw
  simp only
  by_cases h : b = a ∨ b = a + 1
  · rw [ite_eq_left h]
    refine hv (b - a) ?_
    rcases h with h | h
    · left
      rw [h, sub_self]
    · right
      rw [h]
      ring
  · rw [ite_eq_right h]
    refine sum_eq_zero fun t _ => ite_eq_right fun he => h ?_
    rcases hr t with h' | h'
    · left
      linear_combination he.symm.trans h'
    · right
      linear_combination he.symm.trans h'

theorem necklace_first_marginal :
    law (necklaceWeight k) (fun ω => (ω.1, ω.1 + necklaceShift k ω.2)) = necklaceLaw k := by
  funext z
  have e : law (necklaceWeight k) (fun ω => (ω.1, ω.1 + necklaceShift k ω.2)) z =
      law (necklaceWeight k) (fun ω => (ω.1 + (fun _ => (0 : Fin (k + 3))) ω.2,
        ω.1 + necklaceShift k ω.2)) z :=
    law_eq_of_iff _ fun ω => by simp
  rw [e]
  refine law_necklace_pair_eq (fun _ => 0) (necklaceShift k) (fun c hc => ?_) (fun t => ?_) z.1 z.2
  · rw [sum_six_ite]
    have h1 := one_ne_zero (α := Fin (k + 3))
    have : (k : ℝ) + 3 ≠ 0 := by positivity
    rcases hc with rfl | rfl <;> simp [necklaceShift, h1, h1.symm] <;> field_simp <;> ring
  · fin_cases t <;> simp [necklaceShift]

theorem necklace_second_marginal :
    law (necklaceWeight k) (fun ω => (ω.1 + necklaceStep k ω.2, ω.1 + necklaceShift k ω.2)) =
      necklaceLaw k := by
  funext z
  refine law_necklace_pair_eq (necklaceStep k) (necklaceShift k) (fun c hc => ?_) (fun t => ?_) z.1
    z.2
  · rw [sum_six_ite]
    have h1 := one_ne_zero (α := Fin (k + 3))
    have : (k : ℝ) + 3 ≠ 0 := by positivity
    rcases hc with rfl | rfl <;> simp [necklaceShift, necklaceStep, h1, h1.symm] <;>
      field_simp <;> ring
  · fin_cases t <;> simp [necklaceShift, necklaceStep]

theorem law_necklace_steps (t : Fin 6) (x : Fin (k + 3)) :
    law (necklaceWeight k) (fun ω => (ω.1 + (fun _ => (0 : Fin (k + 3))) ω.2,
      ω.1 + necklaceStep k ω.2)) (x, x + necklaceStep k t) = 1 / (3 * ((k : ℝ) + 3)) := by
  rw [law_necklaceWeight_pair (fun _ => 0) (necklaceStep k),
    show x + necklaceStep k t - x = necklaceStep k t by ring]
  simp only [sub_zero]
  rw [sum_six_ite]
  have h1 := one_ne_zero (α := Fin (k + 3))
  have h2 := one_ne_neg_one_fin k
  have h3 := neg_one_ne_zero_fin k
  have : (k : ℝ) + 3 ≠ 0 := by positivity
  fin_cases t <;> simp [necklaceStep, h1, h1.symm, h2, h2.symm, h3, h3.symm] <;> field_simp <;>
    ring

theorem copyInfo_necklace :
    copyInfo (law (necklaceWeight k) (fun ω => (ω.1, ω.1 + necklaceStep k ω.2,
      ω.1 + necklaceShift k ω.2))) = log (((k : ℝ) + 3) / 3) := by
  have hμ := isLaw_necklaceWeight (k := k)
  rw [copyInfo_law hμ.1, mutualInfo_eq hμ.1]
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  have hterm : ∀ ω : Fin (k + 3) × Fin 6,
      log (law (necklaceWeight k) (fun ω => (ω.1, ω.1 + necklaceStep k ω.2))
        (ω.1, ω.1 + necklaceStep k ω.2) / (law (necklaceWeight k) (fun ω => ω.1) ω.1 *
          law (necklaceWeight k) (fun ω => ω.1 + necklaceStep k ω.2)
            (ω.1 + necklaceStep k ω.2))) = log (((k : ℝ) + 3) / 3) := by
    intro ω
    have e1 : law (necklaceWeight k) (fun ω => (ω.1, ω.1 + necklaceStep k ω.2))
        (ω.1, ω.1 + necklaceStep k ω.2) = 1 / (3 * ((k : ℝ) + 3)) := by
      rw [← law_necklace_steps ω.2 ω.1]
      exact law_eq_of_iff _ fun ω' => by simp
    have e2 : law (necklaceWeight k) (fun ω => ω.1) ω.1 = 1 / ((k : ℝ) + 3) := by
      rw [← law_necklaceWeight (fun _ => 0) ω.1]
      exact law_eq_of_iff _ fun ω' => by simp
    rw [e1, e2, law_necklaceWeight (necklaceStep k)]
    congr 1
    field_simp
  simp only [hterm]
  rw [← sum_mul, hμ.2, one_mul]

theorem isCopyCoupling_necklace :
    IsCopyCoupling (necklaceLaw k) (law (necklaceWeight k) (fun ω => (ω.1,
      ω.1 + necklaceStep k ω.2, ω.1 + necklaceShift k ω.2))) :=
  isCopyCoupling_law isLaw_necklaceWeight _ _ _ necklace_first_marginal necklace_second_marginal

theorem necklaceLaw_transpose (z : Fin (k + 3) × Fin (k + 3)) :
    transpose (necklaceLaw k) z =
      necklaceLaw k ((Equiv.neg (Fin (k + 3))).symm z.1, (Equiv.neg (Fin (k + 3))).symm z.2) := by
  show necklaceLaw k (z.2, z.1) = necklaceLaw k (-z.1, -z.2)
  unfold necklaceLaw
  refine if_congr ?_ rfl rfl
  simp only
  constructor
  · rintro (h | h)
    · left
      rw [h]
    · right
      linear_combination h
  · rintro (h | h)
    · left
      linear_combination h
    · right
      linear_combination h

theorem necklace_equality (k : ℕ) :
    rowCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
      colCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
      log (((k : ℝ) + 3) / 3) ≤ Tinf (necklaceLaw k) := by
  have hP := isLaw_necklaceLaw (k := k)
  have h1 := meetBound_le_rowCopyBound hP
  rw [meetBound_necklaceLaw] at h1
  have h2 := rowCopyBound_le (isCopyCoupling_necklace (k := k))
  rw [copyInfo_necklace] at h2
  have hr : rowCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) := le_antisymm h2 h1
  have hc : colCopyBound (necklaceLaw k) = rowCopyBound (necklaceLaw k) :=
    rowCopyBound_congr (Equiv.neg _) (Equiv.neg _) necklaceLaw_transpose
  have h3 := (le_max_left _ _).trans (stabilized_copy_bound _ hP).2.1
  exact ⟨hr, hc.trans hr, hr ▸ h3⟩

theorem copy_bound_equality :
  (∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P → E P + T P = M P →
    T P = Tinf P ∧ Tinf P = rowCopyBound P ∧ rowCopyBound P = colCopyBound P ∧
      colCopyBound P = componentEntropy P) ∧
  (∀ n : ℕ, 0 < n →
    T (diagonalLaw n) = log n ∧ Tinf (diagonalLaw n) = log n ∧
    rowCopyBound (diagonalLaw n) = log n ∧ colCopyBound (diagonalLaw n) = log n ∧
    -log (1 - missProb (diagonalLaw n)) = log n) ∧
  ∀ k : ℕ,
    rowCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
    colCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
    log (((k : ℝ) + 3) / 3) ≤ Tinf (necklaceLaw k) :=
  ⟨fun _ hP h => copy_bound_of_equality hP h, fun _ hn => diagonal_equality hn,
    necklace_equality⟩

end B0201
