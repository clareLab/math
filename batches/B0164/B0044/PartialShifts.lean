module

public import B0044.Rank

@[expose] public section

namespace B0044

section

variable {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]

variable (F) in
def partialMapMatrix (f : ι → Option ι) : Matrix ι ι F :=
  Matrix.of fun i j => if f j = some i then 1 else 0

def partialIterate (f : ι → Option ι) : ℕ → ι → Option ι
  | 0 => some
  | L + 1 => fun j => (partialIterate f L j).bind f

theorem partialMapMatrix_sub_apply (f g : ι → Option ι) (i j : ι) :
    (partialMapMatrix F f - partialMapMatrix F g) i j =
      (if f j = some i then 1 else 0) - (if g j = some i then 1 else 0) := rfl

variable [Fintype ι]

theorem partialMapMatrix_mul (f g : ι → Option ι) :
    partialMapMatrix F f * partialMapMatrix F g = partialMapMatrix F fun j => (g j).bind f := by
  ext i j
  rcases Option.eq_none_or_eq_some (g j) with hg | ⟨k, hg⟩ <;>
    simp [partialMapMatrix, Matrix.mul_apply, hg]

theorem partialMapMatrix_pow (f : ι → Option ι) (L : ℕ) :
    partialMapMatrix F f ^ L = partialMapMatrix F (partialIterate f L) := by
  induction L with
  | zero =>
    ext i j
    simp [partialMapMatrix, partialIterate, Matrix.one_apply, eq_comm]
  | succ L ih => rw [pow_succ', ih, partialMapMatrix_mul]; rfl

end

section

variable (m : ℕ)

def secondShift (p : Fin (2 * m) × Fin m) : Option (Fin (2 * m) × Fin m) :=
  if h : p.2.val + 1 < m then some (p.1, ⟨p.2.val + 1, h⟩)
  else if p.1.val < m then some (p.1, ⟨0, by have := p.2.isLt; omega⟩) else none

def firstShift (p : Fin (2 * m) × Fin m) : Option (Fin (2 * m) × Fin m) :=
  if h : p.1.val + 1 < 2 * m then some (⟨p.1.val + 1, h⟩, p.2) else none

theorem secondShift_eq_some (p q : Fin (2 * m) × Fin m) :
    secondShift m q = some p ↔
      p.1 = q.1 ∧ (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = m ∧ q.1.val < m ∧ p.2.val = 0) := by
  unfold secondShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem firstShift_eq_some (p q : Fin (2 * m) × Fin m) :
    firstShift m q = some p ↔ p.1.val = q.1.val + 1 ∧ p.2 = q.2 := by
  unfold firstShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem bind_comm_of_ne_corner (p : Fin (2 * m) × Fin m)
    (hp : ¬(p.1.val + 1 = m ∧ p.2.val + 1 = m)) :
    (secondShift m p).bind (firstShift m) = (firstShift m p).bind (secondShift m) := by
  have := p.1.isLt
  by_cases h1 : p.2.val + 1 < m
  · rw [secondShift, dite_eq_left h1, Option.bind_some]
    by_cases h2 : p.1.val + 1 < 2 * m
    · rw [firstShift, dite_eq_left h2, firstShift, dite_eq_left h2, Option.bind_some, secondShift,
        dite_eq_left h1]
    · rw [firstShift, dite_eq_right h2, firstShift, dite_eq_right h2, Option.bind_none]
  · by_cases hk : p.1.val < m
    · have h2 : p.1.val + 1 < 2 * m := by omega
      rw [secondShift, dite_eq_right h1, ite_eq_left hk, Option.bind_some, firstShift,
        dite_eq_left h2, firstShift, dite_eq_left h2, Option.bind_some, secondShift,
        dite_eq_right h1, ite_eq_left (show p.1.val + 1 < m by omega)]
    · rw [secondShift, dite_eq_right h1, ite_eq_right hk, Option.bind_none]
      by_cases h2 : p.1.val + 1 < 2 * m
      · rw [firstShift, dite_eq_left h2, Option.bind_some, secondShift, dite_eq_right h1,
          ite_eq_right (show ¬p.1.val + 1 < m by omega)]
      · rw [firstShift, dite_eq_right h2, Option.bind_none]

theorem secondShift_firstShift_corner (p : Fin (2 * m) × Fin m) (h1 : p.1.val + 1 = m)
    (h2 : p.2.val + 1 = m) :
    (secondShift m p).bind (firstShift m) = some (⟨m, by omega⟩, ⟨0, by omega⟩) := by
  rw [secondShift, dite_eq_right (show ¬p.2.val + 1 < m by omega),
    ite_eq_left (show p.1.val < m by omega), Option.bind_some, firstShift,
    dite_eq_left (show p.1.val + 1 < 2 * m by omega)]
  exact congrArg some (Prod.ext (Fin.ext h1) rfl)

theorem firstShift_secondShift_corner (p : Fin (2 * m) × Fin m) (h1 : p.1.val + 1 = m)
    (h2 : p.2.val + 1 = m) :
    (firstShift m p).bind (secondShift m) = none := by
  rw [firstShift, dite_eq_left (show p.1.val + 1 < 2 * m by omega), Option.bind_some, secondShift,
    dite_eq_right (show ¬p.2.val + 1 < m by omega), ite_eq_right (show ¬p.1.val + 1 < m by omega)]

theorem partialIterate_firstShift (L : ℕ) (p : Fin (2 * m) × Fin m) :
    partialIterate (firstShift m) L p =
      if h : p.1.val + L < 2 * m then some (⟨p.1.val + L, h⟩, p.2) else none := by
  induction L with
  | zero => simp [partialIterate]
  | succ L ih =>
    simp only [partialIterate, ih]
    by_cases h : p.1.val + L < 2 * m
    · rw [dite_eq_left h, Option.bind_some]
      by_cases h' : p.1.val + L + 1 < 2 * m
      · rw [firstShift, dite_eq_left h', dite_eq_left (by omega)]
        exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
      · rw [firstShift, dite_eq_right h', dite_eq_right (by omega)]
    · rw [dite_eq_right h, dite_eq_right (by omega), Option.bind_none]

theorem partialIterate_secondShift (L : ℕ) (p : Fin (2 * m) × Fin m) (hL : p.2.val + L < 2 * m) :
    partialIterate (secondShift m) L p =
      if h : p.2.val + L < m then some (p.1, ⟨p.2.val + L, h⟩)
      else if p.1.val < m then some (p.1, ⟨p.2.val + L - m, by omega⟩) else none := by
  induction L with
  | zero => simp [partialIterate]
  | succ L ih =>
    simp only [partialIterate, ih (by omega)]
    by_cases h1 : p.2.val + L < m
    · rw [dite_eq_left h1, Option.bind_some]
      by_cases h2 : p.2.val + L + 1 < m
      · rw [secondShift, dite_eq_left h2, dite_eq_left (by omega)]
        exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · rw [dite_eq_right (by omega)]
        by_cases h3 : p.1.val < m
        · rw [secondShift, dite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
          exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        · rw [secondShift, dite_eq_right h2, ite_eq_right h3, ite_eq_right h3]
    · rw [dite_eq_right h1, dite_eq_right (by omega)]
      by_cases h3 : p.1.val < m
      · rw [ite_eq_left h3, ite_eq_left h3, Option.bind_some, secondShift,
          dite_eq_left (show p.2.val + L - m + 1 < m by omega)]
        exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · rw [ite_eq_right h3, ite_eq_right h3, Option.bind_none]

end

theorem partialShift_commutator_rank (m : ℕ) (hm : 1 ≤ m) (F : Type*) [Field F] :
    (partialMapMatrix F (secondShift m) * partialMapMatrix F (firstShift m) -
      partialMapMatrix F (firstShift m) * partialMapMatrix F (secondShift m)).rank = 1 := by
  rw [rank_sub_comm, partialMapMatrix_mul, partialMapMatrix_mul]
  have hent : ∀ i j, (partialMapMatrix F (fun j => (secondShift m j).bind (firstShift m)) -
      partialMapMatrix F (fun j => (firstShift m j).bind (secondShift m))) i j =
      (if i = (⟨m, by omega⟩, ⟨0, by omega⟩) then 1 else 0) *
        (if j.1.val + 1 = m ∧ j.2.val + 1 = m then 1 else 0) := by
    intro i j
    rw [partialMapMatrix_sub_apply]
    by_cases hj : j.1.val + 1 = m ∧ j.2.val + 1 = m
    · rw [secondShift_firstShift_corner m j hj.1 hj.2, firstShift_secondShift_corner m j hj.1 hj.2,
        ite_eq_left hj, mul_one]
      by_cases hi : i = (⟨m, by omega⟩, ⟨0, by omega⟩)
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · rw [bind_comm_of_ne_corner m j hj, sub_self, ite_eq_right hj, mul_zero]
  refine le_antisymm (rank_le_one_of_eq_mul _ _ _ hent) ?_
  have := card_le_rank_of_cols (κ := Unit)
    (partialMapMatrix F (fun j => (secondShift m j).bind (firstShift m)) -
      partialMapMatrix F (fun j => (firstShift m j).bind (secondShift m)))
    (fun _ => (⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩)) (fun _ => (⟨m, by omega⟩, ⟨0, by omega⟩))
    (fun _ => 1) (fun _ _ _ => rfl) (fun _ => one_ne_zero)
    (fun _ i => by rw [hent]; simp [Nat.sub_add_cancel hm])
  simpa using this

theorem partialShift_rank_sum (m : ℕ) (hm : 1 ≤ m) (F : Type*) [Field F]
    (A' B' : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F) (hc : A' * B' = B' * A') :
    m ≤ 2 * ((partialMapMatrix F (secondShift m) - A').rank +
      (partialMapMatrix F (firstShift m) - B').rank) := by
  set A := partialMapMatrix F (secondShift m) with hA
  set B := partialMapMatrix F (firstShift m) with hB
  have hb := rank_commutator_pow_le A B A' B' hc m
  rw [rank_sub_comm (A ^ m * B ^ m), hA, hB, partialMapMatrix_pow, partialMapMatrix_pow,
    partialMapMatrix_mul, partialMapMatrix_mul] at hb
  have hcard := card_le_rank_of_cols (κ := Fin m × Fin m)
    (partialMapMatrix F
        (fun j => (partialIterate (secondShift m) m j).bind (partialIterate (firstShift m) m)) -
      partialMapMatrix F
        (fun j => (partialIterate (firstShift m) m j).bind (partialIterate (secondShift m) m)))
    (fun t => (⟨t.1.val, by omega⟩, t.2)) (fun t => (⟨t.1.val + m, by omega⟩, t.2))
    (fun _ => 1)
    (fun s t h => by
      have h1 := congrArg (fun p => p.1.val) h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      exact Prod.ext (Fin.ext (by omega)) h2)
    (fun _ => one_ne_zero)
    (fun t i => by
      have := t.1.isLt
      have := t.2.isLt
      rw [partialMapMatrix_sub_apply, partialIterate_secondShift m m _ (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), ite_eq_left t.1.isLt, Option.bind_some,
        partialIterate_firstShift, partialIterate_firstShift, dite_eq_left (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), Option.bind_some,
        partialIterate_secondShift m m _ (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), ite_eq_right (show ¬t.1.val + m < m by omega)]
      simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, sub_zero, Prod.ext_iff, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega))
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
  nlinarith

end B0044
