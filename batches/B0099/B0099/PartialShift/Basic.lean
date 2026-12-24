module

public import B0044.PartialShifts
public import B0099.Idempotent
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace B0099

open B0044 (partialMapMatrix partialIterate partialMapMatrix_mul partialMapMatrix_pow
  partialMapMatrix_sub_apply)

section

variable (K L : ℕ)

def secondShift (p : Fin (2 * K) × Fin L) : Option (Fin (2 * K) × Fin L) :=
  if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩)
  else if p.1.val < K then some (p.1, ⟨0, by have := p.2.isLt; omega⟩) else none

def firstShift (p : Fin (2 * K) × Fin L) : Option (Fin (2 * K) × Fin L) :=
  if h : p.1.val + 1 < 2 * K then some (⟨p.1.val + 1, h⟩, p.2) else none

def truncatedFirstShift (p : Fin (2 * K) × Fin L) : Option (Fin (2 * K) × Fin L) :=
  if h : p.1.val + 1 < 2 * K ∧ p.1.val + 1 ≠ K then some (⟨p.1.val + 1, h.1⟩, p.2) else none

def cyclicSecondShift (p : Fin (2 * K) × Fin L) : Option (Fin (2 * K) × Fin L) :=
  if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩)
  else some (p.1, ⟨0, by have := p.2.isLt; omega⟩)

theorem secondShift_eq_some (p q : Fin (2 * K) × Fin L) :
    secondShift K L q = some p ↔
      p.1.val = q.1.val ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) := by
  unfold secondShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem firstShift_eq_some (p q : Fin (2 * K) × Fin L) :
    firstShift K L q = some p ↔ p.1.val = q.1.val + 1 ∧ p.2.val = q.2.val := by
  unfold firstShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem truncatedFirstShift_eq_some (p q : Fin (2 * K) × Fin L) :
    truncatedFirstShift K L q = some p ↔
      p.1.val = q.1.val + 1 ∧ p.1.val ≠ K ∧ p.2.val = q.2.val := by
  unfold truncatedFirstShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem cyclicSecondShift_eq_some (p q : Fin (2 * K) × Fin L) :
    cyclicSecondShift K L q = some p ↔
      p.1.val = q.1.val ∧ (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ p.2.val = 0) := by
  unfold cyclicSecondShift
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega

theorem partialIterate_firstShift (j : ℕ) (p : Fin (2 * K) × Fin L) :
    partialIterate (firstShift K L) j p =
      if h : p.1.val + j < 2 * K then some (⟨p.1.val + j, h⟩, p.2) else none := by
  induction j with
  | zero => simp [partialIterate]
  | succ j ih =>
    simp only [partialIterate, ih]
    by_cases h : p.1.val + j < 2 * K
    · rw [dite_eq_left h, Option.bind_some]
      by_cases h' : p.1.val + j + 1 < 2 * K
      · rw [firstShift, dite_eq_left h', dite_eq_left (by omega)]
        exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
      · rw [firstShift, dite_eq_right h', dite_eq_right (by omega)]
    · rw [dite_eq_right h, dite_eq_right (by omega), Option.bind_none]

theorem partialIterate_secondShift (j : ℕ) (p : Fin (2 * K) × Fin L) (hj : p.2.val + j < 2 * L) :
    partialIterate (secondShift K L) j p =
      if h : p.2.val + j < L then some (p.1, ⟨p.2.val + j, h⟩)
      else if p.1.val < K then some (p.1, ⟨p.2.val + j - L, by omega⟩) else none := by
  induction j with
  | zero => simp [partialIterate]
  | succ j ih =>
    simp only [partialIterate, ih (by omega)]
    by_cases h1 : p.2.val + j < L
    · rw [dite_eq_left h1, Option.bind_some]
      by_cases h2 : p.2.val + j + 1 < L
      · rw [secondShift, dite_eq_left h2, dite_eq_left (by omega)]
        exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · rw [dite_eq_right (by omega)]
        by_cases h3 : p.1.val < K
        · rw [secondShift, dite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
          exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        · rw [secondShift, dite_eq_right h2, ite_eq_right h3, ite_eq_right h3]
    · rw [dite_eq_right h1, dite_eq_right (by omega)]
      by_cases h3 : p.1.val < K
      · rw [ite_eq_left h3, ite_eq_left h3, Option.bind_some, secondShift,
          dite_eq_left (show p.2.val + j - L + 1 < L by omega)]
        exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · rw [ite_eq_right h3, ite_eq_right h3, Option.bind_none]

theorem bind_comm_of_ne_corner (p : Fin (2 * K) × Fin L)
    (hp : ¬(p.1.val + 1 = K ∧ p.2.val + 1 = L)) :
    (secondShift K L p).bind (firstShift K L) = (firstShift K L p).bind (secondShift K L) := by
  have := p.1.isLt
  by_cases h1 : p.2.val + 1 < L
  · rw [secondShift, dite_eq_left h1, Option.bind_some]
    by_cases h2 : p.1.val + 1 < 2 * K
    · rw [firstShift, dite_eq_left h2, firstShift, dite_eq_left h2, Option.bind_some, secondShift,
        dite_eq_left h1]
    · rw [firstShift, dite_eq_right h2, firstShift, dite_eq_right h2, Option.bind_none]
  · by_cases hk : p.1.val < K
    · have h2 : p.1.val + 1 < 2 * K := by omega
      rw [secondShift, dite_eq_right h1, ite_eq_left hk, Option.bind_some, firstShift,
        dite_eq_left h2, firstShift, dite_eq_left h2, Option.bind_some, secondShift,
        dite_eq_right h1, ite_eq_left (show p.1.val + 1 < K by omega)]
    · rw [secondShift, dite_eq_right h1, ite_eq_right hk, Option.bind_none]
      by_cases h2 : p.1.val + 1 < 2 * K
      · rw [firstShift, dite_eq_left h2, Option.bind_some, secondShift, dite_eq_right h1,
          ite_eq_right (show ¬p.1.val + 1 < K by omega)]
      · rw [firstShift, dite_eq_right h2, Option.bind_none]

theorem secondShift_firstShift_corner (p : Fin (2 * K) × Fin L) (h1 : p.1.val + 1 = K)
    (h2 : p.2.val + 1 = L) :
    (secondShift K L p).bind (firstShift K L) = some (⟨K, by omega⟩, ⟨0, by omega⟩) := by
  rw [secondShift, dite_eq_right (show ¬p.2.val + 1 < L by omega),
    ite_eq_left (show p.1.val < K by omega), Option.bind_some, firstShift,
    dite_eq_left (show p.1.val + 1 < 2 * K by omega)]
  exact congrArg some (Prod.ext (Fin.ext h1) rfl)

theorem firstShift_secondShift_corner (p : Fin (2 * K) × Fin L) (h1 : p.1.val + 1 = K)
    (h2 : p.2.val + 1 = L) :
    (firstShift K L p).bind (secondShift K L) = none := by
  rw [firstShift, dite_eq_left (show p.1.val + 1 < 2 * K by omega), Option.bind_some, secondShift,
    dite_eq_right (show ¬p.2.val + 1 < L by omega), ite_eq_right (show ¬p.1.val + 1 < K by omega)]

theorem truncatedFirstShift_bind_comm (p : Fin (2 * K) × Fin L) :
    (secondShift K L p).bind (truncatedFirstShift K L) =
      (truncatedFirstShift K L p).bind (secondShift K L) := by
  rcases p with ⟨⟨k, hk⟩, ⟨x, hx⟩⟩
  by_cases h1 : x + 1 < L <;> by_cases h2 : k < K <;> by_cases h3 : k + 1 < K <;>
    by_cases h4 : k + 1 < 2 * K <;> by_cases h5 : k + 1 = K <;>
    simp [secondShift, truncatedFirstShift, h1, h2, h3, h4, h5] <;> omega

theorem cyclicSecondShift_bind_comm (p : Fin (2 * K) × Fin L) :
    (firstShift K L p).bind (cyclicSecondShift K L) =
      (cyclicSecondShift K L p).bind (firstShift K L) := by
  rcases p with ⟨⟨k, hk⟩, ⟨x, hx⟩⟩
  by_cases h1 : x + 1 < L <;> by_cases h2 : k + 1 < 2 * K <;>
    simp [firstShift, cyclicSecondShift, h1, h2]

end

variable (K L : ℕ) (F : Type*) [Field F]

theorem partialMapMatrix_apply {ι : Type*} [DecidableEq ι] (f : ι → Option ι) (p q : ι) :
    partialMapMatrix F f p q = if f q = some p then 1 else 0 := rfl

theorem partialMapMatrix_eq_coordinateProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Option ι) (a : ι → Bool) (h : ∀ j, f j = if a j then some j else none) :
    partialMapMatrix F f = coordinateProjection F a := by
  ext i j
  rw [coordinateProjection, Matrix.diagonal_apply, partialMapMatrix_apply, h]
  by_cases hij : i = j
  · subst hij
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;> simp [ha]
  · rcases Bool.eq_false_or_eq_true (a j) with ha | ha <;> simp [ha, hij, Ne.symm hij]

theorem secondShift_pow :
    partialMapMatrix F (secondShift K L) ^ L =
      coordinateProjection F fun p : Fin (2 * K) × Fin L => decide (p.1.val < K) := by
  rw [partialMapMatrix_pow]
  refine partialMapMatrix_eq_coordinateProjection F _ _ fun p => ?_
  have := p.2.isLt
  rw [partialIterate_secondShift K L L p (by omega), dite_eq_right (by omega)]
  by_cases h : p.1.val < K
  · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl]
    exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

theorem firstShift_pow_apply (j : ℕ) (p q : Fin (2 * K) × Fin L) :
    (partialMapMatrix F (firstShift K L) ^ j) p q =
      if p.1.val = q.1.val + j ∧ p.2.val = q.2.val then 1 else 0 := by
  rw [partialMapMatrix_pow, partialMapMatrix_apply, partialIterate_firstShift]
  have := p.1.isLt
  by_cases h : q.1.val + j < 2 * K
  · rw [dite_eq_left h]
    refine if_congr ?_ rfl rfl
    simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]
    constructor <;> intro h' <;> omega
  · rw [dite_eq_right h, ite_eq_right (by simp), ite_eq_right (fun h' => by have := h'.1; omega)]

theorem secondShift_mul_firstShift_sub_apply (hK : 1 ≤ K) (hL : 1 ≤ L)
    (p q : Fin (2 * K) × Fin L) :
    (partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
      partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L)) p q =
      if p = (⟨K, by omega⟩, ⟨0, by omega⟩) ∧ q = (⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩) then -1
      else 0 := by
  rw [partialMapMatrix_mul, partialMapMatrix_mul, partialMapMatrix_sub_apply]
  by_cases hq : q.1.val + 1 = K ∧ q.2.val + 1 = L
  · have hq' : q = (⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩) :=
      Prod.ext (Fin.ext (show q.1.val = K - 1 by omega)) (Fin.ext (show q.2.val = L - 1 by omega))
    rw [firstShift_secondShift_corner K L q hq.1 hq.2,
      secondShift_firstShift_corner K L q hq.1 hq.2]
    by_cases hp : p = (⟨K, by omega⟩, ⟨0, by omega⟩)
    · subst hp
      simp [hq']
    · simp [hp, Ne.symm hp]
  · rw [bind_comm_of_ne_corner K L q hq, sub_self, ite_eq_right]
    rintro ⟨_, rfl⟩
    exact hq ⟨show K - 1 + 1 = K by omega, show L - 1 + 1 = L by omega⟩

theorem firstShift_sub_truncatedFirstShift_apply (p q : Fin (2 * K) × Fin L) :
    (partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L)) p q =
      if q.1.val + 1 = K ∧ p.1.val = K ∧ p.2.val = q.2.val then 1 else 0 := by
  rw [partialMapMatrix_sub_apply]
  simp only [firstShift_eq_some, truncatedFirstShift_eq_some]
  split_ifs <;> first | omega | simp

theorem secondShift_sub_cyclicSecondShift_apply (p q : Fin (2 * K) × Fin L) :
    (partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L)) p q =
      if q.2.val + 1 = L ∧ K ≤ q.1.val ∧ p.1.val = q.1.val ∧ p.2.val = 0 then -1 else 0 := by
  rw [partialMapMatrix_sub_apply]
  simp only [secondShift_eq_some, cyclicSecondShift_eq_some]
  have := p.2.isLt
  have := q.2.isLt
  split_ifs <;> first | omega | simp

theorem secondShift_mul_truncatedFirstShift :
    partialMapMatrix F (secondShift K L) * partialMapMatrix F (truncatedFirstShift K L) =
      partialMapMatrix F (truncatedFirstShift K L) * partialMapMatrix F (secondShift K L) := by
  rw [partialMapMatrix_mul, partialMapMatrix_mul]
  exact congrArg _ (funext fun p => (truncatedFirstShift_bind_comm K L p).symm)

theorem cyclicSecondShift_mul_firstShift :
    partialMapMatrix F (cyclicSecondShift K L) * partialMapMatrix F (firstShift K L) =
      partialMapMatrix F (firstShift K L) * partialMapMatrix F (cyclicSecondShift K L) := by
  rw [partialMapMatrix_mul, partialMapMatrix_mul]
  exact congrArg _ (funext fun p => cyclicSecondShift_bind_comm K L p)

theorem rank_firstShift_sub_truncatedFirstShift (hK : 1 ≤ K) :
    (partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L)).rank =
      L := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols
      (partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L))
      (fun x : Fin L => (⟨K - 1, by omega⟩, x)) fun j => ?_
    · simpa using this
    rcases j with ⟨⟨k, hk⟩, x⟩
    by_cases hj : k + 1 = K
    · obtain rfl : k = K - 1 := by omega
      exact Or.inl ⟨x, fun i => rfl⟩
    · refine Or.inr fun i => ?_
      rw [firstShift_sub_truncatedFirstShift_apply, ite_eq_right (fun h => hj h.1)]
  · have := B0044.card_le_rank_of_cols (κ := Fin L)
      (partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L))
      (fun x => (⟨K - 1, by omega⟩, x)) (fun x => (⟨K, by omega⟩, x)) (fun _ => 1)
      (fun x y h => (Prod.ext_iff.mp h).2) (fun _ => one_ne_zero) fun x i => by
        rw [firstShift_sub_truncatedFirstShift_apply]
        refine if_congr ?_ rfl rfl
        simp only [Prod.ext_iff, Fin.ext_iff]
        constructor <;> intro h <;> omega
    simpa using this

theorem rank_secondShift_sub_cyclicSecondShift (hL : 1 ≤ L) :
    (partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L)).rank =
      K := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols
      (partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L))
      (fun t : Fin K => (⟨K + t.val, by omega⟩, ⟨L - 1, by omega⟩)) fun j => ?_
    · simpa using this
    rcases j with ⟨⟨k, hk⟩, ⟨y, hy⟩⟩
    by_cases hj : y + 1 = L ∧ K ≤ k
    · obtain rfl : y = L - 1 := by omega
      obtain ⟨t, rfl⟩ : ∃ t, k = K + t := ⟨k - K, by omega⟩
      exact Or.inl ⟨⟨t, by omega⟩, fun i => rfl⟩
    · refine Or.inr fun i => ?_
      rw [secondShift_sub_cyclicSecondShift_apply, ite_eq_right (fun h => hj ⟨h.1, h.2.1⟩)]
  · have := B0044.card_le_rank_of_cols (κ := Fin K)
      (partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L))
      (fun t => (⟨K + t.val, by omega⟩, ⟨L - 1, by omega⟩)) (fun t => (⟨K + t.val, by omega⟩,
        ⟨0, by omega⟩)) (fun _ => -1)
      (fun x y h => Fin.ext (by have := congrArg (fun p => p.1.val) h; simp at this; omega))
      (fun _ => neg_ne_zero.mpr one_ne_zero) fun t i => by
        rw [secondShift_sub_cyclicSecondShift_apply]
        refine if_congr ?_ rfl rfl
        simp only [Prod.ext_iff, Fin.ext_iff]
        constructor <;> intro h <;> omega
    simpa using this

end B0099
