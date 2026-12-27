module

public import B0099.PartialShift.Distance

@[expose] public section

namespace B0164

open B0099 B0044

variable (K L : ℕ) (F : Type*) [Field F] (r : ℕ)

theorem rank_blockDiagonal_secondShift_sub (t : ℕ) (ht : t ≤ r) (hL : 1 ≤ L) :
    (Matrix.blockDiagonal fun c : Fin r => if c.val < t then
      partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L)
      else 0).rank = t * K := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols (Matrix.blockDiagonal fun c : Fin r => if c.val < t then
      partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L) else 0)
      (fun u : Fin t × Fin K => ((⟨K + u.2.val, by omega⟩, ⟨L - 1, by omega⟩),
        (⟨u.1.val, by omega⟩ : Fin r))) fun j => ?_
    · simpa using this
    rcases j with ⟨⟨⟨k, hk⟩, ⟨y, hy⟩⟩, ⟨c, hc⟩⟩
    by_cases hj : y + 1 = L ∧ K ≤ k ∧ c < t
    · obtain rfl : y = L - 1 := by omega
      obtain ⟨a, rfl⟩ : ∃ a, k = K + a := ⟨k - K, by omega⟩
      exact Or.inl ⟨(⟨c, hj.2.2⟩, ⟨a, by omega⟩), fun i => rfl⟩
    · refine Or.inr fun i => ?_
      rw [Matrix.blockDiagonal_apply]
      split_ifs with h1 h2
      · rw [secondShift_sub_cyclicSecondShift_apply]
        refine ite_eq_right fun h => hj ⟨h.1, h.2.1, ?_⟩
        rw [h1] at h2
        exact h2
      · rfl
      · rfl
  · have := card_le_rank_of_cols (κ := Fin t × Fin K)
      (Matrix.blockDiagonal fun c : Fin r => if c.val < t then
        partialMapMatrix F (secondShift K L) - partialMapMatrix F (cyclicSecondShift K L) else 0)
      (fun u => ((⟨K + u.2.val, by omega⟩, ⟨L - 1, by omega⟩), (⟨u.1.val, by omega⟩ : Fin r)))
      (fun u => ((⟨K + u.2.val, by omega⟩, ⟨0, by omega⟩), (⟨u.1.val, by omega⟩ : Fin r)))
      (fun _ => -1)
      (fun u v h => by
        simp only [Prod.ext_iff, Fin.ext_iff] at h ⊢
        omega)
      (fun _ => neg_ne_zero.mpr one_ne_zero) fun u i => by
        rcases i with ⟨i₁, i₂⟩
        rw [Matrix.blockDiagonal_apply]
        by_cases h₁ : i₂ = ⟨u.1.val, by omega⟩
        · subst h₁
          rw [ite_eq_left rfl, ite_eq_left u.1.isLt, secondShift_sub_cyclicSecondShift_apply]
          refine if_congr ?_ rfl rfl
          simp only [Prod.ext_iff, Fin.ext_iff, and_true]
          constructor <;> intro h <;> omega
        · rw [ite_eq_right h₁]
          refine (ite_eq_right ?_).symm
          intro h
          exact h₁ (congrArg Prod.snd h)
    simpa using this

theorem rank_blockDiagonal_firstShift_sub (t : ℕ) (ht : t ≤ r) (hK : 1 ≤ K) :
    (Matrix.blockDiagonal fun c : Fin r => if c.val < t then 0 else
      partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L)).rank =
      (r - t) * L := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols (Matrix.blockDiagonal fun c : Fin r => if c.val < t then 0 else
      partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L))
      (fun u : Fin (r - t) × Fin L => ((⟨K - 1, by omega⟩, u.2),
        (⟨t + u.1.val, by omega⟩ : Fin r))) fun j => ?_
    · simpa using this
    rcases j with ⟨⟨⟨k, hk⟩, x⟩, ⟨c, hc⟩⟩
    by_cases hj : k + 1 = K ∧ t ≤ c
    · obtain rfl : k = K - 1 := by omega
      obtain ⟨a, rfl⟩ : ∃ a, c = t + a := ⟨c - t, by omega⟩
      exact Or.inl ⟨(⟨a, by omega⟩, x), fun i => rfl⟩
    · refine Or.inr fun i => ?_
      rw [Matrix.blockDiagonal_apply]
      split_ifs with h1 h2
      · rfl
      · rw [firstShift_sub_truncatedFirstShift_apply]
        refine ite_eq_right fun h => hj ⟨h.1, ?_⟩
        rw [h1] at h2
        exact Nat.le_of_not_lt h2
      · rfl
  · have := card_le_rank_of_cols (κ := Fin (r - t) × Fin L)
      (Matrix.blockDiagonal fun c : Fin r => if c.val < t then 0 else
        partialMapMatrix F (firstShift K L) - partialMapMatrix F (truncatedFirstShift K L))
      (fun u => ((⟨K - 1, by omega⟩, u.2), (⟨t + u.1.val, by omega⟩ : Fin r)))
      (fun u => ((⟨K, by omega⟩, u.2), (⟨t + u.1.val, by omega⟩ : Fin r)))
      (fun _ => 1)
      (fun u v h => by
        simp only [Prod.ext_iff, Fin.ext_iff] at h ⊢
        omega)
      (fun _ => one_ne_zero) fun u i => by
        rcases i with ⟨i₁, i₂⟩
        rw [Matrix.blockDiagonal_apply]
        by_cases h₁ : i₂ = ⟨t + u.1.val, by omega⟩
        · subst h₁
          rw [ite_eq_left rfl, ite_eq_right (show ¬t + u.1.val < t by omega),
            firstShift_sub_truncatedFirstShift_apply]
          refine if_congr ?_ rfl rfl
          simp only [Prod.ext_iff, Fin.ext_iff, and_true]
          constructor <;> intro h <;> omega
        · rw [ite_eq_right h₁]
          refine (ite_eq_right ?_).symm
          intro h
          exact h₁ (congrArg Prod.snd h)
    simpa using this

theorem exists_commuting_split (t : ℕ) (ht : t ≤ r) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ A' B' : Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
      A' * B' = B' * A' ∧
        ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) -
          A').rank = t * K ∧
        ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) -
          B').rank = (r - t) * L := by
  refine ⟨Matrix.blockDiagonal fun c : Fin r => if c.val < t then
      partialMapMatrix F (cyclicSecondShift K L) else partialMapMatrix F (secondShift K L),
    Matrix.blockDiagonal fun c : Fin r => if c.val < t then
      partialMapMatrix F (firstShift K L) else partialMapMatrix F (truncatedFirstShift K L),
    ?_, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    refine congrArg Matrix.blockDiagonal (funext fun c => ?_)
    by_cases hc : c.val < t
    · simp only [ite_eq_left hc]
      exact cyclicSecondShift_mul_firstShift K L F
    · simp only [ite_eq_right hc]
      exact secondShift_mul_truncatedFirstShift K L F
  · rw [← Matrix.blockDiagonal_sub, ← rank_blockDiagonal_secondShift_sub K L F r t ht hL]
    refine congrArg Matrix.rank (congrArg Matrix.blockDiagonal (funext fun c => ?_))
    by_cases hc : c.val < t
    · simp only [Pi.sub_apply, ite_eq_left hc]
    · simp only [Pi.sub_apply, ite_eq_right hc, sub_self]
  · rw [← Matrix.blockDiagonal_sub, ← rank_blockDiagonal_firstShift_sub K L F r t ht hK]
    refine congrArg Matrix.rank (congrArg Matrix.blockDiagonal (funext fun c => ?_))
    by_cases hc : c.val < t
    · simp only [Pi.sub_apply, ite_eq_left hc, sub_self]
    · simp only [Pi.sub_apply, ite_eq_right hc]

theorem mul_le_add_mul_max (A' B' :
    Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F)
    (hc : A' * B' = B' * A') :
    r * (K * L) ≤ (K + L) * max
      ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) - A').rank
      ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) - B').rank := by
  have h := weighted_rank_distance_blockDiagonal K L F r A' B' hc
  have h1 := Nat.mul_le_mul_left L (le_max_left
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) - A').rank
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) - B').rank)
  have h2 := Nat.mul_le_mul_left K (le_max_right
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) - A').rank
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) - B').rank)
  nlinarith

end B0164
