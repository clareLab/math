module

public import B0176.Statements.Auxiliary

@[expose] public section

noncomputable section

namespace B0176

universe u v

variable {S : Type u} [Ring S] {m n : ℕ}

theorem innerRank_le_of_eq_mul {r : ℕ} {A : Mat S m n} (P : Mat S m r) (Q : Mat S r n)
    (h : A = P * Q) : innerRank A ≤ r :=
  Nat.sInf_le ⟨P, Q, h⟩

theorem innerRank_le_width (A : Mat S m n) : innerRank A ≤ n :=
  innerRank_le_of_eq_mul A 1 (Matrix.mul_one A).symm

theorem le_innerRank {A : Mat S m n} {r : ℕ}
    (h : ∀ (s : ℕ) (P : Mat S m s) (Q : Mat S s n), A = P * Q → r ≤ s) : r ≤ innerRank A :=
  le_csInf ⟨n, A, 1, (Matrix.mul_one A).symm⟩ fun s ⟨P, Q, hPQ⟩ => h s P Q hPQ

theorem eq_zero_of_eq_mul_width_zero {A : Mat S m n} (P : Mat S m 0) (Q : Mat S 0 n)
    (h : A = P * Q) : A = 0 := by
  rw [h]
  ext i j
  simp [Matrix.mul_apply]

theorem one_le_innerRank {A : Mat S m n} {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    1 ≤ innerRank A := by
  refine le_innerRank fun s P Q hPQ => ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    exact absurd (by rw [eq_zero_of_eq_mul_width_zero P Q hPQ, Matrix.zero_apply]) hij
  · exact hs

theorem innerRank_map_le_of_eq_mul {T : Type v} [Ring T] (f : S →+* T) {r : ℕ} {A : Mat S m n}
    (P : Mat S m r) (Q : Mat S r n) (h : A = P * Q) : innerRank (A.map f) ≤ r :=
  innerRank_le_of_eq_mul (P.map f) (Q.map f) (by rw [h, Matrix.map_mul])

theorem innerRank_map_le {T : Type v} [Ring T] (f : S →+* T) (A : Mat S m n) :
    innerRank (A.map f) ≤ innerRank A := by
  have hmem : innerRank A ∈ {r : ℕ | ∃ (P : Mat S m r) (Q : Mat S r n), A = P * Q} :=
    Nat.sInf_mem ⟨n, A, 1, (Matrix.mul_one A).symm⟩
  obtain ⟨P, Q, h⟩ := hmem
  exact innerRank_map_le_of_eq_mul f P Q h

theorem innerRank_map_eq_of_leftInverse {T : Type v} [Ring T] (f : S →+* T) (g : T →+* S)
    (hgf : ∀ a, g (f a) = a) (A : Mat S m n) : innerRank (A.map f) = innerRank A := by
  refine le_antisymm (innerRank_map_le f A) ?_
  have h : (A.map f).map g = A := by
    ext i j
    simp [hgf]
  calc innerRank A = innerRank ((A.map f).map g) := by rw [h]
    _ ≤ innerRank (A.map f) := innerRank_map_le g _

end B0176
