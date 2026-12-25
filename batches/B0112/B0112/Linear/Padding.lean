module

public import B0112.Linear.Rank

@[expose] public section

namespace B0112

open Matrix

variable {F : Type*} [Field F]

def inclusion (m n : ℕ) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i k => if (i : ℕ) = k then 1 else 0

def projection (m n : ℕ) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun k i => if (k : ℕ) = i then 1 else 0

theorem sum_indicator_mul {m : ℕ} (i : ℕ) (x : Fin m → F) :
    ∑ a : Fin m, (if i = (a : ℕ) then (1 : F) else 0) * x a =
      if h : i < m then x ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      have : i ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : i ≠ (a : ℕ) := fun e => h (e ▸ a.2)
    simp [this]

theorem sum_mul_indicator {m : ℕ} (i : ℕ) (x : Fin m → F) :
    ∑ a : Fin m, x a * (if (a : ℕ) = i then (1 : F) else 0) =
      if h : i < m then x ⟨i, h⟩ else 0 := by
  rw [← sum_indicator_mul i x]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : (a : ℕ) = i
  · simp [e]
  · have e' : i ≠ (a : ℕ) := fun h => e h.symm
    simp [e, e']

theorem inclusion_mul_apply {m n p : ℕ} (M : Matrix (Fin m) (Fin p) F) (i : Fin n) (k : Fin p) :
    (inclusion m n * M : Matrix (Fin n) (Fin p) F) i k =
      if h : (i : ℕ) < m then M ⟨i, h⟩ k else 0 := by
  simp only [inclusion, Matrix.mul_apply, Matrix.of_apply]
  exact sum_indicator_mul (i : ℕ) fun a => M a k

theorem mul_projection_apply {m n p : ℕ} (M : Matrix (Fin p) (Fin m) F) (i : Fin p) (k : Fin n) :
    (M * projection m n : Matrix (Fin p) (Fin n) F) i k =
      if h : (k : ℕ) < m then M i ⟨k, h⟩ else 0 := by
  simp only [projection, Matrix.mul_apply, Matrix.of_apply]
  exact sum_mul_indicator (k : ℕ) fun a => M i a

theorem projection_mul_apply {m n p : ℕ} (hmn : m ≤ n) (M : Matrix (Fin n) (Fin p) F)
    (k : Fin m) (j : Fin p) :
    (projection m n * M : Matrix (Fin m) (Fin p) F) k j = M ⟨k, lt_of_lt_of_le k.2 hmn⟩ j := by
  simp only [projection, Matrix.mul_apply, Matrix.of_apply]
  rw [sum_indicator_mul (k : ℕ) fun a => M a j]
  simp [lt_of_lt_of_le k.2 hmn]

theorem mul_inclusion_apply {m n p : ℕ} (hmn : m ≤ n) (M : Matrix (Fin p) (Fin n) F)
    (j : Fin p) (k : Fin m) :
    (M * inclusion m n : Matrix (Fin p) (Fin m) F) j k = M j ⟨k, lt_of_lt_of_le k.2 hmn⟩ := by
  simp only [inclusion, Matrix.mul_apply, Matrix.of_apply]
  rw [sum_mul_indicator (k : ℕ) fun a => M j a]
  simp [lt_of_lt_of_le k.2 hmn]

theorem projection_mul_inclusion {m n : ℕ} (hmn : m ≤ n) :
    (projection m n * inclusion m n : Matrix (Fin m) (Fin m) F) = 1 := by
  ext k k'
  rw [mul_inclusion_apply hmn]
  simp only [projection, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]

theorem inclusion_mul_inclusion {m p n : ℕ} (hmp : m ≤ p) :
    (inclusion p n * inclusion m p : Matrix (Fin n) (Fin m) F) = inclusion m n := by
  ext i k
  rw [mul_inclusion_apply hmp]
  simp only [inclusion, Matrix.of_apply]

theorem projection_mul_projection {m p n : ℕ} (hmp : m ≤ p) :
    (projection m p * projection p n : Matrix (Fin m) (Fin n) F) = projection m n := by
  ext k i
  rw [projection_mul_apply hmp]
  simp only [projection, Matrix.of_apply]

theorem padding_eq {m n : ℕ} (C : Matrix (Fin m) (Fin m) F) :
    inclusion m n * C * projection m n = Matrix.of fun i k : Fin n =>
      if h : (i : ℕ) < m ∧ (k : ℕ) < m then C ⟨i, h.1⟩ ⟨k, h.2⟩ else 0 := by
  ext i k
  rw [mul_projection_apply]
  simp only [Matrix.of_apply]
  by_cases hk : (k : ℕ) < m
  · by_cases hi : (i : ℕ) < m
    · simp [hk, hi, inclusion_mul_apply]
    · simp [hk, hi, inclusion_mul_apply]
  · simp [hk]

theorem rank_one_sub_inclusion_mul_projection_le {m n : ℕ} (hmn : m ≤ n) :
    ((1 : Matrix (Fin n) (Fin n) F) - inclusion m n * projection m n).rank ≤ n - m := by
  set M : Matrix (Fin n) (Fin n) F := 1 - inclusion m n * projection m n
  have h₂ : M * (inclusion m n : Matrix (Fin n) (Fin m) F) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, projection_mul_inclusion hmn, Matrix.one_mul,
      Matrix.mul_one, sub_self]
  have h₃ : m ≤ (inclusion m n : Matrix (Fin n) (Fin m) F).rank := by
    have h := rank_mul_le_right (projection m n : Matrix (Fin m) (Fin n) F)
      (inclusion m n : Matrix (Fin n) (Fin m) F)
    rw [projection_mul_inclusion hmn, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have h₄ : LinearMap.range (inclusion m n : Matrix (Fin n) (Fin m) F).mulVecLin ≤
      LinearMap.ker M.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      h₂, Matrix.zero_mulVec]
  have h₅ := Submodule.finrank_mono h₄
  have h₆ := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h₆
  unfold Matrix.rank at h₃ ⊢
  omega

theorem rank_le_rank_padding {m n : ℕ} (hmn : m ≤ n) (M : Matrix (Fin m) (Fin m) F) :
    M.rank ≤ (inclusion m n * M * projection m n).rank := by
  have e : M = projection m n * (inclusion m n * M * projection m n) * inclusion m n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projection_mul_inclusion hmn, Matrix.one_mul,
      Matrix.mul_assoc, projection_mul_inclusion hmn, Matrix.mul_one]
  calc M.rank = (projection m n * (inclusion m n * M * projection m n) * inclusion m n).rank := by
        rw [← e]
    _ ≤ (projection m n * (inclusion m n * M * projection m n)).rank := rank_mul_le_left _ _
    _ ≤ _ := rank_mul_le_right _ _

theorem rank_mul_one_sub_le {m n : ℕ} (hmn : m ≤ n) (M : Matrix (Fin n) (Fin n) F) :
    (M * (1 - inclusion m n * projection m n)).rank ≤ n - m :=
  (rank_mul_le_right _ _).trans (rank_one_sub_inclusion_mul_projection_le hmn)

theorem padding_mul_padding {m n : ℕ} (hmn : m ≤ n) (C D : Matrix (Fin m) (Fin m) F) :
    (inclusion m n * C * projection m n) * (inclusion m n * D * projection m n) =
      inclusion m n * (C * D) * projection m n := by
  have e : projection m n * (inclusion m n * D * projection m n) = D * projection m n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projection_mul_inclusion hmn, Matrix.one_mul]
  rw [Matrix.mul_assoc (inclusion m n * C), e]
  simp only [Matrix.mul_assoc]

theorem padding_sub {m n : ℕ} (C D : Matrix (Fin m) (Fin m) F) :
    inclusion m n * C * projection m n - inclusion m n * D * projection m n =
      inclusion m n * (C - D) * projection m n := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem padding_padding {m p n : ℕ} (hmp : m ≤ p) (C : Matrix (Fin m) (Fin m) F) :
    inclusion p n * (inclusion m p * C * projection m p) * projection p n =
      inclusion m n * C * projection m n := by
  rw [← inclusion_mul_inclusion (n := n) hmp, ← projection_mul_projection (n := n) hmp]
  simp only [Matrix.mul_assoc]

theorem rank_padding_le {m n : ℕ} (M : Matrix (Fin m) (Fin m) F) :
    (inclusion m n * M * projection m n).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end B0112
