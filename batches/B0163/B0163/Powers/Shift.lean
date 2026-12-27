module

public import B0163.Rank.Extension
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0163

open Matrix

theorem rank_sum_le {k : Type*} [Field k] {m n : Type*} [Fintype n] {ι : Type*} (s : Finset ι)
    (A : ι → Matrix m n k) : (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem card_le_rank_of_mul_mul_eq_one {k : Type*} [Field k] {m n o : Type*} [Fintype m]
    [Fintype n] [Fintype o] [DecidableEq o] (A : Matrix m n k) (S : Matrix o m k)
    (T : Matrix n o k) (h : S * A * T = 1) : Fintype.card o ≤ A.rank := by
  have h1 := Matrix.rank_one (n := o) (R := k)
  rw [← h] at h1
  rw [← h1]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable {R : Type*} [CommRing R] {m : ℕ} {d₁ d₂ d₃ : Type*}

def blockShift (b : ZMod m) (g : ZMod m → Matrix d₁ d₂ R) :
    Matrix (d₁ × ZMod m) (d₂ × ZMod m) R :=
  Matrix.of fun x y => if x.2 = y.2 + b then g y.2 x.1 y.1 else 0

theorem blockShift_apply (b : ZMod m) (g : ZMod m → Matrix d₁ d₂ R) (i : d₁) (y : ZMod m)
    (j : d₂) (z : ZMod m) :
    blockShift b g (i, y) (j, z) = if y = z + b then g z i j else 0 :=
  rfl

theorem blockShift_sub (b : ZMod m) (g g' : ZMod m → Matrix d₁ d₂ R) :
    blockShift b g - blockShift b g' = blockShift b (g - g') := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.sub_apply, blockShift_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem blockShift_neg (b : ZMod m) (g : ZMod m → Matrix d₁ d₂ R) :
    -blockShift b g = blockShift b (-g) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.neg_apply, blockShift_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem blockShift_sum {ι : Type*} (s : Finset ι) (b : ZMod m)
    (g : ι → ZMod m → Matrix d₁ d₂ R) :
    ∑ t ∈ s, blockShift b (g t) = blockShift b (∑ t ∈ s, g t) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.sum_apply, blockShift_apply, Finset.sum_apply]
  split_ifs <;> simp

variable [NeZero m]

theorem blockShift_mul [Fintype d₂] (b c : ZMod m) (g : ZMod m → Matrix d₁ d₂ R)
    (g' : ZMod m → Matrix d₂ d₃ R) :
    blockShift b g * blockShift c g' = blockShift (b + c) (fun z => g (z + c) * g' z) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have inner : ∀ l : d₂, ∑ w : ZMod m,
      blockShift b g (i, y) (l, w) * blockShift c g' (l, w) (j, z) =
        (if y = z + c + b then g (z + c) i l else 0) * g' z l j := by
    intro l
    rw [Finset.sum_eq_single (z + c)]
    · simp [blockShift_apply]
    · intro w _ hw
      simp [blockShift_apply, hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [inner]
  rw [blockShift_apply]
  by_cases h : y = z + (b + c)
  · have h' : y = z + c + b := by rw [h]; ring
    rw [ite_eq_left h]
    simp only [ite_eq_left h', Matrix.mul_apply]
  · have h' : ¬ y = z + c + b := by
      rw [show z + c + b = z + (b + c) by ring]
      exact h
    rw [ite_eq_right h]
    simp [h']

omit [NeZero m] in
theorem blockShift_zero_one [DecidableEq d₁] :
    blockShift (0 : ZMod m) (fun _ => (1 : Matrix d₁ d₁ R)) = 1 := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [blockShift_apply, add_zero, Matrix.one_apply, Matrix.one_apply]
  by_cases hy : y = z
  · subst hy
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · have : (i, y) ≠ (j, z) := fun h => hy (congrArg Prod.snd h)
    simp [hy, this]

theorem blockShift_zero_const [Fintype d₁] [DecidableEq d₁] (F G : Matrix d₁ d₁ R)
    (h : F * G = 1) :
    blockShift (0 : ZMod m) (fun _ => F) * blockShift 0 (fun _ => G) = 1 := by
  rw [blockShift_mul, add_zero]
  simp only [h]
  exact blockShift_zero_one

theorem blockShift_pow [Fintype d₁] [DecidableEq d₁] (b : ZMod m) (n : ℕ) :
    blockShift b (fun _ => (1 : Matrix d₁ d₁ R)) ^ n =
      blockShift ((n : ZMod m) * b) (fun _ => (1 : Matrix d₁ d₁ R)) := by
  induction n with
  | zero => simp [blockShift_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, blockShift_mul]
    have e : ((n : ZMod m) * b + b) = ((n + 1 : ℕ) : ZMod m) * b := by
      push_cast
      ring
    rw [e]
    simp only [Matrix.one_mul]

theorem blockShift_mul_comm_const [Fintype d₁] (b c : ZMod m) (F G : Matrix d₁ d₁ R)
    (hFG : F * G = G * F) :
    blockShift b (fun _ => F) * blockShift c (fun _ => G) =
      blockShift c (fun _ => G) * blockShift b (fun _ => F) := by
  rw [blockShift_mul, blockShift_mul, add_comm, hFG]

omit [NeZero m] in
theorem blockShift_single_eq [DecidableEq d₁] [DecidableEq d₂] [Fintype d₁] [Fintype d₂]
    (b y : ZMod m) (M : Matrix d₁ d₂ R) :
    blockShift b (Pi.single y M) =
      (Matrix.of fun (x : d₁ × ZMod m) (i : d₁) =>
        if x.1 = i ∧ x.2 = y + b then (1 : R) else 0) * M *
      Matrix.of fun (j : d₂) (x : d₂ × ZMod m) => if x.1 = j ∧ x.2 = y then (1 : R) else 0 := by
  ext ⟨i, w⟩ ⟨j, z⟩
  have h1 : ∀ j', ((Matrix.of fun (x : d₁ × ZMod m) (i : d₁) =>
      if x.1 = i ∧ x.2 = y + b then (1 : R) else 0) * M) (i, w) j' =
        (if w = y + b then 1 else 0) * M i j' := by
    intro j'
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [h1, blockShift_apply]
    by_cases hz : z = y
    · subst hz
      by_cases hw : w = z + b
      · simp [hw]
      · simp [hw]
    · simp [hz]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockShift_mul_inv [Fintype d₁] [DecidableEq d₁] (b : ZMod m) (g : ZMod m → GL d₁ R) :
    blockShift b (fun z => (g z : Matrix d₁ d₁ R)) *
      blockShift (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)) = 1 := by
  rw [blockShift_mul, add_neg_cancel]
  simp only [← sub_eq_add_neg, Units.mul_inv]
  exact blockShift_zero_one

theorem blockShift_inv_mul [Fintype d₁] [DecidableEq d₁] (b : ZMod m) (g : ZMod m → GL d₁ R) :
    blockShift (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)) *
      blockShift b (fun z => (g z : Matrix d₁ d₁ R)) = 1 := by
  rw [blockShift_mul, neg_add_cancel]
  simp only [add_sub_cancel_right, Units.inv_mul]
  exact blockShift_zero_one

def blockShiftUnit [Fintype d₁] [DecidableEq d₁] (b : ZMod m) (g : ZMod m → GL d₁ R) :
    GL (d₁ × ZMod m) R :=
  ⟨blockShift b (fun z => (g z : Matrix d₁ d₁ R)),
    blockShift (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)), blockShift_mul_inv b g,
    blockShift_inv_mul b g⟩

theorem blockShiftUnit_val [Fintype d₁] [DecidableEq d₁] (b : ZMod m) (g : ZMod m → GL d₁ R) :
    (blockShiftUnit b g : Matrix (d₁ × ZMod m) (d₁ × ZMod m) R) =
      blockShift b (fun z => (g z : Matrix d₁ d₁ R)) :=
  rfl

section Field

variable {k : Type*} [Field k]

theorem rank_blockShift_le [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (b : ZMod m) (g : ZMod m → Matrix d₁ d₂ k) :
    (blockShift b g).rank ≤ ∑ y, (g y).rank := by
  have e : g = ∑ y, Pi.single y (g y) := (Finset.univ_sum_single g).symm
  conv_lhs => rw [e]
  rw [← blockShift_sum]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [blockShift_single_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_blockShift_le_mul [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (b : ZMod m) (g : ZMod m → Matrix d₁ d₂ k) (c : ℕ) (hg : ∀ y, (g y).rank ≤ c) :
    (blockShift b g).rank ≤ m * c := by
  refine (rank_blockShift_le b g).trans ?_
  calc ∑ y, (g y).rank ≤ ∑ _y : ZMod m, c := Finset.sum_le_sum fun y _ => hg y
    _ = m * c := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

theorem mul_rank_le_rank_blockShift [Fintype d₁] [DecidableEq d₁] (X : Matrix d₁ d₁ k) :
    m * X.rank ≤ (blockShift (0 : ZMod m) (fun _ => X)).rank := by
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one X
  have h : blockShift (0 : ZMod m) (fun _ => S) * blockShift (0 : ZMod m) (fun _ => X) *
      blockShift (0 : ZMod m) (fun _ => T) = 1 := by
    simp only [blockShift_mul, add_zero, hST]
    exact blockShift_zero_one
  have h2 := card_le_rank_of_mul_mul_eq_one _ _ _ h
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm] at h2
  exact h2

end Field

end B0163
